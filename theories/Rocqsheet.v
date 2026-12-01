(* Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License. *)
(**
   Rocqsheet — a small spreadsheet kernel.

   Models a fixed-size grid of cells.  Each cell is empty, an integer,
   a float, a string, a boolean, a date, or a formula tree over cell
   references.  [eval_expr] is total: it carries a fuel parameter
   (a hard termination bound) and a "visited" path of cell refs so
   reference cycles are detected by visited-set membership rather
   than via fuel exhaustion.  Fuel monotonicity is proved in
   [FuelMonotone].

   The module extracts to the [Rocqsheet] C++ class through the
   [Crane Extraction] call in [RocqsheetMain]; the generated
   [rocqsheet.{h,cpp}] are consumed by the Dear ImGui front-end
   under [src/].
*)

From Stdlib Require Import List BinInt PArray Lia.
From Stdlib.Numbers.Cyclic.Int63 Require Import Uint63.
From Corelib Require Import PrimInt63 Uint63Axioms.
From Corelib Require PrimFloat FloatAxioms.
From Corelib Require Import PrimString.
From Crane Require Import Mapping.NatIntStd Mapping.ZInt.
From Crane Require Extraction.
Import ListNotations.

(* Override Z arithmetic so the extracted C++ saturates on int64_t
   overflow rather than wrapping (which is undefined behaviour for
   signed types).  The Rocq proofs are over unbounded Z, so they
   remain valid; the override only affects extracted runtime.  The
   operands are the parameters of the lambda, so each one appears once
   in the generated code and is evaluated once. *)
Crane Extract Inlined Constant Z.add =>
  "([](int64_t _a, int64_t _b) -> int64_t { int64_t _r; if (__builtin_add_overflow(_a, _b, &_r)) return (_a < 0) ? INT64_MIN : INT64_MAX; return _r; }(%a0, %a1))".
Crane Extract Inlined Constant Z.sub =>
  "([](int64_t _a, int64_t _b) -> int64_t { int64_t _r; if (__builtin_sub_overflow(_a, _b, &_r)) return (_a < 0) ? INT64_MIN : INT64_MAX; return _r; }(%a0, %a1))".
Crane Extract Inlined Constant Z.mul =>
  "([](int64_t _a, int64_t _b) -> int64_t { int64_t _r; if (__builtin_mul_overflow(_a, _b, &_r)) return ((_a < 0) != (_b < 0)) ? INT64_MIN : INT64_MAX; return _r; }(%a0, %a1))".

(* Coq's Z.div / Z.modulo are floored; C++ / and % truncate toward
   zero, so the operands' signs must be reconciled or the extracted
   arithmetic diverges from the spec on negatives (Coq: -7/2 = -4,
   C++: -3). *)
Crane Extract Inlined Constant Z.div =>
  "([](int64_t _a, int64_t _b) -> int64_t { if (_b == 0) return INT64_C(0); if (_a == INT64_MIN && _b == -1) return INT64_MIN; int64_t _q = _a / _b; int64_t _r = _a % _b; return (_r != 0 && ((_r < 0) != (_b < 0))) ? _q - 1 : _q; }(%a0, %a1))".
Crane Extract Inlined Constant Z.modulo =>
  "([](int64_t _a, int64_t _b) -> int64_t { if (_b == 0) return INT64_C(0); if (_a == INT64_MIN && _b == -1) return INT64_C(0); int64_t _r = _a % _b; return (_r != 0 && ((_r < 0) != (_b < 0))) ? _r + _b : _r; }(%a0, %a1))".

(* Z.pow by square-and-multiply over the full int64 exponent, saturating
   to INT64_MIN / INT64_MAX by the sign of the exact result the way the
   Z.add / Z.mul overrides do; a negative exponent is 0, as in Coq. *)
Crane Extract Inlined Constant Z.pow =>
  "([](int64_t _x, int64_t _y) -> int64_t { if (_y < 0) return INT64_C(0); if (_y == 0 || _x == 1) return INT64_C(1); if (_x == 0) return INT64_C(0); if (_x == -1) return (_y & 1) ? INT64_C(-1) : INT64_C(1); const bool _neg = (_x < 0) && (_y & 1); int64_t _r = 1; int64_t _b = _x; int64_t _e = _y; while (true) { if (_e & 1) { if (__builtin_mul_overflow(_r, _b, &_r)) return _neg ? INT64_MIN : INT64_MAX; } _e >>= 1; if (_e == 0) return _r; if (__builtin_mul_overflow(_b, _b, &_b)) return _neg ? INT64_MIN : INT64_MAX; } }(%a0, %a1))".

From Rocqsheet Require Import InsertionSort.

(* Single-character string construction (no upstream Crane
   mapping exists for PrimString.make). *)
Crane Extract Inlined Constant PrimString.make =>
  "std::string(static_cast<size_t>(%a0), static_cast<char>(%a1))"
  From "string".

(* No upstream Crane mapping exists for PrimString.compare either.
   std::string::compare orders the bytes as unsigned char codes, with
   a proper prefix first, which is the order PrimString.compare gives
   its char63 codes. *)
Crane Extract Inlined Constant PrimString.compare =>
  "([](const std::string& _a, const std::string& _b) -> Comparison { const int _c = _a.compare(_b); return _c < 0 ? Comparison::e_LT : (_c > 0 ? Comparison::e_GT : Comparison::e_EQ); }(%a0, %a1))"
  From "string".

(* Override the upstream PrimString.sub mapping: Coq's sub clamps to
   the string bounds, but std::string::substr throws out_of_range on
   pos > size() — a user formula =SUBSTR("x",5,1) would abort the
   process.  The lambda reproduces the clamping semantics (an int63
   that wrapped "negative" lands in the o >= n branch on both
   sides). *)
Crane Extract Inlined Constant PrimString.sub =>
  "([](const std::string& _s, int64_t _o, int64_t _l) -> std::string { const int64_t _n = static_cast<int64_t>(_s.size()); if (_o < 0 || _o >= _n || _l <= 0) return std::string(); return _s.substr(static_cast<size_t>(_o), static_cast<size_t>(std::min(_l, _n - _o))); }(%a0, %a1, %a2))"
  From "string" "algorithm".

Module Rocqsheet.

Open Scope int63.

(* The axioms below sit inside the module.  Crane orders the generated
   header by the dependencies of each file's top-level declarations
   and does not see the references made from inside a module, so a
   declaration at this file's top level would place the kernel's
   struct after the structs that use its CellRef. *)

(* Wall-clock injection for TODAY / NOW.  Opaque to the proofs (the
   value is host state, not mathematics); the extraction reads the
   system clock through wall_clock_helpers.h.  TODAY is days since
   1970-01-01 in local time, NOW is the Unix epoch-second count. *)
Axiom wall_clock_days : Z.
Crane Extract Inlined Constant wall_clock_days =>
  "::wall_clock_helpers::today_days()"
  From "wall_clock_helpers.h".

Axiom wall_clock_seconds : Z.
Crane Extract Inlined Constant wall_clock_seconds =>
  "::wall_clock_helpers::now_seconds()"
  From "wall_clock_helpers.h".

(* Truncate a float toward zero into Z, for TO_INT over a float
   operand.  NaN truncates to 0; out-of-range magnitudes clamp to the
   int64 extremes, mirroring the saturating Z arithmetic. *)
Axiom float_trunc_z : PrimFloat.float -> Z.
Crane Extract Inlined Constant float_trunc_z =>
  "([](double _f) -> int64_t { if (_f != _f) return INT64_C(0); if (_f >= 9223372036854775808.0) return INT64_MAX; if (_f <= -9223372036854775808.0) return INT64_MIN; return static_cast<int64_t>(_f); }(%a0))".

(* Decimal text <-> binary64.  [float_of_literal] converts the text of
   an unsigned float literal (digits, an optional fraction, an optional
   e/E exponent) to the nearest double, with out-of-range magnitudes
   going to infinity or zero; [float_to_literal] prints the shortest
   text that converts back to the same double, always with a fraction
   or an exponent so the text reads back as a float. *)
Axiom float_of_literal : PrimString.string -> PrimFloat.float.
Crane Extract Inlined Constant float_of_literal =>
  "::float_text_helpers::from_literal(%a0)" From "float_text_helpers.h".

Axiom float_to_literal : PrimFloat.float -> PrimString.string.
Crane Extract Inlined Constant float_to_literal =>
  "::float_text_helpers::to_literal(%a0)" From "float_text_helpers.h".

Definition NUM_COLS : int := 260.
Definition NUM_ROWS : int := 200.
Definition GRID_SIZE : int := PrimInt63.mul NUM_COLS NUM_ROWS.

Record CellRef : Type := mkRef
  { ref_col : int
  ; ref_row : int }.

Definition cellref_eqb (r1 r2 : CellRef) : bool :=
  andb (PrimInt63.eqb (ref_col r1) (ref_col r2))
       (PrimInt63.eqb (ref_row r1) (ref_row r2)).

Definition cell_index (r : CellRef) : int :=
  PrimInt63.add (PrimInt63.mul (ref_row r) NUM_COLS) (ref_col r).

(* A reference inside the grid.  Parsed references always are; a
   reference that a row or column deletion removed is replaced by
   [ref_invalid], which is not, and evaluates to an error (#REF!). *)
Definition valid_ref (r : CellRef) : bool :=
  andb (PrimInt63.ltb (ref_col r) NUM_COLS)
       (PrimInt63.ltb (ref_row r) NUM_ROWS).

Arguments valid_ref : simpl never.

Definition ref_invalid : CellRef := mkRef NUM_COLS NUM_ROWS.

Theorem ref_invalid_not_valid : valid_ref ref_invalid = false.
Proof. vm_compute. reflexivity. Qed.

(* One-character strings for the double quote, backslash, newline and
   carriage return.  Built with [PrimString.make] rather than written
   as string literals, which the extraction emits unescaped. *)
Definition dquote_str : PrimString.string := PrimString.make 1 34.
Definition backslash_str : PrimString.string := PrimString.make 1 92.
Definition newline_str : PrimString.string := PrimString.make 1 10.
Definition cr_str : PrimString.string := PrimString.make 1 13.

(* Comparison shape for the IF-aggregate predicates.  The
   criteria of SUMIF / COUNTIF / AVERAGEIF is one of these against a
   literal integer. *)
Inductive CmpOp : Type :=
  | CmpEq : CmpOp
  | CmpLt : CmpOp
  | CmpGt : CmpOp.

Definition cmp_holds (op : CmpOp) (v lit : Z) : bool :=
  match op with
  | CmpEq => Z.eqb v lit
  | CmpLt => Z.ltb v lit
  | CmpGt => Z.gtb v lit
  end.

(* Surface spelling of the comparison.  Lives here (not State.v) so
   the extracted switch's unqualified enum case labels resolve inside
   the same generated class as the CmpOp enum. *)
Definition show_cmp (op : CmpOp) : PrimString.string :=
  match op with
  | CmpEq => "="%pstring
  | CmpLt => "<"%pstring
  | CmpGt => ">"%pstring
  end.

(* Integer square root by fueled binary search, for STDEV.
   The search space is [0, 3037000499] (floor (sqrt INT64_MAX)), so
   64 halvings always converge and mid * mid never overflows the
   extracted int64. *)
Definition ISQRT_HI : Z := 3037000499%Z.

Fixpoint isqrt_aux (fuel : nat) (lo hi n : Z) : Z :=
  match fuel with
  | O => lo
  | S fuel' =>
    if Z.leb hi lo then lo
    else
      let mid := Z.div (Z.add lo (Z.add hi 1%Z)) 2%Z in
      if Z.leb (Z.mul mid mid) n
      then isqrt_aux fuel' mid hi n
      else isqrt_aux fuel' lo (Z.sub mid 1%Z) n
  end.

Definition isqrt (n : Z) : Z :=
  if Z.leb n 0%Z then 0%Z
  else isqrt_aux 64%nat 0%Z ISQRT_HI n.

Theorem isqrt_zero : isqrt 0%Z = 0%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem isqrt_neg : isqrt (-9)%Z = 0%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem isqrt_perfect_square : isqrt 16%Z = 4%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem isqrt_floors : isqrt 15%Z = 3%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem isqrt_one : isqrt 1%Z = 1%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem isqrt_int64_max :
  isqrt 9223372036854775807%Z = 3037000499%Z.
Proof. vm_compute. reflexivity. Qed.

(* ----- Character-level string helpers ----------------------------- *)
(* Fueled walkers outside the evaluation fixpoint (no mutual-block
   growth).  Case mapping is ASCII-only: bytes outside a-z / A-Z pass
   through untouched.  STR_FUEL caps the extracted recursion depth;
   cell text past it is processed up to the cap. *)

Definition STR_FUEL : nat := 32768%nat.

Definition char_upper (c : PrimString.char63) : PrimString.char63 :=
  if andb (PrimInt63.leb 97 c) (PrimInt63.leb c 122)
  then PrimInt63.sub c 32 else c.

Definition char_lower (c : PrimString.char63) : PrimString.char63 :=
  if andb (PrimInt63.leb 65 c) (PrimInt63.leb c 90)
  then PrimInt63.add c 32 else c.

Fixpoint map_case_aux (up : bool) (s : PrimString.string) (len i : int)
    (acc : PrimString.string) (fuel : nat) : PrimString.string :=
  match fuel with
  | O => acc
  | S fuel' =>
    if PrimInt63.leb len i then acc
    else
      let c := PrimString.get s i in
      let c' := if up then char_upper c else char_lower c in
      map_case_aux up s len (PrimInt63.add i 1)
        (PrimString.cat acc (PrimString.make 1 c')) fuel'
  end.

Definition str_upper (s : PrimString.string) : PrimString.string :=
  map_case_aux true s (PrimString.length s) 0 ""%pstring STR_FUEL.

Definition str_lower (s : PrimString.string) : PrimString.string :=
  map_case_aux false s (PrimString.length s) 0 ""%pstring STR_FUEL.

Definition is_ws (c : PrimString.char63) : bool :=
  orb (orb (PrimInt63.eqb c 32) (PrimInt63.eqb c 9))
      (orb (PrimInt63.eqb c 10) (PrimInt63.eqb c 13)).

Fixpoint trim_left_aux (s : PrimString.string) (len i : int) (fuel : nat)
  : int :=
  match fuel with
  | O => i
  | S fuel' =>
    if PrimInt63.leb len i then i
    else if is_ws (PrimString.get s i)
    then trim_left_aux s len (PrimInt63.add i 1) fuel'
    else i
  end.

(* Index one past the last non-whitespace character in s[i..len). *)
Fixpoint trim_right_aux (s : PrimString.string) (i j : int) (fuel : nat)
  : int :=
  match fuel with
  | O => j
  | S fuel' =>
    if PrimInt63.leb j i then j
    else if is_ws (PrimString.get s (PrimInt63.sub j 1))
    then trim_right_aux s i (PrimInt63.sub j 1) fuel'
    else j
  end.

Definition str_trim (s : PrimString.string) : PrimString.string :=
  let len := PrimString.length s in
  let a := trim_left_aux s len 0 STR_FUEL in
  let b := trim_right_aux s a len STR_FUEL in
  PrimString.sub s a (PrimInt63.sub b a).

(* True when needle occurs in hay starting at offset i. *)
Fixpoint streq_at_aux (needle hay : PrimString.string) (nl : int)
    (i j : int) (fuel : nat) : bool :=
  match fuel with
  | O => true
  | S fuel' =>
    if PrimInt63.leb nl j then true
    else if PrimInt63.eqb
              (PrimString.get hay (PrimInt63.add i j))
              (PrimString.get needle j)
    then streq_at_aux needle hay nl i (PrimInt63.add j 1) fuel'
    else false
  end.

(* 1-based position of the first occurrence of needle in hay; 0 when
   absent.  The empty needle matches at position 1 (Excel FIND). *)
Fixpoint str_find_aux (needle hay : PrimString.string) (nl hl : int)
    (i : int) (fuel : nat) : Z :=
  match fuel with
  | O => 0%Z
  | S fuel' =>
    if PrimInt63.ltb (PrimInt63.sub hl i) nl then 0%Z
    else if streq_at_aux needle hay nl i 0 STR_FUEL
    then Z.add (Uint63.to_Z i) 1%Z
    else str_find_aux needle hay nl hl (PrimInt63.add i 1) fuel'
  end.

Definition str_find (needle hay : PrimString.string) : Z :=
  str_find_aux needle hay (PrimString.length needle)
    (PrimString.length hay) 0 STR_FUEL.

(* REPLACE(text, start(1-based), count, rep): splice [rep] over
   [count] characters beginning at [start].  Out-of-range pieces clamp
   through PrimString.sub's bounds behavior. *)
Definition str_replace (text : PrimString.string) (start count : Z)
    (rep : PrimString.string) : PrimString.string :=
  if orb (Z.ltb start 1%Z) (Z.ltb count 0%Z) then text
  else
    let total := PrimString.length text in
    let s0 := Uint63.of_Z (Z.sub start 1%Z) in
    let tail_start := Uint63.of_Z (Z.add (Z.sub start 1%Z) count) in
    PrimString.cat (PrimString.sub text 0 s0)
      (PrimString.cat rep
        (PrimString.sub text tail_start
           (PrimInt63.sub total tail_start))).

(* ----- UTF-8 characters ------------------------------------------- *)
(* LEN, SUBSTR, FIND and REPLACE count characters as the Unicode code
   points of the UTF-8 text: a byte from 0x80 to 0xBF continues the
   character before it.  A byte is read through [land 255], which keeps
   it from 0 to 255 whatever the sign of the extracted char. *)

Definition byte_at (s : PrimString.string) (i : int) : int :=
  PrimInt63.land (PrimString.get s i) 255.

Definition continues (b : int) : bool :=
  andb (PrimInt63.leb 128 b) (PrimInt63.ltb b 192).

(* The characters in bytes [i] to [len] of [s], added to [acc]. *)
Fixpoint cp_count_aux (s : PrimString.string) (len i : int) (acc : Z)
    (fuel : nat) : Z :=
  match fuel with
  | O => acc
  | S fuel' =>
    if PrimInt63.leb len i then acc
    else cp_count_aux s len (PrimInt63.add i 1)
           (if continues (byte_at s i) then acc else Z.add acc 1%Z) fuel'
  end.

Definition cp_length (s : PrimString.string) : Z :=
  cp_count_aux s (PrimString.length s) 0 0%Z STR_FUEL.

(* The first byte from [i] on that does not continue a character. *)
Fixpoint skip_continuing (s : PrimString.string) (len i : int) (fuel : nat)
  : int :=
  match fuel with
  | O => i
  | S fuel' =>
    if PrimInt63.leb len i then i
    else if continues (byte_at s i) then skip_continuing s len (PrimInt63.add i 1) fuel'
    else i
  end.

(* The byte where character [k] after the one at byte [i] begins; the
   length of [s] past its last character. *)
Fixpoint cp_offset_aux (s : PrimString.string) (len i : int) (k : Z)
    (fuel : nat) : int :=
  match fuel with
  | O => i
  | S fuel' =>
    if PrimInt63.leb len i then len
    else if Z.leb k 0%Z then i
    else cp_offset_aux s len (skip_continuing s len (PrimInt63.add i 1) STR_FUEL)
           (Z.sub k 1%Z) fuel'
  end.

(* The byte where character [k] (0-based) of [s] begins. *)
Definition cp_offset (s : PrimString.string) (k : Z) : int :=
  cp_offset_aux s (PrimString.length s) 0 k STR_FUEL.

(* SUBSTR: [count] characters of [s] from character [start] (0-based);
   nothing for a negative start, the rest of [s] for a negative
   count. *)
Definition cp_sub (s : PrimString.string) (start count : Z) : PrimString.string :=
  if Z.ltb start 0%Z then ""%pstring
  else
    let a := cp_offset s start in
    let b := if Z.ltb count 0%Z then PrimString.length s
             else cp_offset s (Z.add start count) in
    PrimString.sub s a (PrimInt63.sub b a).

(* FIND: the 1-based character position of the first [needle] in
   [hay]; 0 when absent. *)
Definition cp_find (needle hay : PrimString.string) : Z :=
  let p := str_find needle hay in
  if Z.eqb p 0%Z then 0%Z
  else Z.add (cp_count_aux hay (Uint63.of_Z (Z.sub p 1%Z)) 0 0%Z STR_FUEL) 1%Z.

(* REPLACE: [rep] over [count] characters of [text] from character
   [start] (1-based). *)
Definition cp_replace (text : PrimString.string) (start count : Z)
    (rep : PrimString.string) : PrimString.string :=
  if orb (Z.ltb start 1%Z) (Z.ltb count 0%Z) then text
  else
    let a := cp_offset text (Z.sub start 1%Z) in
    let b := cp_offset text (Z.add (Z.sub start 1%Z) count) in
    PrimString.cat (PrimString.sub text 0 a)
      (PrimString.cat rep
        (PrimString.sub text b (PrimInt63.sub (PrimString.length text) b))).

(* "é", the two bytes 0xC3 0xA9. *)
Definition e_acute : PrimString.string :=
  PrimString.cat (PrimString.make 1 195) (PrimString.make 1 169).

Theorem cp_length_smoke :
  (cp_length e_acute, cp_length (PrimString.cat "a"%pstring e_acute))
  = (1%Z, 2%Z).
Proof. vm_compute. reflexivity. Qed.

Theorem cp_sub_smoke :
  cp_sub (PrimString.cat e_acute "bc"%pstring) 1 2 = "bc"%pstring
  /\ cp_sub (PrimString.cat e_acute "bc"%pstring) 0 1 = e_acute.
Proof. vm_compute. split; reflexivity. Qed.

Theorem cp_find_replace_smoke :
  cp_find "c"%pstring (PrimString.cat e_acute "bc"%pstring) = 3%Z
  /\ cp_replace (PrimString.cat e_acute "bc"%pstring) 2 1 "X"%pstring
     = PrimString.cat e_acute "Xc"%pstring.
Proof. vm_compute. split; reflexivity. Qed.

Theorem str_upper_smoke : str_upper "aB3z"%pstring = "AB3Z"%pstring.
Proof. vm_compute. reflexivity. Qed.

Theorem str_lower_smoke : str_lower "AbC!"%pstring = "abc!"%pstring.
Proof. vm_compute. reflexivity. Qed.

Theorem str_trim_smoke : str_trim "  hi x  "%pstring = "hi x"%pstring.
Proof. vm_compute. reflexivity. Qed.

Theorem str_trim_all_ws : str_trim "   "%pstring = ""%pstring.
Proof. vm_compute. reflexivity. Qed.

Theorem str_find_smoke : str_find "lo"%pstring "hello"%pstring = 4%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem str_find_absent : str_find "xy"%pstring "hello"%pstring = 0%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem str_replace_smoke :
  str_replace "abcdef"%pstring 2%Z 3%Z "XY"%pstring = "aXYef"%pstring.
Proof. vm_compute. reflexivity. Qed.

(* Parse a decimal integer with an optional
   leading minus.  Used by combine_bin to coerce EValS operands in
   integer contexts ("5" + 2 = 7).  Whole-string match only: any
   non-digit rejects.  Accumulation saturates via the Z.mul/Z.add
   extraction overrides. *)
Fixpoint str_to_z_aux (s : PrimString.string) (len i : int)
    (acc : Z) (seen : bool) (fuel : nat) : option Z :=
  match fuel with
  | O => if seen then Some acc else None
  | S fuel' =>
    if PrimInt63.leb len i then (if seen then Some acc else None)
    else
      let c := PrimString.get s i in
      if andb (PrimInt63.leb 48 c) (PrimInt63.leb c 57)
      then str_to_z_aux s len (PrimInt63.add i 1)
             (Z.add (Z.mul acc 10%Z) (Uint63.to_Z (PrimInt63.sub c 48)))
             true fuel'
      else None
  end.

Definition str_to_z (s : PrimString.string) : option Z :=
  let len := PrimString.length s in
  if PrimInt63.eqb len 0 then None
  else if PrimInt63.eqb (PrimString.get s 0) 45
  then
    match str_to_z_aux s len 1 0%Z false STR_FUEL with
    | Some v => Some (Z.opp v)
    | None => None
    end
  else str_to_z_aux s len 0 0%Z false STR_FUEL.

Theorem str_to_z_smoke : str_to_z "42"%pstring = Some 42%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem str_to_z_neg : str_to_z "-7"%pstring = Some (-7)%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem str_to_z_reject : str_to_z "4x"%pstring = None.
Proof. vm_compute. reflexivity. Qed.

Theorem str_to_z_empty : str_to_z ""%pstring = None.
Proof. vm_compute. reflexivity. Qed.

(* ----- Civil-date <-> epoch-days conversion ----------------------- *)
(* Howard Hinnant's algorithms over Z: exact for the proleptic
   Gregorian calendar; the epoch is 1970-01-01 = day 0. *)

Definition date_to_days (y m d : Z) : Z :=
  let y' := if Z.leb m 2%Z then Z.sub y 1%Z else y in
  let era := Z.div (if Z.ltb y' 0%Z then Z.sub y' 399%Z else y') 400%Z in
  let yoe := Z.sub y' (Z.mul era 400%Z) in
  let mp := Z.modulo (Z.add m 9%Z) 12%Z in
  let doy := Z.add (Z.div (Z.add (Z.mul 153%Z mp) 2%Z) 5%Z)
                   (Z.sub d 1%Z) in
  let doe := Z.add (Z.add (Z.mul yoe 365%Z)
                          (Z.sub (Z.div yoe 4%Z) (Z.div yoe 100%Z)))
                   doy in
  Z.sub (Z.add (Z.mul era 146097%Z) doe) 719468%Z.

Definition days_to_date (z : Z) : Z * Z * Z :=
  let z' := Z.add z 719468%Z in
  let era := Z.div (if Z.ltb z' 0%Z then Z.sub z' 146096%Z else z')
                   146097%Z in
  let doe := Z.sub z' (Z.mul era 146097%Z) in
  let yoe := Z.div (Z.add (Z.sub doe (Z.div doe 1460%Z))
                          (Z.sub (Z.div doe 36524%Z)
                                 (Z.div doe 146096%Z)))
                   365%Z in
  let y := Z.add yoe (Z.mul era 400%Z) in
  let doy := Z.sub doe (Z.add (Z.mul 365%Z yoe)
                              (Z.sub (Z.div yoe 4%Z)
                                     (Z.div yoe 100%Z))) in
  let mp := Z.div (Z.add (Z.mul 5%Z doy) 2%Z) 153%Z in
  let d := Z.add (Z.sub doy (Z.div (Z.add (Z.mul 153%Z mp) 2%Z) 5%Z))
                 1%Z in
  let m := Z.add mp (if Z.ltb mp 10%Z then 3%Z else (-9)%Z) in
  ((if Z.leb m 2%Z then Z.add y 1%Z else y), m, d).

Theorem date_epoch : date_to_days 1970%Z 1%Z 1%Z = 0%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem date_smoke : date_to_days 2026%Z 6%Z 4%Z = 20608%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem date_roundtrip_smoke :
  days_to_date (date_to_days 2026%Z 6%Z 4%Z) = (2026%Z, 6%Z, 4%Z).
Proof. vm_compute. reflexivity. Qed.

Theorem date_roundtrip_leap :
  days_to_date (date_to_days 2024%Z 2%Z 29%Z) = (2024%Z, 2%Z, 29%Z).
Proof. vm_compute. reflexivity. Qed.

Theorem date_roundtrip_pre_epoch :
  days_to_date (date_to_days 1969%Z 12%Z 31%Z) = (1969%Z, 12%Z, 31%Z).
Proof. vm_compute. reflexivity. Qed.

(* WEEKDAY convention: 1 = Monday .. 7 = Sunday (ISO).  Day 0
   (1970-01-01) was a Thursday = 4. *)
Definition weekday_of_days (z : Z) : Z :=
  Z.add (Z.modulo (Z.add z 3%Z) 7%Z) 1%Z.

Theorem weekday_epoch : weekday_of_days 0%Z = 4%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem weekday_smoke : weekday_of_days 20608%Z = 4%Z.
Proof. vm_compute. reflexivity. Qed.

Definition is_leap (y : Z) : bool :=
  andb (Z.eqb (Z.modulo y 4%Z) 0%Z)
       (orb (negb (Z.eqb (Z.modulo y 100%Z) 0%Z))
            (Z.eqb (Z.modulo y 400%Z) 0%Z)).

Definition days_in_month (y m : Z) : Z :=
  if Z.eqb m 2%Z then (if is_leap y then 29%Z else 28%Z)
  else if orb (orb (Z.eqb m 4%Z) (Z.eqb m 6%Z))
              (orb (Z.eqb m 9%Z) (Z.eqb m 11%Z))
  then 30%Z else 31%Z.

(* EDATE: shift a date by [months], clamping the day to the target
   month's length (Excel semantics: Jan 31 + 1 month = Feb 28/29). *)
Definition edate_days (z months : Z) : Z :=
  let '(y, m, d) := days_to_date z in
  let mm := Z.add (Z.add (Z.mul y 12%Z) (Z.sub m 1%Z)) months in
  let y' := Z.div mm 12%Z in
  let m' := Z.add (Z.modulo mm 12%Z) 1%Z in
  date_to_days y' m' (Z.min d (days_in_month y' m')).

(* EOMONTH: the last day of the month [months] away. *)
Definition eomonth_days (z months : Z) : Z :=
  let '(y, m, _) := days_to_date z in
  let mm := Z.add (Z.add (Z.mul y 12%Z) (Z.sub m 1%Z)) months in
  let y' := Z.div mm 12%Z in
  let m' := Z.add (Z.modulo mm 12%Z) 1%Z in
  date_to_days y' m' (days_in_month y' m').

Theorem edate_clamps :
  days_to_date (edate_days (date_to_days 2026%Z 1%Z 31%Z) 1%Z)
  = (2026%Z, 2%Z, 28%Z).
Proof. vm_compute. reflexivity. Qed.

Theorem edate_leap_clamps :
  days_to_date (edate_days (date_to_days 2024%Z 1%Z 31%Z) 1%Z)
  = (2024%Z, 2%Z, 29%Z).
Proof. vm_compute. reflexivity. Qed.

Theorem edate_negative :
  days_to_date (edate_days (date_to_days 2026%Z 1%Z 15%Z) (-2)%Z)
  = (2025%Z, 11%Z, 15%Z).
Proof. vm_compute. reflexivity. Qed.

Theorem eomonth_smoke :
  days_to_date (eomonth_days (date_to_days 2026%Z 6%Z 4%Z) 0%Z)
  = (2026%Z, 6%Z, 30%Z).
Proof. vm_compute. reflexivity. Qed.

(* DATE(y, m, d) with Excel-style normalization: month overflow
   rolls the year; the day clamps into the resulting month. *)
Definition date3_days (y m d : Z) : Z :=
  let mm := Z.add (Z.mul y 12%Z) (Z.sub m 1%Z) in
  let y' := Z.div mm 12%Z in
  let m' := Z.add (Z.modulo mm 12%Z) 1%Z in
  date_to_days y' m' (Z.max 1%Z (Z.min d (days_in_month y' m'))).

Theorem date3_normalizes_month :
  days_to_date (date3_days 2026%Z 13%Z 1%Z) = (2027%Z, 1%Z, 1%Z).
Proof. vm_compute. reflexivity. Qed.

Theorem date3_clamps_day :
  days_to_date (date3_days 2026%Z 2%Z 31%Z) = (2026%Z, 2%Z, 28%Z).
Proof. vm_compute. reflexivity. Qed.

(* DATEDIF "M": whole calendar months from epoch-day a to b — the
   month delta, less one when b's day-of-month has not yet reached
   a's. *)
Definition datedif_months (a b : Z) : Z :=
  let '(y1, m1, d1) := days_to_date a in
  let '(y2, m2, d2) := days_to_date b in
  let months := Z.add (Z.mul (Z.sub y2 y1) 12%Z) (Z.sub m2 m1) in
  if Z.ltb d2 d1 then Z.sub months 1%Z else months.

(* DATEDIF "Y": whole calendar years, less one before the
   anniversary. *)
Definition datedif_years (a b : Z) : Z :=
  let '(y1, m1, d1) := days_to_date a in
  let '(y2, m2, d2) := days_to_date b in
  let years := Z.sub y2 y1 in
  if orb (Z.ltb m2 m1) (andb (Z.eqb m2 m1) (Z.ltb d2 d1))
  then Z.sub years 1%Z else years.

Theorem datedif_months_smoke :
  datedif_months (date_to_days 2026%Z 1%Z 31%Z)
                 (date_to_days 2026%Z 3%Z 1%Z) = 1%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem datedif_months_exact :
  datedif_months (date_to_days 2025%Z 6%Z 4%Z)
                 (date_to_days 2026%Z 6%Z 4%Z) = 12%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem datedif_years_before_anniversary :
  datedif_years (date_to_days 2000%Z 6%Z 15%Z)
                (date_to_days 2026%Z 6%Z 4%Z) = 25%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem datedif_years_on_anniversary :
  datedif_years (date_to_days 2000%Z 6%Z 4%Z)
                (date_to_days 2026%Z 6%Z 4%Z) = 26%Z.
Proof. vm_compute. reflexivity. Qed.

(* ----- Deterministic randomness ----------------------------------- *)
(* Lehmer / Park-Miller minimal-standard generator over the Mersenne
   prime 2^31 - 1.  Every intermediate stays far below 2^62, so the
   extracted saturating Z arithmetic and Coq's exact Z compute the
   same trajectory — the property the RANDBETWEEN reproducibility
   guarantee rests on. *)
Definition RAND_M : Z := 2147483647%Z.

Definition lcg_step (x : Z) : Z :=
  Z.modulo (Z.mul 48271%Z (Z.modulo x RAND_M)) RAND_M.

(* Per-cell PRNG seed: fold the workbook seed and the committing
   cell's index into [1, RAND_M - 1] (zero is the lone fixed point of
   the generator, so it is excluded). *)
Definition rand_salt (seed ci : Z) : Z :=
  Z.add (Z.modulo (Z.add (Z.modulo seed RAND_M) (Z.mul ci 65537%Z))
                  (Z.sub RAND_M 1%Z))
        1%Z.

Theorem lcg_step_smoke : lcg_step 1%Z = 48271%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem lcg_step_iterates : lcg_step (lcg_step 1%Z) = 182605794%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem lcg_step_no_zero : lcg_step 0%Z = 0%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem rand_salt_in_range :
  andb (Z.ltb 0%Z (rand_salt 20608%Z 0%Z))
       (Z.ltb (rand_salt 20608%Z 0%Z) RAND_M) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem rand_salt_negative_seed_in_range :
  andb (Z.ltb 0%Z (rand_salt (-77)%Z 51999%Z))
       (Z.ltb (rand_salt (-77)%Z 51999%Z) RAND_M) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem rand_salt_distinct_cells :
  negb (Z.eqb (rand_salt 20608%Z 0%Z) (rand_salt 20608%Z 1%Z)) = true.
Proof. vm_compute. reflexivity. Qed.

(* ----- String equality and YYYY-MM-DD scanning -------------------- *)

Definition str_eqb (a b : PrimString.string) : bool :=
  match PrimString.compare a b with
  | Eq => true
  | _ => false
  end.

Theorem str_eqb_refl_smoke : str_eqb "abc"%pstring "abc"%pstring = true.
Proof. vm_compute. reflexivity. Qed.

Theorem str_eqb_distinct_smoke : str_eqb "abc"%pstring "abd"%pstring = false.
Proof. vm_compute. reflexivity. Qed.

(* Parse a whole-string YYYY-MM-DD literal into epoch days.  Used by
   TO_DATE over a string operand; month and day must be in range for
   the given year (no normalization, matching parse_date_literal's
   convention on the input side). *)
Definition str_to_date (s : PrimString.string) : option Z :=
  let p1 := str_find "-"%pstring s in
  if Z.leb p1 1%Z then None
  else
    let len := PrimString.length s in
    let i1 := Uint63.of_Z (Z.sub p1 1%Z) in
    let ystr := PrimString.sub s 0 i1 in
    let rest_start := PrimInt63.add i1 1 in
    let rest := PrimString.sub s rest_start (PrimInt63.sub len rest_start) in
    let p2 := str_find "-"%pstring rest in
    if Z.leb p2 1%Z then None
    else
      let i2 := Uint63.of_Z (Z.sub p2 1%Z) in
      let mstr := PrimString.sub rest 0 i2 in
      let d_start := PrimInt63.add i2 1 in
      let dstr := PrimString.sub rest d_start
                    (PrimInt63.sub (PrimString.length rest) d_start) in
      match str_to_z ystr, str_to_z mstr, str_to_z dstr with
      | Some y, Some m, Some d =>
        if orb (orb (Z.ltb m 1%Z) (Z.gtb m 12%Z))
               (orb (Z.ltb d 1%Z) (Z.gtb d (days_in_month y m)))
        then None
        else Some (date_to_days y m d)
      | _, _, _ => None
      end.

Theorem str_to_date_smoke : str_to_date "2026-06-04"%pstring = Some 20608%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem str_to_date_epoch : str_to_date "1970-01-01"%pstring = Some 0%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem str_to_date_bad_month : str_to_date "2026-13-01"%pstring = None.
Proof. vm_compute. reflexivity. Qed.

Theorem str_to_date_nonleap_feb29 : str_to_date "2026-02-29"%pstring = None.
Proof. vm_compute. reflexivity. Qed.

Theorem str_to_date_garbage : str_to_date "hello"%pstring = None.
Proof. vm_compute. reflexivity. Qed.

Theorem str_to_date_trailing_junk : str_to_date "2026-06-04x"%pstring = None.
Proof. vm_compute. reflexivity. Qed.

(* Pure decimal rendering (no FFI): peel digits into char codes. *)
Fixpoint z_to_dec_aux (fuel : nat) (n : Z) (acc : PrimString.string)
  : PrimString.string :=
  match fuel with
  | O => acc
  | S fuel' =>
    if Z.leb n 0%Z then acc
    else
      z_to_dec_aux fuel' (Z.div n 10%Z)
        (PrimString.cat
           (PrimString.make 1
              (Uint63.of_Z (Z.add 48%Z (Z.modulo n 10%Z))))
           acc)
  end.

Definition z_to_dec (n : Z) : PrimString.string :=
  if Z.eqb n 0%Z then "0"%pstring
  else if Z.ltb n 0%Z
  then PrimString.cat "-"%pstring (z_to_dec_aux 32%nat (Z.opp n) ""%pstring)
  else z_to_dec_aux 32%nat n ""%pstring.

(* Zero-padded two-digit field for month / day. *)
Definition pad2 (n : Z) : PrimString.string :=
  if Z.ltb n 10%Z
  then PrimString.cat "0"%pstring (z_to_dec n)
  else z_to_dec n.

Definition date_to_string (z : Z) : PrimString.string :=
  let '(y, m, d) := days_to_date z in
  PrimString.cat (z_to_dec y)
    (PrimString.cat "-"%pstring
      (PrimString.cat (pad2 m)
        (PrimString.cat "-"%pstring (pad2 d)))).

Theorem z_to_dec_smoke : z_to_dec 1234%Z = "1234"%pstring.
Proof. vm_compute. reflexivity. Qed.

Theorem z_to_dec_neg : z_to_dec (-7)%Z = "-7"%pstring.
Proof. vm_compute. reflexivity. Qed.

Theorem date_to_string_smoke :
  date_to_string 20608%Z = "2026-06-04"%pstring.
Proof. vm_compute. reflexivity. Qed.

Theorem date_to_string_pads :
  date_to_string 0%Z = "1970-01-01"%pstring.
Proof. vm_compute. reflexivity. Qed.

(* ----- Items 23 / 24: order statistics and NPV over list Z -------- *)
(* The range is materialized into a list by the walk_list walkers in
   the evaluation fixpoint; these combiners are pure list functions
   (InsertionSort.isort supplies the order). *)

(* Local list plumbing with fresh names: the stdlib's length is
   shadowed by PrimString.length here, and qualified List.* references
   make the extractor emit a C++ `List` module that collides with the
   helper headers' forward declarations. *)
Fixpoint zlist_len_aux (xs : list Z) (acc : nat) : nat :=
  match xs with
  | nil => acc
  | _ :: t => zlist_len_aux t (S acc)
  end.

Definition zlist_len (xs : list Z) : nat := zlist_len_aux xs O.

Fixpoint zlist_nth (xs : list Z) (n : nat) : option Z :=
  match xs, n with
  | nil, _ => None
  | x :: _, O => Some x
  | _ :: t, S n' => zlist_nth t n'
  end.

Fixpoint zlist_rev_app (xs acc : list Z) : list Z :=
  match xs with
  | nil => acc
  | x :: t => zlist_rev_app t (x :: acc)
  end.

Definition zlist_rev (xs : list Z) : list Z := zlist_rev_app xs nil.

Fixpoint zlist_count_gt (x : Z) (xs : list Z) : Z :=
  match xs with
  | nil => 0%Z
  | y :: t =>
    Z.add (if Z.ltb x y then 1%Z else 0%Z) (zlist_count_gt x t)
  end.

Definition median_z (xs : list Z) : option Z :=
  let s := isort xs in
  let n := zlist_len s in
  if Nat.eqb n 0 then None
  else if Nat.eqb (Nat.modulo n 2) 1
  then zlist_nth s (Nat.div n 2)
  else
    match zlist_nth s (Nat.sub (Nat.div n 2) 1),
          zlist_nth s (Nat.div n 2) with
    | Some a, Some b => Some (Z.div (Z.add a b) 2%Z)
    | _, _ => None
    end.

(* Most frequent value of a sorted run; ties resolve to the smaller
   value (the first maximal run in sorted order). *)
Fixpoint mode_aux (xs : list Z) (cur : Z) (curn : nat)
    (best : Z) (bestn : nat) : Z :=
  match xs with
  | nil => if Nat.ltb bestn curn then cur else best
  | x :: t =>
    if Z.eqb x cur then mode_aux t cur (S curn) best bestn
    else if Nat.ltb bestn curn then mode_aux t x 1 cur curn
    else mode_aux t x 1 best bestn
  end.

Definition mode_z (xs : list Z) : option Z :=
  match isort xs with
  | nil => None
  | h :: t => Some (mode_aux t h 1 h 0)
  end.

(* Excel RANK with descending order (the default): 1 + the number of
   strictly greater values. *)
Definition rank_z (x : Z) (xs : list Z) : Z :=
  Z.add 1%Z (zlist_count_gt x xs).

(* Nearest-rank percentile with k in [0, 100]. *)
Definition percentile_z (k : Z) (xs : list Z) : option Z :=
  if orb (Z.ltb k 0%Z) (Z.gtb k 100%Z) then None
  else
    let s := isort xs in
    let n := Z.of_nat (zlist_len s) in
    if Z.eqb n 0%Z then None
    else
      let idx := Z.max 1%Z (Z.div (Z.add (Z.mul k n) 99%Z) 100%Z) in
      zlist_nth s (Z.to_nat (Z.sub idx 1%Z)).

(* Integer NPV: cashflow i (1-based) is divided by d^i, mirroring
   Finance.v's pv over Z.  d must be >= 1 (enforced at the eval
   site); d = 1 sums the flows undiscounted. *)
Fixpoint npv_aux (cfs : list Z) (dpow d : Z) : Z :=
  match cfs with
  | nil => 0%Z
  | cf :: t => Z.add (Z.div cf dpow) (npv_aux t (Z.mul dpow d) d)
  end.

Definition npv_z (d : Z) (cfs : list Z) : Z := npv_aux cfs d d.

Theorem median_odd_smoke : median_z (9 :: 1 :: 5 :: nil)%Z = Some 5%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem median_even_smoke :
  median_z (1 :: 9 :: 5 :: 3 :: nil)%Z = Some 4%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem median_empty : median_z nil = None.
Proof. vm_compute. reflexivity. Qed.

Theorem mode_smoke : mode_z (4 :: 2 :: 4 :: 9 :: nil)%Z = Some 4%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem rank_smoke : rank_z 5%Z (9 :: 1 :: 5 :: 7 :: nil)%Z = 3%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem percentile_smoke :
  percentile_z 50%Z (1 :: 2 :: 3 :: 4 :: nil)%Z = Some 2%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem percentile_100_smoke :
  percentile_z 100%Z (1 :: 2 :: 3 :: 4 :: nil)%Z = Some 4%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem npv_undiscounted_smoke :
  npv_z 1%Z (10 :: 20 :: 30 :: nil)%Z = 60%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem npv_halving_smoke :
  npv_z 2%Z (100 :: 100 :: nil)%Z = 75%Z.
Proof. vm_compute. reflexivity. Qed.



Inductive Expr : Type :=
  | EInt   : Z -> Expr
  | ERef   : CellRef -> Expr
  | EAdd   : Expr -> Expr -> Expr
  | ESub   : Expr -> Expr -> Expr
  | EMul   : Expr -> Expr -> Expr
  | EDiv   : Expr -> Expr -> Expr
  | EEq    : Expr -> Expr -> Expr
  | ELt    : Expr -> Expr -> Expr
  | EGt    : Expr -> Expr -> Expr
  | EIf    : Expr -> Expr -> Expr -> Expr
  | EMod   : Expr -> Expr -> Expr
  | EPow   : Expr -> Expr -> Expr
  | ENot   : Expr -> Expr
  | EAnd   : Expr -> Expr -> Expr
  | EOr    : Expr -> Expr -> Expr
  | ESum   : CellRef -> CellRef -> Expr
  | EAvg   : CellRef -> CellRef -> Expr
  | ECount : CellRef -> CellRef -> Expr
  | EIfErr : Expr -> Expr -> Expr
  | EFloat : PrimFloat.float -> Expr
  | EFAdd  : Expr -> Expr -> Expr
  | EFSub  : Expr -> Expr -> Expr
  | EFMul  : Expr -> Expr -> Expr
  | EFDiv  : Expr -> Expr -> Expr
  | EStr   : PrimString.string -> Expr
  | EConcat: Expr -> Expr -> Expr
  | ELen   : Expr -> Expr
  | ESubstr: Expr -> Expr -> Expr -> Expr
  | EBool  : bool -> Expr
  | EBNot  : Expr -> Expr
  | EBAnd  : Expr -> Expr -> Expr
  | EBOr   : Expr -> Expr -> Expr
  | EMin   : CellRef -> CellRef -> Expr
  | EMax   : CellRef -> CellRef -> Expr
  (* COUNT counts numeric cells (CLit / CFloat / numeric
     formula results); COUNTA counts non-empty cells.  The original
     rectangle-cardinality [ECount] stays and is surfaced in the
     parser as RANGE_SIZE. *)
  | ECountN : CellRef -> CellRef -> Expr
  | ECountA : CellRef -> CellRef -> Expr
  (* IF-aggregates.  Criteria rectangle (tl, br), predicate
     (CmpOp against a literal), and — for SUMIF / AVERAGEIF — the
     anchor of a parallel aggregation range whose cells sit at a
     fixed offset from the criteria cells. *)
  | ESumIf   : CellRef -> CellRef -> CmpOp -> Z -> CellRef -> Expr
  | ECountIf : CellRef -> CellRef -> CmpOp -> Z -> Expr
  | EAvgIf   : CellRef -> CellRef -> CmpOp -> Z -> CellRef -> Expr
  (* Variance and standard deviation (sample and population)
     over the integer-valued cells of a rectangle; empty and
     non-integer cells are skipped, matching Excel's VAR family. *)
  | EVarSamp   : CellRef -> CellRef -> Expr
  | EVarPop    : CellRef -> CellRef -> Expr
  | EStdevSamp : CellRef -> CellRef -> Expr
  | EStdevPop  : CellRef -> CellRef -> Expr
  (* String operators over EValS operands. *)
  | EUpper    : Expr -> Expr
  | ELower    : Expr -> Expr
  | ETrim     : Expr -> Expr
  (* FIND(needle, hay): 1-based position, EErr when absent. *)
  | EFind     : Expr -> Expr -> Expr
  (* REPLACE(text, start(1-based), count, rep). *)
  | EReplaceS : Expr -> Expr -> Expr -> Expr -> Expr
  (* Order statistics and integer NPV over the numeric
     cells of a rectangle. *)
  | EMedian     : CellRef -> CellRef -> Expr
  | EModeV      : CellRef -> CellRef -> Expr
  (* RANK(x, range): descending rank of x among the range values. *)
  | ERank       : Expr -> CellRef -> CellRef -> Expr
  (* PERCENTILE(range, k): nearest-rank percentile, k in [0,100]. *)
  | EPercentile : Expr -> CellRef -> CellRef -> Expr
  (* NPV(d, range): cashflow i divided by d^i (integer divisor
     d >= 1; d = 1 is the undiscounted sum). *)
  | ENpvZ       : Expr -> CellRef -> CellRef -> Expr
  (* Exact-match lookups.  VLOOKUP(x, range, c) scans the
     range's first column for integer x and returns the cell in the
     match row at 1-based column c of the range; HLOOKUP mirrors it
     over the first row; MATCH returns the 1-based position of x down
     the range's first column; INDEX(range, r, c) reads the cell at
     the 1-based (row, column) of the range. *)
  | EVLookup : Expr -> CellRef -> CellRef -> Expr -> Expr
  | EHLookup : Expr -> CellRef -> CellRef -> Expr -> Expr
  | EMatchV  : Expr -> CellRef -> CellRef -> Expr
  | EIndex   : CellRef -> CellRef -> Expr -> Expr -> Expr
  (* Date construction and arithmetic over epoch
     days.  DATE normalizes month overflow and clamps the day;
     WEEKDAY is ISO (1 = Monday); EDATE / EOMONTH shift by months. *)
  | EDate3    : Expr -> Expr -> Expr -> Expr
  | EWeekdayF : Expr -> Expr
  | EEdateF   : Expr -> Expr -> Expr
  | EEomonthF : Expr -> Expr -> Expr
  (* Approximate-match lookups (sorted-range mode): scan the same
     rectangles as the exact forms but return the cell attaining the
     largest integer value <= x; the scan is total, so the result is
     well defined even on unsorted data.  DATEDIF(a, b, u) counts
     whole days (u = 0), whole calendar months (u = 1), or whole
     calendar years (u = 2) from epoch-day a to epoch-day b. *)
  | EVLookupA : Expr -> CellRef -> CellRef -> Expr -> Expr
  | EHLookupA : Expr -> CellRef -> CellRef -> Expr -> Expr
  | EMatchA   : Expr -> CellRef -> CellRef -> Expr
  | EDatedif  : Expr -> Expr -> Expr -> Expr
  (* Wall-clock injection: TODAY() is epoch days, NOW() is Unix
     epoch seconds.  Both read the opaque wall_clock_* axioms, so a
     workbook recomputes them on every evaluation. *)
  | ETodayF : Expr
  | ENowF   : Expr
  (* Randomness.  The parser emits ERand / ERandK 0; commit-time
     [subst_rand] replaces ERand with a baked EFloat draw in [0, 1)
     and rewrites every ERandK's first field to a fresh Lehmer draw,
     so a stored formula carries its randomness explicitly and a
     reload under the same workbook seed reproduces it bit for bit.
     An ERand surviving to evaluation is an unseeded leftover and
     errors. *)
  | ERand  : Expr
  | ERandK : Z -> Expr -> Expr -> Expr
  (* Explicit type coercions between the value classes. *)
  | EToInt   : Expr -> Expr
  | EToFloat : Expr -> Expr
  | EToStr   : Expr -> Expr
  | EToBool  : Expr -> Expr
  | EToDate  : Expr -> Expr
  (* Time value of money: PV (kind 0), FV (kind 1) or PMT (kind 2) of
     (rate, periods, x, y, type).  x and y are the payment and the
     future value for PV, the payment and the present value for FV, and
     the present and the future value for PMT; a nonzero type puts each
     payment at the start of its period. *)
  | ETvm     : Z -> Expr -> Expr -> Expr -> Expr -> Expr -> Expr
  (* IRR(range, guess): the rate at which the cashflows of the range,
     in row-major order, have a net present value of zero, found by
     Newton's method from the guess. *)
  | EIrr     : Expr -> CellRef -> CellRef -> Expr.

Inductive Cell : Type :=
  | CEmpty : Cell
  | CLit   : Z -> Cell
  | CFloat : PrimFloat.float -> Cell
  | CStr   : PrimString.string -> Cell
  | CBool  : bool -> Cell
  | CForm  : Expr -> Cell
  (* A calendar date stored as days since 1970-01-01
     (negative for earlier).  Dates are integers to the evaluator —
     date arithmetic falls out of the existing Z operators — and
     date-ness lives in presentation. *)
  | CDate  : Z -> Cell
  (* A hyperlink: the text it shows and the address it opens.  It
     evaluates to the text it shows. *)
  | CHyperlink : PrimString.string -> PrimString.string -> Cell.

Definition Sheet : Type := PrimArray.array Cell.

Definition new_sheet : Sheet :=
  PrimArray.make GRID_SIZE CEmpty.

Definition get_cell (s : Sheet) (r : CellRef) : Cell :=
  PrimArray.get s (cell_index r).

Definition set_cell (s : Sheet) (r : CellRef) (c : Cell) : Sheet :=
  PrimArray.set s (cell_index r) c.

(* --- Workbook layer ----------------------------------------------- *)

Record WorkbookRef : Type := mkWbRef
  { wb_sheet : int
  ; wb_cell  : CellRef }.

Definition Workbook : Type := PrimArray.array Sheet.

Definition NUM_SHEETS : int := 16.

Definition new_workbook : Workbook :=
  PrimArray.make NUM_SHEETS new_sheet.

Definition wb_get_cell (wb : Workbook) (r : WorkbookRef) : Cell :=
  get_cell (PrimArray.get wb (wb_sheet r)) (wb_cell r).

Definition wb_set_cell (wb : Workbook) (r : WorkbookRef) (c : Cell) : Workbook :=
  let s := PrimArray.get wb (wb_sheet r) in
  PrimArray.set wb (wb_sheet r) (set_cell s (wb_cell r) c).

Theorem wb_set_other_sheet_unchanged :
  forall wb r1 r2 c,
    wb_sheet r1 <> wb_sheet r2 ->
    wb_get_cell (wb_set_cell wb r1 c) r2 = wb_get_cell wb r2.
Proof.
  intros wb r1 r2 c Hneq.
  unfold wb_get_cell, wb_set_cell.
  rewrite (@get_set_other Sheet wb (wb_sheet r1) (wb_sheet r2) _ Hneq).
  reflexivity.
Qed.

Fixpoint mem_cellref (r : CellRef) (xs : list CellRef) : bool :=
  match xs with
  | nil => false
  | y :: ys => if cellref_eqb r y then true else mem_cellref r ys
  end.

(* Cycle-detection set used by [eval_expr] et al.  Backed by a
   persistent boolean array indexed by [cell_index], so passing the
   set into recursive calls is an O(1) [shared_ptr] copy in the
   extracted C++ rather than a deep clone of an [std::unique_ptr]
   linked list (the cost of the previous [list CellRef] representation
   on long ref chains).  [mark_visited] uses [PrimArray.set]'s
   copy-on-write semantics: a fresh branch pays one O(GRID_SIZE)
   vector copy, but every subsequent step on the same chain mutates
   in place. *)
Definition VisitedSet : Type := PrimArray.array bool.

Definition empty_visited : VisitedSet :=
  PrimArray.make GRID_SIZE false.

Definition mark_visited (vs : VisitedSet) (r : CellRef) : VisitedSet :=
  PrimArray.set vs (cell_index r) true.

Definition is_visited (vs : VisitedSet) (r : CellRef) : bool :=
  PrimArray.get vs (cell_index r).

Definition cell_col_of (r : CellRef) : int :=
  PrimInt63.mod (cell_index r) NUM_COLS.

Definition cell_row_of (r : CellRef) : int :=
  PrimInt63.div (cell_index r) NUM_COLS.

(* Three-state evaluation result.  [EVal v] is success.  [EErr] is a
   deterministic error (cycle, divide-by-zero, modulo-by-zero,
   negative power).  [EFuel] is fuel exhaustion.  Distinguishing
   these matters for [EIfErr], whose semantics traps [EErr] but
   propagates [EFuel] so that fuel-monotonicity holds. *)
Inductive EvalResult : Type :=
  | EVal  : Z -> EvalResult
  | EFVal : PrimFloat.float -> EvalResult
  | EValS : PrimString.string -> EvalResult
  | EValB : bool -> EvalResult
  | EErr  : EvalResult
  | EFuel : EvalResult.

(* Combine two binary [Z] operands into a single result, preserving
   error and fuel propagation.  A string operand that parses
   as a decimal integer coerces ("5" + 2 = 7); any other non-integer
   operand degrades to [EErr] (type mismatch). *)
Definition combine_bin (op : Z -> Z -> EvalResult)
                       (ra rb : EvalResult) : EvalResult :=
  match ra, rb with
  | EFuel, _      => EFuel
  | _, EFuel      => EFuel
  | EErr, _       => EErr
  | _, EErr       => EErr
  | EVal va, EVal vb => op va vb
  | EValS sa, EVal vb =>
    match str_to_z sa with
    | Some va => op va vb
    | None => EErr
    end
  | EVal va, EValS sb =>
    match str_to_z sb with
    | Some vb => op va vb
    | None => EErr
    end
  | EValS sa, EValS sb =>
    match str_to_z sa, str_to_z sb with
    | Some va, Some vb => op va vb
    | _, _ => EErr
    end
  | _, _          => EErr
  end.

(* Same shape, for two [float] operands.  An integer operand here
   degrades to [EErr]. *)
Definition combine_binf (op : PrimFloat.float -> PrimFloat.float -> EvalResult)
                        (ra rb : EvalResult) : EvalResult :=
  match ra, rb with
  | EFuel, _      => EFuel
  | _, EFuel      => EFuel
  | EErr, _       => EErr
  | _, EErr       => EErr
  | EFVal fa, EFVal fb => op fa fb
  | _, _          => EErr
  end.

(* Same shape, for two [string] operands.  Other operand types here
   degrade to [EErr]. *)
Definition combine_bins (op : PrimString.string -> PrimString.string -> EvalResult)
                        (ra rb : EvalResult) : EvalResult :=
  match ra, rb with
  | EFuel, _      => EFuel
  | _, EFuel      => EFuel
  | EErr, _       => EErr
  | _, EErr       => EErr
  | EValS sa, EValS sb => op sa sb
  | _, _          => EErr
  end.

(* Small Z -> PrimFloat conversion + nat-exponent power so
   [EPow va vb] with [vb < 0] can produce [EFVal (1 / va^|vb|)]
   instead of [EErr].  Z.pow is integer; PrimFloat has no native
   pow, so we iterate. *)
Definition float_of_z (z : Z) : PrimFloat.float :=
  match z with
  | Z0     => PrimFloat.of_uint63 0%uint63
  | Zpos p => PrimFloat.of_uint63 (Uint63.of_Z (Zpos p))
  | Zneg p => PrimFloat.opp
                (PrimFloat.of_uint63 (Uint63.of_Z (Zpos p)))
  end.

Fixpoint float_pow_nat (x : PrimFloat.float) (n : nat) : PrimFloat.float :=
  match n with
  | O    => PrimFloat.of_uint63 1%uint63
  | S n' => PrimFloat.mul x (float_pow_nat x n')
  end.

(* Exponent magnitude for the float reciprocal of a negative power,
   capped at 1100 or 1101 with the exponent's parity kept: past 1100
   every power of an integer |x| >= 2 is an infinity of the same sign,
   so the reciprocal is the same signed zero, and |x| = 1 depends on
   parity alone.  The cap keeps the extracted recursion shallow. *)
Definition neg_pow_exponent (vb : Z) : nat :=
  if Z.ltb vb (-1100)%Z
  then (if Z.eqb (Z.modulo vb 2%Z) 0%Z then 1100%nat else 1101%nat)
  else Z.to_nat (Z.opp vb).

Definition zero_float : PrimFloat.float := PrimFloat.of_uint63 0%uint63.

(* True for every float other than +0 and -0 (NaN included). *)
Definition float_nonzero (f : PrimFloat.float) : bool :=
  negb (PrimFloat.eqb f zero_float).

Arguments float_nonzero : simpl never.

(* A float operation's result: NaN surfaces as EErr instead of
   flowing downstream as a value that compares unequal to itself. *)
Definition float_result (f : PrimFloat.float) : EvalResult :=
  if PrimFloat.is_nan f then EErr else EFVal f.

(* The float view of a numeric operand: a float as it is, an integer
   or a numeric string converted. *)
Definition num_as_float (r : EvalResult) : option PrimFloat.float :=
  match r with
  | EFVal f => Some f
  | EVal v => Some (float_of_z v)
  | EValS sv =>
    match str_to_z sv with
    | Some v => Some (float_of_z v)
    | None => None
    end
  | EValB _ | EErr | EFuel => None
  end.

(* ----- Financial functions ------------------------------------------ *)

Definition one_float : PrimFloat.float := PrimFloat.of_uint63 1%uint63.

(* [x] to the power [n] by repeated squaring, [acc] times it, over at
   most [fuel] halvings of [n]. *)
Fixpoint fpow_aux (x acc : PrimFloat.float) (n : Z) (fuel : nat) : PrimFloat.float :=
  match fuel with
  | O => acc
  | S fuel' =>
    if Z.leb n 0%Z then acc
    else fpow_aux (PrimFloat.mul x x)
           (if Z.odd n then PrimFloat.mul acc x else acc) (Z.div n 2%Z) fuel'
  end.

(* [x] to the integer power [n]. *)
Definition fpow_z (x : PrimFloat.float) (n : Z) : PrimFloat.float :=
  if Z.ltb n 0%Z then PrimFloat.div one_float (fpow_aux x one_float (Z.opp n) 64)
  else fpow_aux x one_float n 64.

(* PV (kind 0), FV (kind 1) or PMT (kind 2) at rate [r] over [n]
   periods, with [due] for payments at the start of each period:
   with G = (1 + r)^n, A = (G - 1) / r (or n when r is 0) and
   D = 1 + r for payments due, 1 otherwise,
     PV  = -(fv + pmt D A) / G,
     FV  = -(pv G + pmt D A),
     PMT = -(pv G + fv) / (D A). *)
Definition tvm (k : Z) (r : PrimFloat.float) (n : Z) (x y : PrimFloat.float)
    (due : bool) : EvalResult :=
  let g := fpow_z (PrimFloat.add one_float r) n in
  let a := if PrimFloat.eqb r zero_float then float_of_z n
           else PrimFloat.div (PrimFloat.sub g one_float) r in
  let d := if due then PrimFloat.add one_float r else one_float in
  let da := PrimFloat.mul d a in
  if Z.eqb k 0%Z then
    float_result (PrimFloat.opp (PrimFloat.div (PrimFloat.add y (PrimFloat.mul x da)) g))
  else if Z.eqb k 1%Z then
    float_result (PrimFloat.opp (PrimFloat.add (PrimFloat.mul y g) (PrimFloat.mul x da)))
  else if PrimFloat.eqb da zero_float then EErr
  else
    float_result (PrimFloat.opp (PrimFloat.div (PrimFloat.add (PrimFloat.mul x g) y) da)).

(* PV, FV or PMT of evaluated arguments: numbers, the periods a whole
   number of 0 or more. *)
Definition tvm_result (k : Z) (rr rn rx ry rd : EvalResult) : EvalResult :=
  match num_as_float rr, rn, num_as_float rx, num_as_float ry, num_as_float rd with
  | Some r, EVal n, Some x, Some y, Some d =>
    if Z.ltb n 0%Z then EErr else tvm k r n x y (float_nonzero d)
  | _, _, _, _, _ => EErr
  end.

(* The net present value of the cashflows [vs] with [x] = 1 / (1 + r)
   and its derivative in r, added to [f] and [d]; [xi] is x to the
   power of the first cashflow's place [i]. *)
Fixpoint npv_slope (vs : list Z) (x xi : PrimFloat.float) (i : Z)
    (f d : PrimFloat.float) : PrimFloat.float * PrimFloat.float :=
  match vs with
  | nil => (f, d)
  | v :: rest =>
    let fv := float_of_z v in
    npv_slope rest x (PrimFloat.mul xi x) (Z.add i 1%Z)
      (PrimFloat.add f (PrimFloat.mul fv xi))
      (PrimFloat.sub d (PrimFloat.mul (PrimFloat.mul (float_of_z i) fv)
                                      (PrimFloat.mul xi x)))
  end.

Definition irr_tolerance : PrimFloat.float :=
  PrimFloat.div one_float (float_of_z 1000000000000%Z).

(* Newton's method for the rate at which [vs] has a net present value
   of zero, from [r], at most [k] steps. *)
Fixpoint irr_iter (vs : list Z) (r : PrimFloat.float) (k : nat)
  : option PrimFloat.float :=
  match k with
  | O => None
  | S k' =>
    if PrimFloat.leb (PrimFloat.add one_float r) zero_float then None
    else
      let x := PrimFloat.div one_float (PrimFloat.add one_float r) in
      let fd := npv_slope vs x one_float 0%Z zero_float zero_float in
      if PrimFloat.eqb (snd fd) zero_float then None
      else
        let r' := PrimFloat.sub r (PrimFloat.div (fst fd) (snd fd)) in
        if PrimFloat.ltb (PrimFloat.abs (PrimFloat.sub r' r)) irr_tolerance
        then Some r' else irr_iter vs r' k'
  end.

Definition irr_result (vs : list Z) (guess : PrimFloat.float) : EvalResult :=
  match irr_iter vs guess 100 with
  | Some r => float_result r
  | None => EErr
  end.

Theorem tvm_zero_rate_smoke :
  tvm 2%Z zero_float 12%Z (float_of_z 1200%Z) zero_float false
  = EFVal (float_of_z (-100)%Z).
Proof. vm_compute. reflexivity. Qed.

Theorem tvm_doubling_smoke :
  (tvm 1%Z one_float 2%Z (float_of_z (-1)%Z) zero_float false,
   tvm 0%Z one_float 2%Z (float_of_z (-1)%Z) zero_float false)
  = (EFVal (float_of_z 3%Z),
     EFVal (PrimFloat.div (float_of_z 3%Z) (float_of_z 4%Z))).
Proof. vm_compute. reflexivity. Qed.

(* -100 then 110 returns ten percent. *)
Theorem irr_smoke :
  match irr_result [(-100)%Z; 110%Z] (PrimFloat.div one_float (float_of_z 10%Z)) with
  | EFVal r =>
    PrimFloat.ltb (PrimFloat.abs (PrimFloat.sub r (PrimFloat.div one_float (float_of_z 10%Z))))
      (PrimFloat.div one_float (float_of_z 1000000000%Z))
  | _ => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

(* Arithmetic and comparison over mixed operands.  Two integer
   operands (numeric strings included) go through [combine_bin] in Z;
   a float on either side promotes both operands to float. *)
Definition combine_num (opz : Z -> Z -> EvalResult)
    (opf : PrimFloat.float -> PrimFloat.float -> EvalResult)
    (ra rb : EvalResult) : EvalResult :=
  match ra, rb with
  | EFuel, _ => EFuel
  | _, EFuel => EFuel
  | EErr, _ => EErr
  | _, EErr => EErr
  | EFVal _, _ | _, EFVal _ =>
    match num_as_float ra, num_as_float rb with
    | Some fa, Some fb => opf fa fb
    | _, _ => EErr
    end
  | _, _ => combine_bin opz ra rb
  end.

(* Division in both domains: a zero divisor is an error. *)
Definition div_zop (va vb : Z) : EvalResult :=
  if Z.eqb vb 0%Z then EErr else EVal (Z.div va vb).

Definition div_fop (fa fb : PrimFloat.float) : EvalResult :=
  if float_nonzero fb then float_result (PrimFloat.div fa fb) else EErr.

(* The truth value of an operand: a number or numeric string is true
   when non-zero, a boolean is itself, any other string has none. *)
Definition truth_of (r : EvalResult) : option bool :=
  match r with
  | EVal v => Some (negb (Z.eqb v 0%Z))
  | EFVal f => Some (float_nonzero f)
  | EValB b => Some b
  | EValS sv =>
    match str_to_z sv with
    | Some v => Some (negb (Z.eqb v 0%Z))
    | None => None
    end
  | EErr | EFuel => None
  end.

(* AND / OR over truth values, as 1 or 0. *)
Definition combine_truth (op : bool -> bool -> bool)
    (ra rb : EvalResult) : EvalResult :=
  match ra, rb with
  | EFuel, _ => EFuel
  | _, EFuel => EFuel
  | EErr, _ => EErr
  | _, EErr => EErr
  | _, _ =>
    match truth_of ra, truth_of rb with
    | Some a, Some b => EVal (if op a b then 1%Z else 0%Z)
    | _, _ => EErr
    end
  end.

(* Per-cell decision helpers for the counting and
   IF-aggregate walkers.  Kept outside the mutual fixpoint so the
   walker bodies have a single match around the recursive call — the
   guard checker's cost explodes on nested matches whose arms hold
   recursive calls.  [None] means fuel exhaustion must propagate. *)

(* One numeric cell's contribution to a range materialization;
   non-numeric and empty cells are skipped, fuel propagates as None
   (the same population rule as the WCountV/WSumN family). *)
Definition list_cell_contrib (cell : Cell) (res : EvalResult)
    (acc : list Z) : option (list Z) :=
  match cell with
  | CEmpty => Some acc
  | CLit _ | CFloat _ | CStr _ | CBool _ | CForm _ | CDate _ | CHyperlink _ _ =>
    match res with
    | EVal v => Some (v :: acc)
    | EFuel => None
    | EFVal _ | EValS _ | EValB _ | EErr => Some acc
    end
  end.

(* COUNT / COUNTA contribution of one cell.  [res] is the cell's
   evaluation result and is only consulted for formula cells. *)
Definition count_contrib (numeric : bool) (cell : Cell)
    (res : EvalResult) : option Z :=
  match cell with
  | CEmpty => Some 0%Z
  | CLit _ | CFloat _ | CDate _ => Some 1%Z
  | CStr _ | CBool _ | CHyperlink _ _ => Some (if numeric then 0%Z else 1%Z)
  | CForm _ =>
    match res with
    | EFuel => None
    | EVal _ | EFVal _ => Some 1%Z
    | EValS _ | EValB _ | EErr => Some (if numeric then 0%Z else 1%Z)
    end
  end.

(* SUMIF / COUNTIF / AVERAGEIF contribution of one criteria cell.
   [use_sum] is [mode_sum && in-grid-guard]; when false in sum mode
   the matched cell contributes 0 (offset target out of grid). *)
Definition aggif_contrib (mode_sum use_sum : bool) (op : CmpOp)
    (lit : Z) (crit sumres : EvalResult) : option Z :=
  match crit with
  | EFuel => None
  | EVal v =>
    if cmp_holds op v lit then
      if mode_sum then
        if use_sum then
          match sumres with
          | EFuel => None
          | EVal sv => Some sv
          | EFVal _ | EValS _ | EValB _ | EErr => Some 0%Z
          end
        else Some 0%Z
      else Some 1%Z
    else Some 0%Z
  | EFVal _ | EValS _ | EValB _ | EErr => Some 0%Z
  end.

(* AVERAGEIF combiner over the (count, sum) walker results. *)
Definition avgif_combine (cnt sm : EvalResult) : EvalResult :=
  match cnt with
  | EVal n =>
    if Z.eqb n 0%Z then EErr
    else
      match sm with
      | EVal total => EVal (Z.div total n)
      | EFuel => EFuel
      | EFVal _ | EValS _ | EValB _ | EErr => EErr
      end
  | EFuel => EFuel
  | EFVal _ | EValS _ | EValB _ | EErr => EErr
  end.

(* One walker pair serves every rectangle aggregation.  Keeping a
   single (walk_cols, walk_rows) pair in the mutual fixpoint matters:
   the kernel's typechecking cost on this block grows explosively
   with the number of mutual functions (ten compiled, twelve was
   unbuildable on 31 GiB), so per-aggregate walker pairs are not an
   option.  The per-cell semantics lives in [walk_step] below. *)
Inductive WalkKind : Type :=
  | WSum    : WalkKind
  | WMin    : WalkKind
  | WMax    : WalkKind
  | WCountN : WalkKind
  | WCountA : WalkKind
  | WAggSum : WalkKind
  | WAggCnt : WalkKind
  (* The three statistical accumulators.  All skip empty
     cells and cells whose evaluation is not an integer, so n, Σx,
     and Σx² range over exactly the same cell population. *)
  | WCountV : WalkKind
  | WSumN   : WalkKind
  | WSumSqN : WalkKind.

(* Only SUMIF's sum mode reads a second, offset cell. *)
Definition wants_sum (k : WalkKind) : bool :=
  match k with WAggSum => true | _ => false end.

(* One aggregation step: fold the current cell into [acc].  [res] is
   the cell's own evaluation, [sumres] the offset cell's (only
   meaningful under WAggSum with [use_sum] true).  Returns EVal of
   the new accumulator, EErr on a type error, EFuel to propagate
   exhaustion. *)
Definition walk_step (k : WalkKind) (op : CmpOp) (lit : Z)
    (use_sum : bool) (cell : Cell) (res sumres : EvalResult)
    (acc : Z) : EvalResult :=
  match k with
  | WSum =>
    match res with
    | EVal v => EVal (Z.add acc v)
    | EFuel => EFuel
    | EFVal _ | EValS _ | EValB _ | EErr => EErr
    end
  | WMin =>
    match res with
    | EVal v => EVal (Z.min acc v)
    | EFuel => EFuel
    | EFVal _ | EValS _ | EValB _ | EErr => EErr
    end
  | WMax =>
    match res with
    | EVal v => EVal (Z.max acc v)
    | EFuel => EFuel
    | EFVal _ | EValS _ | EValB _ | EErr => EErr
    end
  | WCountN =>
    match count_contrib true cell res with
    | None => EFuel
    | Some d => EVal (Z.add acc d)
    end
  | WCountA =>
    match count_contrib false cell res with
    | None => EFuel
    | Some d => EVal (Z.add acc d)
    end
  | WAggSum =>
    match aggif_contrib true use_sum op lit res sumres with
    | None => EFuel
    | Some d => EVal (Z.add acc d)
    end
  | WAggCnt =>
    match aggif_contrib false false op lit res sumres with
    | None => EFuel
    | Some d => EVal (Z.add acc d)
    end
  | WCountV =>
    match cell with
    | CEmpty => EVal acc
    | _ =>
      match res with
      | EVal _ => EVal (Z.add acc 1%Z)
      | EFuel => EFuel
      | EFVal _ | EValS _ | EValB _ | EErr => EVal acc
      end
    end
  | WSumN =>
    match cell with
    | CEmpty => EVal acc
    | _ =>
      match res with
      | EVal v => EVal (Z.add acc v)
      | EFuel => EFuel
      | EFVal _ | EValS _ | EValB _ | EErr => EVal acc
      end
    end
  | WSumSqN =>
    match cell with
    | CEmpty => EVal acc
    | _ =>
      match res with
      | EVal v => EVal (Z.add acc (Z.mul v v))
      | EFuel => EFuel
      | EFVal _ | EValS _ | EValB _ | EErr => EVal acc
      end
    end
  end.

(* Combine the three statistical walks.  With n the count,
   s the sum, and q the sum of squares:
     population variance = (n*q - s*s) / n^2
     sample variance     = (n*q - s*s) / (n*(n-1))
   A non-positive denominator (empty population; single-cell sample)
   is EErr, matching Excel's #DIV/0!. *)
Definition var_combine (sample : bool) (cnt sm sq : EvalResult)
    : EvalResult :=
  match cnt with
  | EFuel => EFuel
  | EVal n =>
    match sm with
    | EFuel => EFuel
    | EVal s =>
      match sq with
      | EFuel => EFuel
      | EVal q =>
        let denom :=
          if sample then Z.mul n (Z.sub n 1%Z) else Z.mul n n in
        if Z.leb denom 0%Z then EErr
        else EVal (Z.div (Z.sub (Z.mul n q) (Z.mul s s)) denom)
      | EFVal _ | EValS _ | EValB _ | EErr => EErr
      end
    | EFVal _ | EValS _ | EValB _ | EErr => EErr
    end
  | EFVal _ | EValS _ | EValB _ | EErr => EErr
  end.

Definition stdev_combine (sample : bool) (cnt sm sq : EvalResult)
    : EvalResult :=
  match var_combine sample cnt sm sq with
  | EVal v => EVal (isqrt v)
  | r => r
  end.

Fixpoint eval_expr (fuel : nat) (visited : VisitedSet) (s : Sheet)
                   (e : Expr) : EvalResult :=
  match fuel with
  | O => EFuel
  | S fuel' =>
    match e with
    | EInt n => EVal n
    | EFloat f => EFVal f
    | ERef r =>
      if valid_ref r then
        if is_visited visited r then EErr
        else
          match get_cell s r with
          | CEmpty   => EVal 0%Z
          | CLit n   => EVal n
          | CFloat f => EFVal f
          | CStr s'  => EValS s'
          | CBool b  => EValB b
          | CForm e' => eval_expr fuel' (mark_visited visited r) s e'
          | CDate d  => EVal d
          | CHyperlink t _ => EValS t
          end
      else EErr
    | EAdd a b =>
      combine_num (fun va vb => EVal (Z.add va vb))
        (fun fa fb => float_result (PrimFloat.add fa fb))
        (eval_expr fuel' visited s a) (eval_expr fuel' visited s b)
    | ESub a b =>
      combine_num (fun va vb => EVal (Z.sub va vb))
        (fun fa fb => float_result (PrimFloat.sub fa fb))
        (eval_expr fuel' visited s a) (eval_expr fuel' visited s b)
    | EMul a b =>
      combine_num (fun va vb => EVal (Z.mul va vb))
        (fun fa fb => float_result (PrimFloat.mul fa fb))
        (eval_expr fuel' visited s a) (eval_expr fuel' visited s b)
    | EDiv a b =>
      combine_num div_zop div_fop
        (eval_expr fuel' visited s a) (eval_expr fuel' visited s b)
    | EEq a b =>
      combine_num
        (fun va vb => EVal (if Z.eqb va vb then 1%Z else 0%Z))
        (fun fa fb => EVal (if PrimFloat.eqb fa fb then 1%Z else 0%Z))
        (eval_expr fuel' visited s a) (eval_expr fuel' visited s b)
    | ELt a b =>
      combine_num
        (fun va vb => EVal (if Z.ltb va vb then 1%Z else 0%Z))
        (fun fa fb => EVal (if PrimFloat.ltb fa fb then 1%Z else 0%Z))
        (eval_expr fuel' visited s a) (eval_expr fuel' visited s b)
    | EGt a b =>
      combine_num
        (fun va vb => EVal (if Z.gtb va vb then 1%Z else 0%Z))
        (fun fa fb => EVal (if PrimFloat.ltb fb fa then 1%Z else 0%Z))
        (eval_expr fuel' visited s a) (eval_expr fuel' visited s b)
    | EIf c t e =>
      match eval_expr fuel' visited s c with
      | EVal 0%Z => eval_expr fuel' visited s e
      | EVal _   => eval_expr fuel' visited s t
      | EFVal f  =>
        if float_nonzero f then eval_expr fuel' visited s t
        else eval_expr fuel' visited s e
      | EValS _  => eval_expr fuel' visited s t
      | EValB true  => eval_expr fuel' visited s t
      | EValB false => eval_expr fuel' visited s e
      | EErr     => EErr
      | EFuel    => EFuel
      end
    | EMod a b =>
      combine_bin
        (fun va vb => if Z.eqb vb 0%Z then EErr
                      else EVal (Z.modulo va vb))
        (eval_expr fuel' visited s a) (eval_expr fuel' visited s b)
    | EPow a b =>
      (* A negative exponent with a non-zero base is the float
         reciprocal [1 / a^|b|]. *)
      combine_bin
        (fun va vb =>
          if Z.ltb vb 0%Z then
            if Z.eqb va 0%Z then EErr
            else
              let pw := float_pow_nat (float_of_z va) (neg_pow_exponent vb) in
              EFVal (PrimFloat.div (PrimFloat.of_uint63 1%uint63) pw)
          else EVal (Z.pow va vb))
        (eval_expr fuel' visited s a) (eval_expr fuel' visited s b)
    | ENot a =>
      match eval_expr fuel' visited s a with
      | EFuel => EFuel
      | EErr => EErr
      | ra =>
        match truth_of ra with
        | Some b => EVal (if b then 0%Z else 1%Z)
        | None => EErr
        end
      end
    | EAnd a b =>
      combine_truth andb
        (eval_expr fuel' visited s a) (eval_expr fuel' visited s b)
    | EOr a b =>
      combine_truth orb
        (eval_expr fuel' visited s a) (eval_expr fuel' visited s b)
    | ESum tl br =>
      walk_rows fuel' WSum CmpEq 0%Z 0 0 visited s
        (cell_col_of tl) (cell_col_of br)
        (cell_row_of tl) (cell_row_of br) 0%Z
    | ECount tl br =>
      let lc := cell_col_of tl in
      let hc := cell_col_of br in
      let lr := cell_row_of tl in
      let hr := cell_row_of br in
      if orb (PrimInt63.ltb hc lc) (PrimInt63.ltb hr lr) then EVal 0%Z
      else
        let cs := PrimInt63.add (PrimInt63.sub hc lc) 1 in
        let rs := PrimInt63.add (PrimInt63.sub hr lr) 1 in
        EVal (Uint63.to_Z (PrimInt63.mul cs rs))
    (* COUNT (numeric cells only) and COUNTA (non-empty
       cells).  Degenerate rectangles fall out of the walkers'
       boundary tests as EVal 0 with no special-casing. *)
    | ECountN tl br =>
      walk_rows fuel' WCountN CmpEq 0%Z 0 0 visited s
        (cell_col_of tl) (cell_col_of br)
        (cell_row_of tl) (cell_row_of br) 0%Z
    | ECountA tl br =>
      walk_rows fuel' WCountA CmpEq 0%Z 0 0 visited s
        (cell_col_of tl) (cell_col_of br)
        (cell_row_of tl) (cell_row_of br) 0%Z
    (* IF-aggregates.  The sum-range anchor turns into a
       constant (dc, dr) offset from each criteria cell. *)
    | ESumIf tl br op lit sumtl =>
      walk_rows fuel' WAggSum op lit
        (PrimInt63.sub (cell_col_of sumtl) (cell_col_of tl))
        (PrimInt63.sub (cell_row_of sumtl) (cell_row_of tl))
        visited s
        (cell_col_of tl) (cell_col_of br)
        (cell_row_of tl) (cell_row_of br) 0%Z
    | ECountIf tl br op lit =>
      walk_rows fuel' WAggCnt op lit 0 0 visited s
        (cell_col_of tl) (cell_col_of br)
        (cell_row_of tl) (cell_row_of br) 0%Z
    | EAvgIf tl br op lit sumtl =>
      let lc := cell_col_of tl in
      let hc := cell_col_of br in
      let lr := cell_row_of tl in
      let hr := cell_row_of br in
      let dc := PrimInt63.sub (cell_col_of sumtl) lc in
      let dr := PrimInt63.sub (cell_row_of sumtl) lr in
      avgif_combine
        (walk_rows fuel' WAggCnt op lit 0 0 visited s lc hc lr hr 0%Z)
        (walk_rows fuel' WAggSum op lit dc dr visited s lc hc lr hr 0%Z)
    | EVarSamp tl br =>
      let lc := cell_col_of tl in
      let hc := cell_col_of br in
      let lr := cell_row_of tl in
      let hr := cell_row_of br in
      var_combine true
        (walk_rows fuel' WCountV CmpEq 0%Z 0 0 visited s lc hc lr hr 0%Z)
        (walk_rows fuel' WSumN CmpEq 0%Z 0 0 visited s lc hc lr hr 0%Z)
        (walk_rows fuel' WSumSqN CmpEq 0%Z 0 0 visited s lc hc lr hr 0%Z)
    | EVarPop tl br =>
      let lc := cell_col_of tl in
      let hc := cell_col_of br in
      let lr := cell_row_of tl in
      let hr := cell_row_of br in
      var_combine false
        (walk_rows fuel' WCountV CmpEq 0%Z 0 0 visited s lc hc lr hr 0%Z)
        (walk_rows fuel' WSumN CmpEq 0%Z 0 0 visited s lc hc lr hr 0%Z)
        (walk_rows fuel' WSumSqN CmpEq 0%Z 0 0 visited s lc hc lr hr 0%Z)
    | EStdevSamp tl br =>
      let lc := cell_col_of tl in
      let hc := cell_col_of br in
      let lr := cell_row_of tl in
      let hr := cell_row_of br in
      stdev_combine true
        (walk_rows fuel' WCountV CmpEq 0%Z 0 0 visited s lc hc lr hr 0%Z)
        (walk_rows fuel' WSumN CmpEq 0%Z 0 0 visited s lc hc lr hr 0%Z)
        (walk_rows fuel' WSumSqN CmpEq 0%Z 0 0 visited s lc hc lr hr 0%Z)
    | EStdevPop tl br =>
      let lc := cell_col_of tl in
      let hc := cell_col_of br in
      let lr := cell_row_of tl in
      let hr := cell_row_of br in
      stdev_combine false
        (walk_rows fuel' WCountV CmpEq 0%Z 0 0 visited s lc hc lr hr 0%Z)
        (walk_rows fuel' WSumN CmpEq 0%Z 0 0 visited s lc hc lr hr 0%Z)
        (walk_rows fuel' WSumSqN CmpEq 0%Z 0 0 visited s lc hc lr hr 0%Z)
    (* String operators. *)
    | EUpper a =>
      match eval_expr fuel' visited s a with
      | EValS sv => EValS (str_upper sv)
      | EErr     => EErr
      | EFuel    => EFuel
      | _        => EErr
      end
    | ELower a =>
      match eval_expr fuel' visited s a with
      | EValS sv => EValS (str_lower sv)
      | EErr     => EErr
      | EFuel    => EFuel
      | _        => EErr
      end
    | ETrim a =>
      match eval_expr fuel' visited s a with
      | EValS sv => EValS (str_trim sv)
      | EErr     => EErr
      | EFuel    => EFuel
      | _        => EErr
      end
    | EFind n h =>
      combine_bins
        (fun sn sh =>
          let p := cp_find sn sh in
          if Z.eqb p 0%Z then EErr else EVal p)
        (eval_expr fuel' visited s n) (eval_expr fuel' visited s h)
    | EReplaceS t st ct rp =>
      match eval_expr fuel' visited s t,
            eval_expr fuel' visited s st,
            eval_expr fuel' visited s ct,
            eval_expr fuel' visited s rp with
      | EFuel, _, _, _ => EFuel
      | _, EFuel, _, _ => EFuel
      | _, _, EFuel, _ => EFuel
      | _, _, _, EFuel => EFuel
      | EErr, _, _, _ => EErr
      | _, EErr, _, _ => EErr
      | _, _, EErr, _ => EErr
      | _, _, _, EErr => EErr
      | EValS tv, EVal sv, EVal cv, EValS rv =>
          EValS (cp_replace tv sv cv rv)
      | _, _, _, _ => EErr
      end
    (* Materialize the range, combine over the list. *)
    | EMedian tl br =>
      match walk_list_rows fuel' visited s
              (cell_col_of tl) (cell_col_of br)
              (cell_row_of tl) (cell_row_of br) nil with
      | None => EFuel
      | Some xs =>
        match median_z xs with
        | Some m => EVal m
        | None => EErr
        end
      end
    | EModeV tl br =>
      match walk_list_rows fuel' visited s
              (cell_col_of tl) (cell_col_of br)
              (cell_row_of tl) (cell_row_of br) nil with
      | None => EFuel
      | Some xs =>
        match mode_z xs with
        | Some m => EVal m
        | None => EErr
        end
      end
    | ERank x tl br =>
      match eval_expr fuel' visited s x with
      | EFuel => EFuel
      | EVal v =>
        match walk_list_rows fuel' visited s
                (cell_col_of tl) (cell_col_of br)
                (cell_row_of tl) (cell_row_of br) nil with
        | None => EFuel
        | Some xs => EVal (rank_z v xs)
        end
      | EFVal _ | EValS _ | EValB _ | EErr => EErr
      end
    | EPercentile k tl br =>
      match eval_expr fuel' visited s k with
      | EFuel => EFuel
      | EVal kv =>
        match walk_list_rows fuel' visited s
                (cell_col_of tl) (cell_col_of br)
                (cell_row_of tl) (cell_row_of br) nil with
        | None => EFuel
        | Some xs =>
          match percentile_z kv xs with
          | Some p => EVal p
          | None => EErr
          end
        end
      | EFVal _ | EValS _ | EValB _ | EErr => EErr
      end
    | ENpvZ d tl br =>
      match eval_expr fuel' visited s d with
      | EFuel => EFuel
      | EVal dv =>
        if Z.ltb dv 1%Z then EErr
        else
          match walk_list_rows fuel' visited s
                  (cell_col_of tl) (cell_col_of br)
                  (cell_row_of tl) (cell_row_of br) nil with
          | None => EFuel
          (* The walker collects in reverse row-major order. *)
          | Some xs => EVal (npv_z dv (zlist_rev xs))
          end
      | EFVal _ | EValS _ | EValB _ | EErr => EErr
      end
    (* Exact-match lookups. *)
    | EVLookup x tl br cidx =>
      match eval_expr fuel' visited s x,
            eval_expr fuel' visited s cidx with
      | EFuel, _ | _, EFuel => EFuel
      | EVal xv, EVal ci =>
        if orb (Z.ltb ci 1%Z)
               (Z.ltb (Uint63.to_Z (PrimInt63.sub (cell_col_of br)
                                                  (cell_col_of tl)))
                      (Z.sub ci 1%Z))
        then EErr
        else
          match lookup_scan fuel' xv 0 1 visited s
                  (cell_col_of tl) (cell_row_of tl)
                  (cell_col_of br) (cell_row_of br) 0%Z
                  false 0%Z 0%Z with
          | EVal hit =>
            eval_at_ref fuel' visited s
              (mkRef (PrimInt63.add (cell_col_of tl)
                        (Uint63.of_Z (Z.sub ci 1%Z)))
                     (PrimInt63.add (cell_row_of tl)
                        (Uint63.of_Z hit)))
          | r => r
          end
      | _, _ => EErr
      end
    | EHLookup x tl br ridx =>
      match eval_expr fuel' visited s x,
            eval_expr fuel' visited s ridx with
      | EFuel, _ | _, EFuel => EFuel
      | EVal xv, EVal ri =>
        if orb (Z.ltb ri 1%Z)
               (Z.ltb (Uint63.to_Z (PrimInt63.sub (cell_row_of br)
                                                  (cell_row_of tl)))
                      (Z.sub ri 1%Z))
        then EErr
        else
          match lookup_scan fuel' xv 1 0 visited s
                  (cell_col_of tl) (cell_row_of tl)
                  (cell_col_of br) (cell_row_of br) 0%Z
                  false 0%Z 0%Z with
          | EVal hit =>
            eval_at_ref fuel' visited s
              (mkRef (PrimInt63.add (cell_col_of tl)
                        (Uint63.of_Z hit))
                     (PrimInt63.add (cell_row_of tl)
                        (Uint63.of_Z (Z.sub ri 1%Z))))
          | r => r
          end
      | _, _ => EErr
      end
    | EMatchV x tl br =>
      match eval_expr fuel' visited s x with
      | EFuel => EFuel
      | EVal xv =>
        match lookup_scan fuel' xv 0 1 visited s
                (cell_col_of tl) (cell_row_of tl)
                (cell_col_of tl) (cell_row_of br) 0%Z
                false 0%Z 0%Z with
        | EVal hit => EVal (Z.add hit 1%Z)
        | r => r
        end
      | EFVal _ | EValS _ | EValB _ | EErr => EErr
      end
    | EIndex tl br ridx cidx =>
      match eval_expr fuel' visited s ridx,
            eval_expr fuel' visited s cidx with
      | EFuel, _ | _, EFuel => EFuel
      | EVal ri, EVal ci =>
        if orb (orb (Z.ltb ri 1%Z) (Z.ltb ci 1%Z))
               (orb (Z.ltb (Uint63.to_Z (PrimInt63.sub (cell_row_of br)
                                                       (cell_row_of tl)))
                           (Z.sub ri 1%Z))
                    (Z.ltb (Uint63.to_Z (PrimInt63.sub (cell_col_of br)
                                                       (cell_col_of tl)))
                           (Z.sub ci 1%Z)))
        then EErr
        else
          eval_at_ref fuel' visited s
            (mkRef (PrimInt63.add (cell_col_of tl)
                      (Uint63.of_Z (Z.sub ci 1%Z)))
                   (PrimInt63.add (cell_row_of tl)
                      (Uint63.of_Z (Z.sub ri 1%Z))))
      | _, _ => EErr
      end
    (* Date functions. *)
    | EDate3 ye mo da =>
      match eval_expr fuel' visited s ye,
            eval_expr fuel' visited s mo,
            eval_expr fuel' visited s da with
      | EFuel, _, _ => EFuel
      | _, EFuel, _ => EFuel
      | _, _, EFuel => EFuel
      | EErr, _, _ => EErr
      | _, EErr, _ => EErr
      | _, _, EErr => EErr
      | EVal yv, EVal mv, EVal dv => EVal (date3_days yv mv dv)
      | _, _, _ => EErr
      end
    | EWeekdayF a =>
      match eval_expr fuel' visited s a with
      | EVal v => EVal (weekday_of_days v)
      | EErr   => EErr
      | EFuel  => EFuel
      | _      => EErr
      end
    | EEdateF a b =>
      combine_bin (fun va vb => EVal (edate_days va vb))
        (eval_expr fuel' visited s a) (eval_expr fuel' visited s b)
    | EEomonthF a b =>
      combine_bin (fun va vb => EVal (eomonth_days va vb))
        (eval_expr fuel' visited s a) (eval_expr fuel' visited s b)
    | EDatedif a b u =>
      match eval_expr fuel' visited s a,
            eval_expr fuel' visited s b,
            eval_expr fuel' visited s u with
      | EFuel, _, _ => EFuel
      | _, EFuel, _ => EFuel
      | _, _, EFuel => EFuel
      | EVal da, EVal db, EVal uv =>
        if Z.ltb db da then EErr
        else if Z.eqb uv 0%Z then EVal (Z.sub db da)
        else if Z.eqb uv 1%Z then EVal (datedif_months da db)
        else if Z.eqb uv 2%Z then EVal (datedif_years da db)
        else EErr
      | _, _, _ => EErr
      end
    (* Approximate-match lookups. *)
    | EVLookupA x tl br cidx =>
      match eval_expr fuel' visited s x,
            eval_expr fuel' visited s cidx with
      | EFuel, _ | _, EFuel => EFuel
      | EVal xv, EVal ci =>
        if orb (Z.ltb ci 1%Z)
               (Z.ltb (Uint63.to_Z (PrimInt63.sub (cell_col_of br)
                                                  (cell_col_of tl)))
                      (Z.sub ci 1%Z))
        then EErr
        else
          match lookup_scan fuel' xv 0 1 visited s
                  (cell_col_of tl) (cell_row_of tl)
                  (cell_col_of br) (cell_row_of br) 0%Z
                  true (-1)%Z 0%Z with
          | EVal hit =>
            eval_at_ref fuel' visited s
              (mkRef (PrimInt63.add (cell_col_of tl)
                        (Uint63.of_Z (Z.sub ci 1%Z)))
                     (PrimInt63.add (cell_row_of tl)
                        (Uint63.of_Z hit)))
          | r => r
          end
      | _, _ => EErr
      end
    | EHLookupA x tl br ridx =>
      match eval_expr fuel' visited s x,
            eval_expr fuel' visited s ridx with
      | EFuel, _ | _, EFuel => EFuel
      | EVal xv, EVal ri =>
        if orb (Z.ltb ri 1%Z)
               (Z.ltb (Uint63.to_Z (PrimInt63.sub (cell_row_of br)
                                                  (cell_row_of tl)))
                      (Z.sub ri 1%Z))
        then EErr
        else
          match lookup_scan fuel' xv 1 0 visited s
                  (cell_col_of tl) (cell_row_of tl)
                  (cell_col_of br) (cell_row_of br) 0%Z
                  true (-1)%Z 0%Z with
          | EVal hit =>
            eval_at_ref fuel' visited s
              (mkRef (PrimInt63.add (cell_col_of tl)
                        (Uint63.of_Z hit))
                     (PrimInt63.add (cell_row_of tl)
                        (Uint63.of_Z (Z.sub ri 1%Z))))
          | r => r
          end
      | _, _ => EErr
      end
    | EMatchA x tl br =>
      match eval_expr fuel' visited s x with
      | EFuel => EFuel
      | EVal xv =>
        match lookup_scan fuel' xv 0 1 visited s
                (cell_col_of tl) (cell_row_of tl)
                (cell_col_of tl) (cell_row_of br) 0%Z
                true (-1)%Z 0%Z with
        | EVal hit => EVal (Z.add hit 1%Z)
        | r => r
        end
      | EFVal _ | EValS _ | EValB _ | EErr => EErr
      end
    (* Wall clock. *)
    | ETodayF => EVal wall_clock_days
    | ENowF => EVal wall_clock_seconds
    (* Unseeded RAND: only reachable when a commit path skipped
       [subst_rand]. *)
    | ERand => EErr
    (* Seeded RANDBETWEEN: k is the baked Lehmer draw, in
       [1, RAND_M - 1].  The span guard keeps the modulo width under
       RAND_M so the saturating extracted subtraction and Coq's exact
       one classify identically. *)
    | ERandK k lo hi =>
      combine_bin
        (fun vlo vhi =>
          if Z.ltb vhi vlo then EErr
          else
            let span := Z.add (Z.sub vhi vlo) 1%Z in
            if Z.ltb RAND_M span then EErr
            else EVal (Z.add vlo (Z.modulo k span)))
        (eval_expr fuel' visited s lo) (eval_expr fuel' visited s hi)
    (* Coercions. *)
    | EToInt a =>
      match eval_expr fuel' visited s a with
      | EVal v   => EVal v
      | EFVal f  => EVal (float_trunc_z f)
      | EValS sv =>
        match str_to_z sv with
        | Some v => EVal v
        | None => EErr
        end
      | EValB b  => EVal (if b then 1%Z else 0%Z)
      | EErr     => EErr
      | EFuel    => EFuel
      end
    | EToFloat a =>
      match eval_expr fuel' visited s a with
      | EVal v   => EFVal (float_of_z v)
      | EFVal f  => EFVal f
      | EValB b  => EFVal (float_of_z (if b then 1%Z else 0%Z))
      | EValS _  => EErr
      | EErr     => EErr
      | EFuel    => EFuel
      end
    | EToStr a =>
      match eval_expr fuel' visited s a with
      | EVal v   => EValS (z_to_dec v)
      | EValS sv => EValS sv
      | EValB b  => EValS (if b then "TRUE"%pstring else "FALSE"%pstring)
      | EFVal _  => EErr
      | EErr     => EErr
      | EFuel    => EFuel
      end
    | EToBool a =>
      match eval_expr fuel' visited s a with
      | EVal v   => EValB (negb (Z.eqb v 0%Z))
      | EValB b  => EValB b
      | EValS sv =>
        if str_eqb (str_upper sv) "TRUE"%pstring then EValB true
        else if str_eqb (str_upper sv) "FALSE"%pstring then EValB false
        else EErr
      | EFVal _  => EErr
      | EErr     => EErr
      | EFuel    => EFuel
      end
    | EToDate a =>
      match eval_expr fuel' visited s a with
      | EVal v   => EVal v
      | EValS sv =>
        match str_to_date sv with
        | Some d => EVal d
        | None => EErr
        end
      | EValB _  => EErr
      | EFVal _  => EErr
      | EErr     => EErr
      | EFuel    => EFuel
      end
    | ETvm k r n x y d =>
      match eval_expr fuel' visited s r,
            eval_expr fuel' visited s n,
            eval_expr fuel' visited s x,
            eval_expr fuel' visited s y,
            eval_expr fuel' visited s d with
      | EFuel, _, _, _, _ => EFuel
      | _, EFuel, _, _, _ => EFuel
      | _, _, EFuel, _, _ => EFuel
      | _, _, _, EFuel, _ => EFuel
      | _, _, _, _, EFuel => EFuel
      | rr, rn, rx, ry, rd => tvm_result k rr rn rx ry rd
      end
    | EIrr g tl br =>
      match eval_expr fuel' visited s g with
      | EFuel => EFuel
      | EVal gv =>
        match walk_list_rows fuel' visited s
                (cell_col_of tl) (cell_col_of br)
                (cell_row_of tl) (cell_row_of br) nil with
        | None => EFuel
        | Some xs => irr_result (zlist_rev xs) (float_of_z gv)
        end
      | EFVal gf =>
        match walk_list_rows fuel' visited s
                (cell_col_of tl) (cell_col_of br)
                (cell_row_of tl) (cell_row_of br) nil with
        | None => EFuel
        | Some xs => irr_result (zlist_rev xs) gf
        end
      | EValS _ | EValB _ | EErr => EErr
      end
    | EAvg tl br =>
      let lc := cell_col_of tl in
      let hc := cell_col_of br in
      let lr := cell_row_of tl in
      let hr := cell_row_of br in
      if orb (PrimInt63.ltb hc lc) (PrimInt63.ltb hr lr) then EErr
      else
        let cs := PrimInt63.add (PrimInt63.sub hc lc) 1 in
        let rs := PrimInt63.add (PrimInt63.sub hr lr) 1 in
        let count := Uint63.to_Z (PrimInt63.mul cs rs) in
        if Z.eqb count 0%Z then EErr
        else
          match walk_rows fuel' WSum CmpEq 0%Z 0 0 visited s
                  lc hc lr hr 0%Z with
          | EVal sum => EVal (Z.div sum count)
          | r => r
          end
    | EIfErr a fb =>
      match eval_expr fuel' visited s a with
      | EVal v  => EVal v
      | EFVal f => EFVal f
      | EValS s' => EValS s'
      | EValB b => EValB b
      | EErr    => eval_expr fuel' visited s fb
      | EFuel   => EFuel
      end
    (* Float arithmetic.  Overflow saturates to the IEEE
       infinities; a NaN result (0/0, INF - INF, INF * 0) surfaces as
       an explicit EErr instead of flowing downstream as a value that
       compares unequal to itself. *)
    | EFAdd a b =>
      combine_binf
        (fun fa fb =>
          let r := PrimFloat.add fa fb in
          if PrimFloat.is_nan r then EErr else EFVal r)
        (eval_expr fuel' visited s a) (eval_expr fuel' visited s b)
    | EFSub a b =>
      combine_binf
        (fun fa fb =>
          let r := PrimFloat.sub fa fb in
          if PrimFloat.is_nan r then EErr else EFVal r)
        (eval_expr fuel' visited s a) (eval_expr fuel' visited s b)
    | EFMul a b =>
      combine_binf
        (fun fa fb =>
          let r := PrimFloat.mul fa fb in
          if PrimFloat.is_nan r then EErr else EFVal r)
        (eval_expr fuel' visited s a) (eval_expr fuel' visited s b)
    | EFDiv a b =>
      combine_binf
        (fun fa fb =>
          let r := PrimFloat.div fa fb in
          if PrimFloat.is_nan r then EErr else EFVal r)
        (eval_expr fuel' visited s a) (eval_expr fuel' visited s b)
    | EStr s' => EValS s'
    | EConcat a b =>
      combine_bins (fun sa sb => EValS (PrimString.cat sa sb))
        (eval_expr fuel' visited s a) (eval_expr fuel' visited s b)
    | ELen a =>
      match eval_expr fuel' visited s a with
      | EValS sv => EVal (cp_length sv)
      | EErr     => EErr
      | EFuel    => EFuel
      | _        => EErr
      end
    | ESubstr str start len =>
      match eval_expr fuel' visited s str,
            eval_expr fuel' visited s start,
            eval_expr fuel' visited s len with
      | EFuel, _, _ => EFuel
      | _, EFuel, _ => EFuel
      | _, _, EFuel => EFuel
      | EErr, _, _ => EErr
      | _, EErr, _ => EErr
      | _, _, EErr => EErr
      | EValS sv, EVal startv, EVal lenv =>
          EValS (cp_sub sv startv lenv)
      | _, _, _ => EErr
      end
    | EBool b => EValB b
    | EBNot a =>
      match eval_expr fuel' visited s a with
      | EValB b => EValB (negb b)
      | EErr    => EErr
      | EFuel   => EFuel
      | _       => EErr
      end
    | EBAnd a b =>
      match eval_expr fuel' visited s a, eval_expr fuel' visited s b with
      | EFuel, _ | _, EFuel => EFuel
      | EErr, _ | _, EErr => EErr
      | EValB ba, EValB bb => EValB (andb ba bb)
      | _, _ => EErr
      end
    | EBOr a b =>
      match eval_expr fuel' visited s a, eval_expr fuel' visited s b with
      | EFuel, _ | _, EFuel => EFuel
      | EErr, _ | _, EErr => EErr
      | EValB ba, EValB bb => EValB (orb ba bb)
      | _, _ => EErr
      end
    | EMin tl br =>
      let lc := cell_col_of tl in
      let hc := cell_col_of br in
      let lr := cell_row_of tl in
      let hr := cell_row_of br in
      if orb (PrimInt63.ltb hc lc) (PrimInt63.ltb hr lr) then EErr
      else
        match eval_at_ref fuel' visited s (mkRef lc lr) with
        | EVal seed => walk_rows fuel' WMin CmpEq 0%Z 0 0 visited s
                         lc hc lr hr seed
        | EFuel => EFuel
        | _ => EErr
        end
    | EMax tl br =>
      let lc := cell_col_of tl in
      let hc := cell_col_of br in
      let lr := cell_row_of tl in
      let hr := cell_row_of br in
      if orb (PrimInt63.ltb hc lc) (PrimInt63.ltb hr lr) then EErr
      else
        match eval_at_ref fuel' visited s (mkRef lc lr) with
        | EVal seed => walk_rows fuel' WMax CmpEq 0%Z 0 0 visited s
                         lc hc lr hr seed
        | EFuel => EFuel
        | _ => EErr
        end
    end
  end

with eval_at_ref (fuel : nat) (visited : VisitedSet) (s : Sheet)
                 (r : CellRef) : EvalResult :=
  match fuel with
  | O => EFuel
  | S fuel' =>
    if valid_ref r then
      if is_visited visited r then EErr
      else
        match get_cell s r with
        | CEmpty   => EVal 0%Z
        | CLit n   => EVal n
        | CFloat f => EFVal f
        | CStr s'  => EValS s'
        | CBool b  => EValB b
        | CForm e  => eval_expr fuel' (mark_visited visited r) s e
        | CDate d  => EVal d
        | CHyperlink t _ => EValS t
        end
    else EErr
  end

(* The one walker pair (see the WalkKind comment above): [walk_cols]
   folds one row segment cell by cell through [walk_step]; the
   second eval_at_ref read targets the offset sum cell only under
   WAggSum with the in-grid guard true, and re-reads the criteria
   cell otherwise (its result is then ignored by the step). *)
with walk_cols (fuel : nat) (k : WalkKind) (op : CmpOp) (lit : Z)
               (dc dr : int) (visited : VisitedSet) (s : Sheet)
               (col hc : int) (row : int) (acc : Z) : EvalResult :=
  match fuel with
  | O => EFuel
  | S fuel' =>
    if PrimInt63.ltb hc col then EVal acc
    else
      (* In-grid guard for the offset sum cell.  Written so the
         accept-set is identical under Coq's uint63 (where a
         "negative" offset wraps huge and fails ltb) and the
         extraction's int64 (where it goes negative and fails
         leb 0): exactly the in-grid refs pass. *)
      let use_sum :=
        andb (wants_sum k)
          (andb (andb (PrimInt63.leb 0 (PrimInt63.add col dc))
                      (PrimInt63.ltb (PrimInt63.add col dc) NUM_COLS))
                (andb (PrimInt63.leb 0 (PrimInt63.add row dr))
                      (PrimInt63.ltb (PrimInt63.add row dr) NUM_ROWS))) in
      match walk_step k op lit use_sum
              (get_cell s (mkRef col row))
              (eval_at_ref fuel' visited s (mkRef col row))
              (eval_at_ref fuel' visited s
                 (if use_sum
                  then mkRef (PrimInt63.add col dc) (PrimInt63.add row dr)
                  else mkRef col row))
              acc with
      | EVal acc' => walk_cols fuel' k op lit dc dr visited s
                       (PrimInt63.add col 1) hc row acc'
      | EFVal _ => EErr
      | EValS _ => EErr
      | EValB _ => EErr
      | EErr    => EErr
      | EFuel   => EFuel
      end
  end

with walk_rows (fuel : nat) (k : WalkKind) (op : CmpOp) (lit : Z)
               (dc dr : int) (visited : VisitedSet) (s : Sheet)
               (lc hc : int) (row hr : int) (acc : Z) : EvalResult :=
  match fuel with
  | O => EFuel
  | S fuel' =>
    if PrimInt63.ltb hr row then EVal acc
    else
      match walk_cols fuel' k op lit dc dr visited s lc hc row acc with
      | EVal acc' => walk_rows fuel' k op lit dc dr visited s lc hc
                       (PrimInt63.add row 1) hr acc'
      | EFVal _   => EErr
      | EValS _   => EErr
      | EValB _   => EErr
      | EErr      => EErr
      | EFuel     => EFuel
      end
  end

(* Materialize a rectangle's numeric cells into a
   list Z (reverse row-major order).  None propagates fuel
   exhaustion; non-numeric cells are skipped via
   [list_cell_contrib]. *)
with walk_list_cols (fuel : nat) (visited : VisitedSet) (s : Sheet)
                    (col hc : int) (row : int) (acc : list Z)
                    : option (list Z) :=
  match fuel with
  | O => None
  | S fuel' =>
    if PrimInt63.ltb hc col then Some acc
    else
      match list_cell_contrib (get_cell s (mkRef col row))
              (eval_at_ref fuel' visited s (mkRef col row)) acc with
      | None => None
      | Some acc' => walk_list_cols fuel' visited s
                       (PrimInt63.add col 1) hc row acc'
      end
  end

with walk_list_rows (fuel : nat) (visited : VisitedSet) (s : Sheet)
                    (lc hc : int) (row hr : int) (acc : list Z)
                    : option (list Z) :=
  match fuel with
  | O => None
  | S fuel' =>
    if PrimInt63.ltb hr row then Some acc
    else
      match walk_list_cols fuel' visited s lc hc row acc with
      | None => None
      | Some acc' => walk_list_rows fuel' visited s lc hc
                       (PrimInt63.add row 1) hr acc'
      end
  end

(* Directional exact-match scan.  Steps by (dx, dy) from
   (col, row) while inside (hc, hr).  Exact mode (approx = false)
   returns the 0-based step count of the first cell whose integer
   value equals x, EErr when the scan walks off the rectangle without
   a hit.  Approximate mode (approx = true) scans the whole stripe
   and returns the first step attaining the largest value <= x,
   carried in the (bs, bv) accumulators (bs < 0 = none yet); EErr
   when every cell exceeds x.  Non-integer cells never match in
   either mode (Excel's convention). *)
with lookup_scan (fuel : nat) (x : Z) (dx dy : int)
                 (visited : VisitedSet) (s : Sheet)
                 (col row hc hr : int) (step : Z)
                 (approx : bool) (bs bv : Z) : EvalResult :=
  match fuel with
  | O => EFuel
  | S fuel' =>
    if orb (PrimInt63.ltb hc col) (PrimInt63.ltb hr row) then
      (* Off the rectangle: exact mode misses; approximate mode
         returns the best step recorded, if any. *)
      (if approx then (if Z.ltb bs 0%Z then EErr else EVal bs)
       else EErr)
    else
      match eval_at_ref fuel' visited s (mkRef col row) with
      | EFuel => EFuel
      | EVal v =>
        if approx then
          (* Track the first step attaining the maximum value <= x. *)
          if andb (Z.leb v x) (orb (Z.ltb bs 0%Z) (Z.ltb bv v)) then
            lookup_scan fuel' x dx dy visited s
              (PrimInt63.add col dx) (PrimInt63.add row dy) hc hr
              (Z.add step 1%Z) approx step v
          else
            lookup_scan fuel' x dx dy visited s
              (PrimInt63.add col dx) (PrimInt63.add row dy) hc hr
              (Z.add step 1%Z) approx bs bv
        else if Z.eqb v x then EVal step
        else lookup_scan fuel' x dx dy visited s
               (PrimInt63.add col dx) (PrimInt63.add row dy) hc hr
               (Z.add step 1%Z) approx bs bv
      | EFVal _ | EValS _ | EValB _ | EErr =>
        lookup_scan fuel' x dx dy visited s
          (PrimInt63.add col dx) (PrimInt63.add row dy) hc hr
          (Z.add step 1%Z) approx bs bv
      end
  end.

Definition eval_cell (fuel : nat) (s : Sheet) (r : CellRef) : EvalResult :=
  match get_cell s r with
  | CEmpty   => EVal 0%Z
  | CLit n   => EVal n
  | CFloat f => EFVal f
  | CStr s'  => EValS s'
  | CBool b  => EValB b
  | CForm e  => eval_expr fuel (mark_visited empty_visited r) s e
  | CDate d  => EVal d
  | CHyperlink t _ => EValS t
  end.

Definition DEFAULT_FUEL : nat := 4000.

(* ----- Commit-time randomness substitution ------------------------ *)
(* Walk a freshly parsed expression threading the Lehmer state [st]:
   every ERand bakes into an EFloat draw in [0, 1), every ERandK's
   first field is rewritten to a fresh integer draw.  Distinct
   random nodes inside one formula therefore draw distinct values,
   and re-committing the same source under the same (seed, cell)
   reproduces the same tree. *)
Fixpoint subst_rand (st : Z) (e : Expr) : Expr * Z :=
  match e with
  | EInt _ | ERef _ | EFloat _ | EStr _ | EBool _
  | ESum _ _ | EAvg _ _ | ECount _ _ | EMin _ _ | EMax _ _
  | ECountN _ _ | ECountA _ _
  | ESumIf _ _ _ _ _ | ECountIf _ _ _ _ | EAvgIf _ _ _ _ _
  | EVarSamp _ _ | EVarPop _ _ | EStdevSamp _ _ | EStdevPop _ _
  | EMedian _ _ | EModeV _ _
  | ETodayF | ENowF => (e, st)
  | ERand =>
    let st' := lcg_step st in
    (EFloat (PrimFloat.div (float_of_z st') (float_of_z RAND_M)), st')
  | ERandK _ lo hi =>
    let st' := lcg_step st in
    let '(lo', st1) := subst_rand st' lo in
    let '(hi', st2) := subst_rand st1 hi in
    (ERandK st' lo' hi', st2)
  | EAdd a b =>
    let '(a', st1) := subst_rand st a in
    let '(b', st2) := subst_rand st1 b in (EAdd a' b', st2)
  | ESub a b =>
    let '(a', st1) := subst_rand st a in
    let '(b', st2) := subst_rand st1 b in (ESub a' b', st2)
  | EMul a b =>
    let '(a', st1) := subst_rand st a in
    let '(b', st2) := subst_rand st1 b in (EMul a' b', st2)
  | EDiv a b =>
    let '(a', st1) := subst_rand st a in
    let '(b', st2) := subst_rand st1 b in (EDiv a' b', st2)
  | EEq a b =>
    let '(a', st1) := subst_rand st a in
    let '(b', st2) := subst_rand st1 b in (EEq a' b', st2)
  | ELt a b =>
    let '(a', st1) := subst_rand st a in
    let '(b', st2) := subst_rand st1 b in (ELt a' b', st2)
  | EGt a b =>
    let '(a', st1) := subst_rand st a in
    let '(b', st2) := subst_rand st1 b in (EGt a' b', st2)
  | EIf c t f =>
    let '(c', st1) := subst_rand st c in
    let '(t', st2) := subst_rand st1 t in
    let '(f', st3) := subst_rand st2 f in (EIf c' t' f', st3)
  | EMod a b =>
    let '(a', st1) := subst_rand st a in
    let '(b', st2) := subst_rand st1 b in (EMod a' b', st2)
  | EPow a b =>
    let '(a', st1) := subst_rand st a in
    let '(b', st2) := subst_rand st1 b in (EPow a' b', st2)
  | ENot a =>
    let '(a', st1) := subst_rand st a in (ENot a', st1)
  | EAnd a b =>
    let '(a', st1) := subst_rand st a in
    let '(b', st2) := subst_rand st1 b in (EAnd a' b', st2)
  | EOr a b =>
    let '(a', st1) := subst_rand st a in
    let '(b', st2) := subst_rand st1 b in (EOr a' b', st2)
  | EIfErr a fb =>
    let '(a', st1) := subst_rand st a in
    let '(fb', st2) := subst_rand st1 fb in (EIfErr a' fb', st2)
  | EFAdd a b =>
    let '(a', st1) := subst_rand st a in
    let '(b', st2) := subst_rand st1 b in (EFAdd a' b', st2)
  | EFSub a b =>
    let '(a', st1) := subst_rand st a in
    let '(b', st2) := subst_rand st1 b in (EFSub a' b', st2)
  | EFMul a b =>
    let '(a', st1) := subst_rand st a in
    let '(b', st2) := subst_rand st1 b in (EFMul a' b', st2)
  | EFDiv a b =>
    let '(a', st1) := subst_rand st a in
    let '(b', st2) := subst_rand st1 b in (EFDiv a' b', st2)
  | EConcat a b =>
    let '(a', st1) := subst_rand st a in
    let '(b', st2) := subst_rand st1 b in (EConcat a' b', st2)
  | ELen a =>
    let '(a', st1) := subst_rand st a in (ELen a', st1)
  | ESubstr a b c =>
    let '(a', st1) := subst_rand st a in
    let '(b', st2) := subst_rand st1 b in
    let '(c', st3) := subst_rand st2 c in (ESubstr a' b' c', st3)
  | EBNot a =>
    let '(a', st1) := subst_rand st a in (EBNot a', st1)
  | EBAnd a b =>
    let '(a', st1) := subst_rand st a in
    let '(b', st2) := subst_rand st1 b in (EBAnd a' b', st2)
  | EBOr a b =>
    let '(a', st1) := subst_rand st a in
    let '(b', st2) := subst_rand st1 b in (EBOr a' b', st2)
  | EUpper a =>
    let '(a', st1) := subst_rand st a in (EUpper a', st1)
  | ELower a =>
    let '(a', st1) := subst_rand st a in (ELower a', st1)
  | ETrim a =>
    let '(a', st1) := subst_rand st a in (ETrim a', st1)
  | EFind a b =>
    let '(a', st1) := subst_rand st a in
    let '(b', st2) := subst_rand st1 b in (EFind a' b', st2)
  | EReplaceS a b c d =>
    let '(a', st1) := subst_rand st a in
    let '(b', st2) := subst_rand st1 b in
    let '(c', st3) := subst_rand st2 c in
    let '(d', st4) := subst_rand st3 d in (EReplaceS a' b' c' d', st4)
  | ERank x tl br =>
    let '(x', st1) := subst_rand st x in (ERank x' tl br, st1)
  | EPercentile x tl br =>
    let '(x', st1) := subst_rand st x in (EPercentile x' tl br, st1)
  | ENpvZ x tl br =>
    let '(x', st1) := subst_rand st x in (ENpvZ x' tl br, st1)
  | EVLookup x tl br i =>
    let '(x', st1) := subst_rand st x in
    let '(i', st2) := subst_rand st1 i in (EVLookup x' tl br i', st2)
  | EHLookup x tl br i =>
    let '(x', st1) := subst_rand st x in
    let '(i', st2) := subst_rand st1 i in (EHLookup x' tl br i', st2)
  | EMatchV x tl br =>
    let '(x', st1) := subst_rand st x in (EMatchV x' tl br, st1)
  | EIndex tl br a b =>
    let '(a', st1) := subst_rand st a in
    let '(b', st2) := subst_rand st1 b in (EIndex tl br a' b', st2)
  | EDate3 a b c =>
    let '(a', st1) := subst_rand st a in
    let '(b', st2) := subst_rand st1 b in
    let '(c', st3) := subst_rand st2 c in (EDate3 a' b' c', st3)
  | EWeekdayF a =>
    let '(a', st1) := subst_rand st a in (EWeekdayF a', st1)
  | EEdateF a b =>
    let '(a', st1) := subst_rand st a in
    let '(b', st2) := subst_rand st1 b in (EEdateF a' b', st2)
  | EEomonthF a b =>
    let '(a', st1) := subst_rand st a in
    let '(b', st2) := subst_rand st1 b in (EEomonthF a' b', st2)
  | EDatedif a b c =>
    let '(a', st1) := subst_rand st a in
    let '(b', st2) := subst_rand st1 b in
    let '(c', st3) := subst_rand st2 c in (EDatedif a' b' c', st3)
  | EVLookupA x tl br i =>
    let '(x', st1) := subst_rand st x in
    let '(i', st2) := subst_rand st1 i in (EVLookupA x' tl br i', st2)
  | EHLookupA x tl br i =>
    let '(x', st1) := subst_rand st x in
    let '(i', st2) := subst_rand st1 i in (EHLookupA x' tl br i', st2)
  | EMatchA x tl br =>
    let '(x', st1) := subst_rand st x in (EMatchA x' tl br, st1)
  | EToInt a =>
    let '(a', st1) := subst_rand st a in (EToInt a', st1)
  | EToFloat a =>
    let '(a', st1) := subst_rand st a in (EToFloat a', st1)
  | EToStr a =>
    let '(a', st1) := subst_rand st a in (EToStr a', st1)
  | EToBool a =>
    let '(a', st1) := subst_rand st a in (EToBool a', st1)
  | EToDate a =>
    let '(a', st1) := subst_rand st a in (EToDate a', st1)
  | ETvm k a b c d e =>
    let '(a', st1) := subst_rand st a in
    let '(b', st2) := subst_rand st1 b in
    let '(c', st3) := subst_rand st2 c in
    let '(d', st4) := subst_rand st3 d in
    let '(e', st5) := subst_rand st4 e in (ETvm k a' b' c' d' e', st5)
  | EIrr g tl br =>
    let '(g', st1) := subst_rand st g in (EIrr g' tl br, st1)
  end.

(* Bake the randomness of a freshly parsed formula for cell index
   [ci] under workbook seed [seed]. *)
Definition seed_formula (seed ci : Z) (e : Expr) : Expr :=
  fst (subst_rand (rand_salt seed ci) e).

Theorem subst_rand_pure_tree_unchanged :
  forall st a b, subst_rand st (EAdd (EInt a) (EInt b))
                 = (EAdd (EInt a) (EInt b), st).
Proof. reflexivity. Qed.

Theorem subst_rand_bakes_rand :
  match fst (subst_rand 1%Z ERand) with
  | EFloat _ => True
  | _ => False
  end.
Proof. vm_compute. exact I. Qed.

Theorem subst_rand_distinct_draws :
  match fst (subst_rand 1%Z
               (EAdd (ERandK 0%Z (EInt 1%Z) (EInt 1000000%Z))
                     (ERandK 0%Z (EInt 1%Z) (EInt 1000000%Z)))) with
  | EAdd (ERandK k1 _ _) (ERandK k2 _ _) => negb (Z.eqb k1 k2) = true
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.

Theorem seed_formula_deterministic :
  seed_formula 20608%Z 5%Z (ERandK 0%Z (EInt 1%Z) (EInt 6%Z))
  = seed_formula 20608%Z 5%Z (ERandK 0%Z (EInt 1%Z) (EInt 6%Z)).
Proof. reflexivity. Qed.

(* The baked draw lands in [lo, hi] through the evaluator. *)
Theorem eval_randk_in_span :
  match seed_formula 20608%Z 5%Z (ERandK 0%Z (EInt 1%Z) (EInt 6%Z)) with
  | ERandK k lo hi =>
    match eval_expr 3 empty_visited new_sheet (ERandK k lo hi) with
    | EVal v => andb (Z.leb 1%Z v) (Z.leb v 6%Z) = true
    | _ => False
    end
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.

Theorem eval_randk_concrete :
  eval_expr 3 empty_visited new_sheet
    (ERandK 7%Z (EInt 1%Z) (EInt 6%Z)) = EVal 2%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem eval_randk_reversed_err :
  eval_expr 3 empty_visited new_sheet
    (ERandK 7%Z (EInt 6%Z) (EInt 1%Z)) = EErr.
Proof. vm_compute. reflexivity. Qed.

Theorem eval_rand_unseeded_err :
  eval_expr 3 empty_visited new_sheet ERand = EErr.
Proof. vm_compute. reflexivity. Qed.

Definition smoke : EvalResult :=
  let a1 := mkRef 0 0 in
  let b1 := mkRef 1 0 in
  let c1 := mkRef 2 0 in
  let s0 := new_sheet in
  let s1 := set_cell s0 a1 (CLit 2%Z) in
  let s2 := set_cell s1 b1 (CLit 3%Z) in
  let s3 := set_cell s2 c1
    (CForm (EMul (EAdd (ERef a1) (ERef b1)) (EInt 7%Z))) in
  eval_cell DEFAULT_FUEL s3 c1.

(* --- Theorems ----------------------------------------------------- *)

Theorem eval_empty : forall s r fuel,
  get_cell s r = CEmpty -> eval_cell fuel s r = EVal 0%Z.
Proof. intros s r fuel H. unfold eval_cell. rewrite H. reflexivity. Qed.

Theorem eval_lit : forall s r n fuel,
  get_cell s r = CLit n -> eval_cell fuel s r = EVal n.
Proof. intros s r n fuel H. unfold eval_cell. rewrite H. reflexivity. Qed.

Theorem get_set_eq : forall s r c,
  PrimInt63.ltb (cell_index r) (PrimArray.length s) = true ->
  get_cell (set_cell s r c) r = c.
Proof.
  intros s r c Hbound.
  unfold get_cell, set_cell.
  exact (@get_set_same Cell s (cell_index r) c Hbound).
Qed.

Theorem get_set_neq : forall s r1 r2 c,
  cell_index r1 <> cell_index r2 ->
  get_cell (set_cell s r2 c) r1 = get_cell s r1.
Proof.
  intros s r1 r2 c Hneq.
  unfold get_cell, set_cell.
  exact (@get_set_other Cell s (cell_index r2) (cell_index r1) c
    (fun H => Hneq (eq_sym H))).
Qed.

Theorem smoke_computes : smoke = EVal 35%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem eval_self_cycle_diverges :
  let r := mkRef 0 0 in
  let s := set_cell new_sheet r (CForm (ERef r)) in
  eval_cell DEFAULT_FUEL s r = EErr.
Proof. vm_compute. reflexivity. Qed.

Theorem eval_divzero :
  let r := mkRef 0 0 in
  let s := set_cell new_sheet r
    (CForm (EDiv (EInt 1%Z) (EInt 0%Z))) in
  eval_cell DEFAULT_FUEL s r = EErr.
Proof. vm_compute. reflexivity. Qed.

Theorem eval_if_then :
  let r := mkRef 0 0 in
  let s := set_cell new_sheet r
    (CForm (EIf (EInt 1%Z) (EInt 7%Z) (EInt 99%Z))) in
  eval_cell DEFAULT_FUEL s r = EVal 7%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem eval_if_else :
  let r := mkRef 0 0 in
  let s := set_cell new_sheet r
    (CForm (EIf (EInt 0%Z) (EInt 7%Z) (EInt 99%Z))) in
  eval_cell DEFAULT_FUEL s r = EVal 99%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem eval_eq_refl :
  let r := mkRef 0 0 in
  let s := set_cell new_sheet r
    (CForm (EEq (EInt 42%Z) (EInt 42%Z))) in
  eval_cell DEFAULT_FUEL s r = EVal 1%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem eval_eq_distinct :
  let r := mkRef 0 0 in
  let s := set_cell new_sheet r
    (CForm (EEq (EInt 1%Z) (EInt 2%Z))) in
  eval_cell DEFAULT_FUEL s r = EVal 0%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem eval_lt_true :
  let r := mkRef 0 0 in
  let s := set_cell new_sheet r
    (CForm (ELt (EInt 1%Z) (EInt 2%Z))) in
  eval_cell DEFAULT_FUEL s r = EVal 1%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem eval_gt_false :
  let r := mkRef 0 0 in
  let s := set_cell new_sheet r
    (CForm (EGt (EInt 1%Z) (EInt 2%Z))) in
  eval_cell DEFAULT_FUEL s r = EVal 0%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem is_visited_eval_ref_err : forall fuel visited s r,
  is_visited visited r = true ->
  eval_expr (S fuel) visited s (ERef r) = EErr.
Proof.
  intros fuel visited s r H. simpl.
  destruct (valid_ref r); [rewrite H|]; reflexivity.
Qed.

(* A reference outside the grid (#REF!) is an error. *)
Theorem invalid_ref_eval_err : forall fuel visited s r,
  valid_ref r = false ->
  eval_expr (S fuel) visited s (ERef r) = EErr.
Proof. intros fuel visited s r H. simpl. rewrite H. reflexivity. Qed.

(* --- Friendly preconditions for callers ----------------------------- *)

Lemma length_new_sheet : PrimArray.length new_sheet = GRID_SIZE.
Proof. vm_compute. reflexivity. Qed.

Lemma length_set_cell : forall s r c,
  PrimArray.length (set_cell s r c) = PrimArray.length s.
Proof.
  intros s r c. unfold set_cell.
  apply (@length_set Cell s (cell_index r) c).
Qed.

Lemma cell_index_in_grid_general :
  forall (NC NR : int) (r : CellRef),
    PrimInt63.ltb (ref_col r) NC = true ->
    PrimInt63.ltb (ref_row r) NR = true ->
    (to_Z NC * to_Z NR < wB)%Z ->
    (0 < to_Z NC)%Z ->
    PrimInt63.ltb
      (PrimInt63.add (PrimInt63.mul (ref_row r) NC) (ref_col r))
      (PrimInt63.mul NC NR) = true.
Proof.
  intros NC NR r Hcol Hrow Hfit Hpos.
  rewrite ltb_spec in Hcol, Hrow.
  apply ltb_spec.
  pose proof (to_Z_bounded (ref_col r)).
  pose proof (to_Z_bounded (ref_row r)).
  pose proof (to_Z_bounded NC).
  pose proof (to_Z_bounded NR).
  rewrite add_spec, !mul_spec.
  rewrite (Z.mod_small (to_Z NC * to_Z NR)) by lia.
  rewrite (Z.mod_small (to_Z (ref_row r) * to_Z NC)) by nia.
  rewrite Z.mod_small.
  - nia.
  - split.
    + apply Z.add_nonneg_nonneg; lia.
    + nia.
Qed.

Lemma cell_index_in_grid : forall r,
  valid_ref r = true ->
  PrimInt63.ltb (cell_index r) GRID_SIZE = true.
Proof.
  intros r Hv.
  unfold valid_ref in Hv.
  apply Bool.andb_true_iff in Hv as [Hcol Hrow].
  unfold cell_index, GRID_SIZE.
  apply cell_index_in_grid_general; try assumption.
  - assert (to_Z NUM_COLS = 260%Z) by reflexivity.
    assert (to_Z NUM_ROWS = 200%Z) by reflexivity.
    assert (wB = 9223372036854775808%Z) by reflexivity.
    nia.
  - assert (to_Z NUM_COLS = 260%Z) by reflexivity. lia.
Qed.

Theorem get_set_eq_valid : forall s r c,
  PrimArray.length s = GRID_SIZE ->
  valid_ref r = true ->
  get_cell (set_cell s r c) r = c.
Proof.
  intros s r c Hlen Hv.
  apply get_set_eq.
  rewrite Hlen.
  apply cell_index_in_grid; assumption.
Qed.

(* --- Sheet well-formedness ----------------------------------------- *)

Definition well_formed_sheet (s : Sheet) : Prop :=
  PrimArray.length s = GRID_SIZE.

Lemma new_sheet_wf : well_formed_sheet new_sheet.
Proof. unfold well_formed_sheet. apply length_new_sheet. Qed.

Lemma set_cell_preserves_wf : forall s r c,
  well_formed_sheet s -> well_formed_sheet (set_cell s r c).
Proof.
  unfold well_formed_sheet. intros s r c H.
  rewrite length_set_cell. exact H.
Qed.

Theorem get_set_eq_wf : forall s r c,
  well_formed_sheet s ->
  valid_ref r = true ->
  get_cell (set_cell s r c) r = c.
Proof.
  unfold well_formed_sheet. intros s r c H Hv.
  apply get_set_eq_valid; assumption.
Qed.

(* --- cellref_eqb soundness ----------------------------------------- *)

Lemma cellref_eqb_sound : forall r1 r2,
  cellref_eqb r1 r2 = true <-> r1 = r2.
Proof.
  intros [c1 r1] [c2 r2]. unfold cellref_eqb. simpl.
  rewrite Bool.andb_true_iff.
  split.
  - intros [Hc Hr].
    apply eqb_correct in Hc.
    apply eqb_correct in Hr.
    subst. reflexivity.
  - intros Heq. injection Heq as Hc Hr. subst.
    split; apply eqb_refl.
Qed.

Lemma cellref_eqb_refl : forall r,
  cellref_eqb r r = true.
Proof.
  intros r. apply cellref_eqb_sound. reflexivity.
Qed.

Lemma cell_index_inj : forall r1 r2,
  valid_ref r1 = true -> valid_ref r2 = true ->
  cell_index r1 = cell_index r2 ->
  r1 = r2.
Proof.
  intros [c1 rw1] [c2 rw2] Hv1 Hv2 Hidx.
  unfold valid_ref in *. simpl in *.
  apply Bool.andb_true_iff in Hv1 as [Hc1 Hr1].
  apply Bool.andb_true_iff in Hv2 as [Hc2 Hr2].
  rewrite ltb_spec in Hc1, Hr1, Hc2, Hr2.
  unfold cell_index in Hidx. simpl in Hidx.
  pose proof (to_Z_bounded c1).
  pose proof (to_Z_bounded c2).
  pose proof (to_Z_bounded rw1).
  pose proof (to_Z_bounded rw2).
  assert (E1 : to_Z NUM_COLS = 260%Z) by reflexivity.
  assert (E2 : to_Z NUM_ROWS = 200%Z) by reflexivity.
  assert (EwB : wB = 9223372036854775808%Z) by reflexivity.
  rewrite E1 in *. rewrite E2 in *. rewrite EwB in *.
  apply (f_equal to_Z) in Hidx.
  rewrite !add_spec, !mul_spec in Hidx.
  rewrite !(Z.mod_small (to_Z _ * 260)) in Hidx by nia.
  rewrite !Z.mod_small in Hidx by nia.
  assert (Hr_eq : to_Z rw1 = to_Z rw2) by nia.
  assert (Hc_eq : to_Z c1 = to_Z c2) by nia.
  apply to_Z_inj in Hr_eq.
  apply to_Z_inj in Hc_eq.
  subst. reflexivity.
Qed.

(* --- Algebraic lifts from Z --------------------------------------- *)

Theorem eval_add_lit : forall a b fuel visited s,
  eval_expr (S (S fuel)) visited s (EAdd (EInt a) (EInt b)) =
    EVal (Z.add a b).
Proof. reflexivity. Qed.

Theorem eval_sub_lit : forall a b fuel visited s,
  eval_expr (S (S fuel)) visited s (ESub (EInt a) (EInt b)) =
    EVal (Z.sub a b).
Proof. reflexivity. Qed.

Theorem eval_mul_lit : forall a b fuel visited s,
  eval_expr (S (S fuel)) visited s (EMul (EInt a) (EInt b)) =
    EVal (Z.mul a b).
Proof. reflexivity. Qed.

Theorem eval_add_comm : forall a b fuel visited s,
  eval_expr (S (S fuel)) visited s (EAdd (EInt a) (EInt b)) =
  eval_expr (S (S fuel)) visited s (EAdd (EInt b) (EInt a)).
Proof.
  intros. rewrite !eval_add_lit. f_equal. apply Z.add_comm.
Qed.

Theorem eval_mul_comm : forall a b fuel visited s,
  eval_expr (S (S fuel)) visited s (EMul (EInt a) (EInt b)) =
  eval_expr (S (S fuel)) visited s (EMul (EInt b) (EInt a)).
Proof.
  intros. rewrite !eval_mul_lit. f_equal. apply Z.mul_comm.
Qed.

Theorem eval_add_zero_l : forall a fuel visited s,
  eval_expr (S (S fuel)) visited s (EAdd (EInt 0%Z) (EInt a)) = EVal a.
Proof. reflexivity. Qed.

Theorem eval_mul_one_l : forall a fuel visited s,
  eval_expr (S (S fuel)) visited s (EMul (EInt 1%Z) (EInt a)) = EVal a.
Proof.
  intros. rewrite eval_mul_lit. rewrite Z.mul_1_l. reflexivity.
Qed.

Theorem eval_eq_lit : forall a b fuel visited s,
  eval_expr (S (S fuel)) visited s (EEq (EInt a) (EInt b)) =
    EVal (if Z.eqb a b then 1%Z else 0%Z).
Proof. reflexivity. Qed.

Theorem eval_lt_lit : forall a b fuel visited s,
  eval_expr (S (S fuel)) visited s (ELt (EInt a) (EInt b)) =
    EVal (if Z.ltb a b then 1%Z else 0%Z).
Proof. reflexivity. Qed.

(* --- Compositional evaluation over arbitrary subexpressions ------- *)

Lemma eval_expr_compositional_add :
  forall fuel visited s a b va vb,
    eval_expr fuel visited s a = EVal va ->
    eval_expr fuel visited s b = EVal vb ->
    eval_expr (S fuel) visited s (EAdd a b) = EVal (Z.add va vb).
Proof. intros. simpl. rewrite H, H0. reflexivity. Qed.

Lemma eval_expr_compositional_sub :
  forall fuel visited s a b va vb,
    eval_expr fuel visited s a = EVal va ->
    eval_expr fuel visited s b = EVal vb ->
    eval_expr (S fuel) visited s (ESub a b) = EVal (Z.sub va vb).
Proof. intros. simpl. rewrite H, H0. reflexivity. Qed.

Lemma eval_expr_compositional_mul :
  forall fuel visited s a b va vb,
    eval_expr fuel visited s a = EVal va ->
    eval_expr fuel visited s b = EVal vb ->
    eval_expr (S fuel) visited s (EMul a b) = EVal (Z.mul va vb).
Proof. intros. simpl. rewrite H, H0. reflexivity. Qed.

Lemma eval_div_unfold : forall fuel visited s a b,
  eval_expr (S fuel) visited s (EDiv a b) =
  combine_num div_zop div_fop
    (eval_expr fuel visited s a) (eval_expr fuel visited s b).
Proof. reflexivity. Qed.

Lemma eval_expr_compositional_div :
  forall fuel visited s a b va vb,
    eval_expr fuel visited s a = EVal va ->
    eval_expr fuel visited s b = EVal vb ->
    Z.eqb vb 0%Z = false ->
    eval_expr (S fuel) visited s (EDiv a b) = EVal (Z.div va vb).
Proof.
  intros fuel visited s a b va vb Ha Hb Hnz.
  rewrite eval_div_unfold, Ha, Hb.
  cbv beta iota delta [combine_num combine_bin div_zop].
  rewrite Hnz. reflexivity.
Qed.

(* --- IFERROR semantics ------------------------------------------- *)

Lemma eval_iferror_some_eq_first :
  forall fuel visited s a fb va,
    eval_expr fuel visited s a = EVal va ->
    eval_expr (S fuel) visited s (EIfErr a fb) = EVal va.
Proof.
  intros fuel visited s a fb va Ha.
  simpl. rewrite Ha. reflexivity.
Qed.

Lemma eval_iferror_err_eq_fallback :
  forall fuel visited s a fb r,
    eval_expr fuel visited s a = EErr ->
    eval_expr fuel visited s fb = r ->
    eval_expr (S fuel) visited s (EIfErr a fb) = r.
Proof.
  intros fuel visited s a fb r Ha Hfb.
  simpl. rewrite Ha. exact Hfb.
Qed.

Lemma eval_iferror_idempotent_on_val :
  forall fuel visited s a fb va,
    eval_expr fuel visited s a = EVal va ->
    eval_expr (S (S fuel)) visited s (EIfErr (EIfErr a fb) fb)
    = EVal va.
Proof.
  intros fuel visited s a fb va Ha.
  pose proof (eval_iferror_some_eq_first fuel visited s a fb va Ha) as H1.
  apply (eval_iferror_some_eq_first (S fuel) visited s (EIfErr a fb) fb va H1).
Qed.

(* --- Float theorems ----------------------------------------------- *)

Theorem eval_float_lit : forall fuel visited s f,
  eval_expr (S fuel) visited s (EFloat f) = EFVal f.
Proof. reflexivity. Qed.

(* The float-op literal laws carry the NaN guard: a non-NaN result
   is the IEEE value, a NaN result is the explicit error. *)
Theorem eval_fadd_lit : forall fuel visited s a b,
  eval_expr (S (S fuel)) visited s (EFAdd (EFloat a) (EFloat b))
  = (if PrimFloat.is_nan (PrimFloat.add a b) then EErr
     else EFVal (PrimFloat.add a b)).
Proof. reflexivity. Qed.

Theorem eval_fsub_lit : forall fuel visited s a b,
  eval_expr (S (S fuel)) visited s (EFSub (EFloat a) (EFloat b))
  = (if PrimFloat.is_nan (PrimFloat.sub a b) then EErr
     else EFVal (PrimFloat.sub a b)).
Proof. reflexivity. Qed.

Theorem eval_fmul_lit : forall fuel visited s a b,
  eval_expr (S (S fuel)) visited s (EFMul (EFloat a) (EFloat b))
  = (if PrimFloat.is_nan (PrimFloat.mul a b) then EErr
     else EFVal (PrimFloat.mul a b)).
Proof. reflexivity. Qed.

Theorem eval_fdiv_lit : forall fuel visited s a b,
  eval_expr (S (S fuel)) visited s (EFDiv (EFloat a) (EFloat b))
  = (if PrimFloat.is_nan (PrimFloat.div a b) then EErr
     else EFVal (PrimFloat.div a b)).
Proof. reflexivity. Qed.

(* A + 0 = a, smoke at a finite literal. *)
Theorem eval_float_add_zero_smoke :
  let one_five := PrimFloat.of_uint63 3%uint63 in
  eval_expr 2 empty_visited new_sheet (EFAdd (EFloat one_five) (EFloat (PrimFloat.of_uint63 0%uint63)))
  = EFVal one_five.
Proof. vm_compute. reflexivity. Qed.

(* A * 0 = 0, smoke at a finite literal. *)
Theorem eval_float_mul_zero_smoke :
  eval_expr 2 empty_visited new_sheet
    (EFMul (EFloat (PrimFloat.of_uint63 7%uint63))
           (EFloat (PrimFloat.of_uint63 0%uint63)))
  = EFVal (PrimFloat.of_uint63 0%uint63).
Proof. vm_compute. reflexivity. Qed.

(* NaN containment: a NaN-producing float operation is an explicit
   error, not a value that silently corrupts downstream cells. *)
Theorem eval_float_nan_is_err_smoke :
  eval_expr 2 empty_visited new_sheet
    (EFAdd (EFloat PrimFloat.nan)
           (EFloat (PrimFloat.of_uint63 1%uint63))) = EErr.
Proof. vm_compute. reflexivity. Qed.

(* 0.0 / 0.0 is the canonical NaN producer. *)
Theorem eval_float_zero_div_zero_err :
  eval_expr 2 empty_visited new_sheet
    (EFDiv (EFloat (PrimFloat.of_uint63 0%uint63))
           (EFloat (PrimFloat.of_uint63 0%uint63))) = EErr.
Proof. vm_compute. reflexivity. Qed.

(* Nonzero / 0.0 saturates to infinity and stays a value. *)
Theorem eval_float_div_zero_inf :
  match eval_expr 2 empty_visited new_sheet
        (EFDiv (EFloat (PrimFloat.of_uint63 1%uint63))
               (EFloat (PrimFloat.of_uint63 0%uint63))) with
  | EFVal f => PrimFloat.is_infinity f = true
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.

(* Commutativity of float add at concrete values. *)
Theorem eval_float_add_comm_smoke :
  eval_expr 2 empty_visited new_sheet
    (EFAdd (EFloat (PrimFloat.of_uint63 3%uint63))
           (EFloat (PrimFloat.of_uint63 5%uint63)))
  = eval_expr 2 empty_visited new_sheet
    (EFAdd (EFloat (PrimFloat.of_uint63 5%uint63))
           (EFloat (PrimFloat.of_uint63 3%uint63))).
Proof. vm_compute. reflexivity. Qed.

(* Signed-zero equality: +0 and -0 compare equal under PrimFloat.eqb
   (matches IEEE 754, where -0 == +0 evaluates to true). *)
Theorem eval_float_signed_zero_eqb :
  PrimFloat.eqb (PrimFloat.of_uint63 0%uint63)
                (PrimFloat.opp (PrimFloat.of_uint63 0%uint63)) = true.
Proof. vm_compute. reflexivity. Qed.

(* --- String theorems ----------------------------------------------- *)

Theorem eval_str_lit : forall fuel visited s sv,
  eval_expr (S fuel) visited s (EStr sv) = EValS sv.
Proof. reflexivity. Qed.

Theorem eval_concat_lit : forall fuel visited s a b,
  eval_expr (S (S fuel)) visited s (EConcat (EStr a) (EStr b))
  = EValS (PrimString.cat a b).
Proof. reflexivity. Qed.

Theorem eval_len_lit : forall fuel visited s sv,
  eval_expr (S (S fuel)) visited s (ELen (EStr sv))
  = EVal (cp_length sv).
Proof. reflexivity. Qed.

(* Len (concat a b) = len a + len b, smoke. *)
Theorem eval_len_concat_smoke :
  let a := "ab"%pstring in
  let b := "cd"%pstring in
  Uint63.to_Z (PrimString.length (PrimString.cat a b))
  = (Uint63.to_Z (PrimString.length a) + Uint63.to_Z (PrimString.length b))%Z.
Proof. vm_compute. reflexivity. Qed.

(* Concat_assoc, smoke. *)
Theorem eval_concat_assoc_smoke :
  let a := "a"%pstring in
  let b := "b"%pstring in
  let c := "c"%pstring in
  PrimString.cat (PrimString.cat a b) c
  = PrimString.cat a (PrimString.cat b c).
Proof. vm_compute. reflexivity. Qed.

(* Concat_empty_l, smoke. *)
Theorem eval_concat_empty_l_smoke :
  PrimString.cat ""%pstring "x"%pstring = "x"%pstring.
Proof. vm_compute. reflexivity. Qed.

(* Concat_empty_r, smoke. *)
Theorem eval_concat_empty_r_smoke :
  PrimString.cat "x"%pstring ""%pstring = "x"%pstring.
Proof. vm_compute. reflexivity. Qed.

(* Substr_full = id, smoke. *)
Theorem eval_substr_full_smoke :
  let s := "hello"%pstring in
  PrimString.sub s 0%uint63 (PrimString.length s) = s.
Proof. vm_compute. reflexivity. Qed.

(* Len_substr_le_len, smoke. *)
Theorem eval_len_substr_le_len_smoke :
  (Uint63.to_Z (PrimString.length (PrimString.sub "hello"%pstring
                                                  1%uint63 3%uint63))
   <= Uint63.to_Z (PrimString.length "hello"%pstring))%Z.
Proof. vm_compute. easy. Qed.

(* --- Boolean theorems ---------------------------------------------- *)

Theorem eval_bool_lit : forall fuel visited s b,
  eval_expr (S fuel) visited s (EBool b) = EValB b.
Proof. reflexivity. Qed.

(* Not_not b = b *)
Theorem eval_bnot_not : forall fuel visited s b,
  eval_expr (S (S (S fuel))) visited s (EBNot (EBNot (EBool b)))
  = EValB b.
Proof. intros. simpl. rewrite Bool.negb_involutive. reflexivity. Qed.

(* And_comm *)
Theorem eval_band_comm : forall fuel visited s a b,
  eval_expr (S (S fuel)) visited s (EBAnd (EBool a) (EBool b))
  = eval_expr (S (S fuel)) visited s (EBAnd (EBool b) (EBool a)).
Proof. intros. simpl. rewrite Bool.andb_comm. reflexivity. Qed.

(* Or_comm *)
Theorem eval_bor_comm : forall fuel visited s a b,
  eval_expr (S (S fuel)) visited s (EBOr (EBool a) (EBool b))
  = eval_expr (S (S fuel)) visited s (EBOr (EBool b) (EBool a)).
Proof. intros. simpl. rewrite Bool.orb_comm. reflexivity. Qed.

(* De Morgan: NOT (a AND b) = (NOT a) OR (NOT b) *)
Theorem eval_de_morgan : forall fuel visited s a b,
  eval_expr (S (S (S fuel))) visited s (EBNot (EBAnd (EBool a) (EBool b)))
  = eval_expr (S (S (S fuel))) visited s
      (EBOr (EBNot (EBool a)) (EBNot (EBool b))).
Proof. intros. simpl. rewrite Bool.negb_andb. reflexivity. Qed.

(* One step of [eval_expr] on [EIf].  The two theorems below rewrite
   with it: proved by [reflexivity] on their own, each makes the
   kernel compare both sides unfolded into the whole match on the
   branch expression. *)
Lemma eval_if_unfold : forall fuel visited s c t e,
  eval_expr (S fuel) visited s (EIf c t e) =
  match eval_expr fuel visited s c with
  | EVal 0%Z => eval_expr fuel visited s e
  | EVal _   => eval_expr fuel visited s t
  | EFVal f  =>
    if float_nonzero f then eval_expr fuel visited s t
    else eval_expr fuel visited s e
  | EValS _  => eval_expr fuel visited s t
  | EValB true  => eval_expr fuel visited s t
  | EValB false => eval_expr fuel visited s e
  | EErr     => EErr
  | EFuel    => EFuel
  end.
Proof. reflexivity. Qed.

(* If_true_then *)
Theorem eval_if_true_then : forall fuel visited s t e,
  eval_expr (S (S fuel)) visited s (EIf (EBool true) t e)
  = eval_expr (S fuel) visited s t.
Proof. intros. rewrite eval_if_unfold. reflexivity. Qed.

(* If_false_else *)
Theorem eval_if_false_else : forall fuel visited s t e,
  eval_expr (S (S fuel)) visited s (EIf (EBool false) t e)
  = eval_expr (S fuel) visited s e.
Proof. intros. rewrite eval_if_unfold. reflexivity. Qed.

(* --- MIN / MAX theorems -------------------------------------------- *)

(* Min_in_range, smoke: min of a 1x4 row of 5/3/9/2 = 2. *)
Theorem eval_min_in_range_smoke :
  let s0 := new_sheet in
  let s1 := set_cell s0 (mkRef 0 0) (CLit 5%Z) in
  let s2 := set_cell s1 (mkRef 1 0) (CLit 3%Z) in
  let s3 := set_cell s2 (mkRef 2 0) (CLit 9%Z) in
  let s4 := set_cell s3 (mkRef 3 0) (CLit 2%Z) in
  let r := mkRef 4 0 in
  let s := set_cell s4 r (CForm (EMin (mkRef 0 0) (mkRef 3 0))) in
  eval_cell DEFAULT_FUEL s r = EVal 2%Z.
Proof. vm_compute. reflexivity. Qed.

(* Max_ge_min, smoke: max >= min over the same 4 cells. *)
Theorem eval_max_ge_min_smoke :
  let s0 := new_sheet in
  let s1 := set_cell s0 (mkRef 0 0) (CLit 5%Z) in
  let s2 := set_cell s1 (mkRef 1 0) (CLit 3%Z) in
  let s3 := set_cell s2 (mkRef 2 0) (CLit 9%Z) in
  let s4 := set_cell s3 (mkRef 3 0) (CLit 2%Z) in
  let r1 := mkRef 4 0 in
  let r2 := mkRef 5 0 in
  let s5 := set_cell s4 r1 (CForm (EMin (mkRef 0 0) (mkRef 3 0))) in
  let s6 := set_cell s5 r2 (CForm (EMax (mkRef 0 0) (mkRef 3 0))) in
  match eval_cell DEFAULT_FUEL s6 r1, eval_cell DEFAULT_FUEL s6 r2 with
  | EVal mn, EVal mx => (mn <= mx)%Z
  | _, _ => False
  end.
Proof. vm_compute. easy. Qed.

(* Approximate VLOOKUP: keys 10/20/30 down column A, payload in
   column B; key 25 selects the row of 20 (largest key <= 25). *)
Theorem eval_vlookup_approx_smoke :
  let s0 := new_sheet in
  let s1 := set_cell s0 (mkRef 0 0) (CLit 10%Z) in
  let s2 := set_cell s1 (mkRef 0 1) (CLit 20%Z) in
  let s3 := set_cell s2 (mkRef 0 2) (CLit 30%Z) in
  let s4 := set_cell s3 (mkRef 1 1) (CLit 222%Z) in
  let r := mkRef 5 5 in
  let s5 := set_cell s4 r
              (CForm (EVLookupA (EInt 25%Z) (mkRef 0 0) (mkRef 1 2)
                                (EInt 2%Z))) in
  eval_cell DEFAULT_FUEL s5 r = EVal 222%Z.
Proof. vm_compute. reflexivity. Qed.

(* Approximate MATCH: same keys, position of the best match is
   1-based. *)
Theorem eval_match_approx_smoke :
  let s0 := new_sheet in
  let s1 := set_cell s0 (mkRef 0 0) (CLit 10%Z) in
  let s2 := set_cell s1 (mkRef 0 1) (CLit 20%Z) in
  let s3 := set_cell s2 (mkRef 0 2) (CLit 30%Z) in
  let r := mkRef 5 5 in
  let s4 := set_cell s3 r
              (CForm (EMatchA (EInt 25%Z) (mkRef 0 0) (mkRef 0 2))) in
  eval_cell DEFAULT_FUEL s4 r = EVal 2%Z.
Proof. vm_compute. reflexivity. Qed.

(* Approximate lookup misses when every key exceeds x. *)
Theorem eval_vlookup_approx_all_above :
  let s0 := new_sheet in
  let s1 := set_cell s0 (mkRef 0 0) (CLit 10%Z) in
  let s2 := set_cell s1 (mkRef 0 1) (CLit 20%Z) in
  let r := mkRef 5 5 in
  let s3 := set_cell s2 r
              (CForm (EVLookupA (EInt 5%Z) (mkRef 0 0) (mkRef 1 1)
                                (EInt 1%Z))) in
  eval_cell DEFAULT_FUEL s3 r = EErr.
Proof. vm_compute. reflexivity. Qed.

(* An exact key still hits exactly in approximate mode. *)
Theorem eval_vlookup_approx_exact_key :
  let s0 := new_sheet in
  let s1 := set_cell s0 (mkRef 0 0) (CLit 10%Z) in
  let s2 := set_cell s1 (mkRef 0 1) (CLit 20%Z) in
  let s3 := set_cell s2 (mkRef 0 2) (CLit 30%Z) in
  let r := mkRef 5 5 in
  let s4 := set_cell s3 r
              (CForm (EVLookupA (EInt 20%Z) (mkRef 0 0) (mkRef 1 2)
                                (EInt 1%Z))) in
  eval_cell DEFAULT_FUEL s4 r = EVal 20%Z.
Proof. vm_compute. reflexivity. Qed.

(* DATEDIF through the evaluator, composed with DATE construction:
   whole years between 2000-06-04 and 2026-06-04. *)
Theorem eval_datedif_smoke :
  let r := mkRef 0 0 in
  let s := set_cell new_sheet r
             (CForm (EDatedif
                       (EDate3 (EInt 2000%Z) (EInt 6%Z) (EInt 4%Z))
                       (EDate3 (EInt 2026%Z) (EInt 6%Z) (EInt 4%Z))
                       (EInt 2%Z))) in
  eval_cell DEFAULT_FUEL s r = EVal 26%Z.
Proof. vm_compute. reflexivity. Qed.

(* DATEDIF rejects a reversed interval. *)
Theorem eval_datedif_reversed_err :
  let r := mkRef 0 0 in
  let s := set_cell new_sheet r
             (CForm (EDatedif (EInt 100%Z) (EInt 0%Z) (EInt 0%Z))) in
  eval_cell DEFAULT_FUEL s r = EErr.
Proof. vm_compute. reflexivity. Qed.

(* Coercions through the evaluator. *)
Theorem eval_to_int_of_string :
  eval_expr 2 empty_visited new_sheet (EToInt (EStr "42"%pstring))
  = EVal 42%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem eval_to_int_of_bool :
  eval_expr 2 empty_visited new_sheet (EToInt (EBool true)) = EVal 1%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem eval_to_int_bad_string_err :
  eval_expr 2 empty_visited new_sheet (EToInt (EStr "4x"%pstring)) = EErr.
Proof. vm_compute. reflexivity. Qed.

Theorem eval_to_str_of_int :
  eval_expr 2 empty_visited new_sheet (EToStr (EInt (-7)%Z))
  = EValS "-7"%pstring.
Proof. vm_compute. reflexivity. Qed.

Theorem eval_to_str_of_bool :
  eval_expr 2 empty_visited new_sheet (EToStr (EBool false))
  = EValS "FALSE"%pstring.
Proof. vm_compute. reflexivity. Qed.

Theorem eval_to_bool_of_int :
  eval_expr 2 empty_visited new_sheet (EToBool (EInt 5%Z)) = EValB true.
Proof. vm_compute. reflexivity. Qed.

Theorem eval_to_bool_of_string_ci :
  eval_expr 2 empty_visited new_sheet (EToBool (EStr "true"%pstring))
  = EValB true.
Proof. vm_compute. reflexivity. Qed.

Theorem eval_to_bool_bad_string_err :
  eval_expr 2 empty_visited new_sheet (EToBool (EStr "maybe"%pstring))
  = EErr.
Proof. vm_compute. reflexivity. Qed.

Theorem eval_to_date_of_string :
  eval_expr 2 empty_visited new_sheet
    (EToDate (EStr "2026-06-04"%pstring)) = EVal 20608%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem eval_to_date_bad_string_err :
  eval_expr 2 empty_visited new_sheet
    (EToDate (EStr "soon"%pstring)) = EErr.
Proof. vm_compute. reflexivity. Qed.

(* TO_FLOAT of an integer is the exact IEEE conversion. *)
Theorem eval_to_float_of_int :
  eval_expr 2 empty_visited new_sheet (EToFloat (EInt 9%Z))
  = EFVal (PrimFloat.of_uint63 9%uint63).
Proof. vm_compute. reflexivity. Qed.

(* --- Mixed integer / float arithmetic ------------------------------ *)

Definition fl (n : int) : PrimFloat.float := PrimFloat.of_uint63 n.

(* 1.5 + 2 = 3.5: an integer operand meeting a float promotes. *)
Theorem eval_add_promotes_float :
  eval_expr 2 empty_visited new_sheet
    (EAdd (EFloat (PrimFloat.div (fl 3) (fl 2))) (EInt 2%Z))
  = EFVal (PrimFloat.div (fl 7) (fl 2)).
Proof. vm_compute. reflexivity. Qed.

(* 5 / 2.0 = 2.5, while 5 / 2 stays integer division. *)
Theorem eval_div_mixed_is_float :
  eval_expr 2 empty_visited new_sheet (EDiv (EInt 5%Z) (EFloat (fl 2)))
  = EFVal (PrimFloat.div (fl 5) (fl 2)).
Proof. vm_compute. reflexivity. Qed.

Theorem eval_div_int_stays_int :
  eval_expr 2 empty_visited new_sheet (EDiv (EInt 5%Z) (EInt 2%Z))
  = EVal 2%Z.
Proof. vm_compute. reflexivity. Qed.

(* Division by a float zero is an error, as it is for integers. *)
Theorem eval_div_by_float_zero_err :
  eval_expr 2 empty_visited new_sheet (EDiv (EFloat (fl 1)) (EFloat zero_float))
  = EErr.
Proof. vm_compute. reflexivity. Qed.

Theorem eval_lt_mixed :
  eval_expr 2 empty_visited new_sheet
    (ELt (EInt 1%Z) (EFloat (PrimFloat.div (fl 3) (fl 2))))
  = EVal 1%Z.
Proof. vm_compute. reflexivity. Qed.

(* A float condition is false exactly at zero. *)
Theorem eval_if_float_zero_takes_else :
  eval_expr 2 empty_visited new_sheet
    (EIf (EFloat zero_float) (EInt 1%Z) (EInt 2%Z))
  = EVal 2%Z.
Proof. vm_compute. reflexivity. Qed.

(* --- NOT / AND / OR over truth values ------------------------------ *)

Theorem eval_not_true :
  eval_expr 2 empty_visited new_sheet (ENot (EBool true)) = EVal 0%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem eval_and_bools :
  eval_expr 2 empty_visited new_sheet (EAnd (EBool true) (EBool false))
  = EVal 0%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem eval_or_bool_int :
  eval_expr 2 empty_visited new_sheet (EOr (EBool false) (EInt 3%Z))
  = EVal 1%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem eval_not_text_err :
  eval_expr 2 empty_visited new_sheet (ENot (EStr "x"%pstring)) = EErr.
Proof. vm_compute. reflexivity. Qed.

(* --- Negative powers ------------------------------------------------ *)

(* 2^-100000 underflows to +0 through the capped exponent. *)
Theorem eval_pow_large_negative_exponent :
  eval_expr 2 empty_visited new_sheet
    (EPow (EInt 2%Z) (EInt (-100000)%Z))
  = EFVal zero_float.
Proof. vm_compute. reflexivity. Qed.

(* The cap keeps the exponent's parity: (-1)^-100001 = -1. *)
Theorem eval_pow_negative_parity :
  eval_expr 2 empty_visited new_sheet
    (EPow (EInt (-1)%Z) (EInt (-100001)%Z))
  = EFVal (PrimFloat.opp (fl 1)).
Proof. vm_compute. reflexivity. Qed.

(* --- #REF! ---------------------------------------------------------- *)

Theorem eval_ref_invalid_is_err :
  eval_expr 2 empty_visited new_sheet (ERef ref_invalid) = EErr.
Proof. vm_compute. reflexivity. Qed.

End Rocqsheet.

(* Extraction is driven from theories/RocqsheetMain.v. *)
