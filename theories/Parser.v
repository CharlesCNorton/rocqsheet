(* Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License. *)
(* Recursive-descent parser for cell formulas.  Operates on
   PrimString.string in pure Rocq, with char predicates lifted
   to PrimInt63 comparisons. *)

From Corelib Require Import PrimString PrimInt63 Uint63Axioms.
From Corelib Require PrimFloat.
From Stdlib Require Import List Bool BinInt ZArith.
From Stdlib.Numbers.Cyclic.Int63 Require Import Uint63 Sint63.
From Crane Require Extraction.
From Crane Require Import Mapping.NatIntStd Mapping.ZInt.
From Rocqsheet Require Import Rocqsheet.
Import ListNotations.
Import Rocqsheet.

(* Int63 and Z both extract to int64_t under our mapping, so the
   axiomatic conversions are identity casts. *)
Crane Extract Inlined Constant Uint63Axioms.to_Z => "%a0".
Crane Extract Inlined Constant Uint63Axioms.of_Z => "%a0".

Open Scope int63_scope.
Local Open Scope pstring_scope.

(* PrimString.char63 is definitionally int63, so the conversion is
   the identity in Coq — keeping scanner terms computable by
   vm_compute — while the extraction override keeps the explicit
   C++ char -> int64 cast. *)
Definition char_to_int (c : PrimString.char63) : int := c.
Crane Extract Inlined Constant char_to_int =>
  "static_cast<int64_t>(static_cast<unsigned char>(%a0))".

Definition is_digit (c : PrimString.char63) : bool :=
  let n := char_to_int c in
  PrimInt63.leb 48 n && PrimInt63.leb n 57.

Definition is_upper (c : PrimString.char63) : bool :=
  let n := char_to_int c in
  PrimInt63.leb 65 n && PrimInt63.leb n 90.

Definition is_lower (c : PrimString.char63) : bool :=
  let n := char_to_int c in
  PrimInt63.leb 97 n && PrimInt63.leb n 122.

Definition is_alpha (c : PrimString.char63) : bool :=
  is_upper c || is_lower c.

Definition is_space (c : PrimString.char63) : bool :=
  let n := char_to_int c in
  orb (orb (PrimInt63.eqb n 32) (PrimInt63.eqb n 9))
      (orb (PrimInt63.eqb n 10) (PrimInt63.eqb n 13)).

Definition to_upper_int (n : int) : int :=
  if PrimInt63.leb 97 n && PrimInt63.leb n 122
  then PrimInt63.sub n 32 else n.

Definition digit_value (c : PrimString.char63) : Z :=
  let n := char_to_int c in
  Uint63.to_Z (PrimInt63.sub n 48).

Definition letter_index (c : PrimString.char63) : int :=
  PrimInt63.sub (to_upper_int (char_to_int c)) 65.

(* ----- Tokenization ----- *)

Inductive token : Type :=
  | TInt : Z -> token
  | TRef : CellRef -> token
  | TPlus
  | TMinus
  | TMul
  | TDiv
  | TEq
  | TLt
  | TGt
  | TLParen
  | TRParen
  | TComma
  | TIf
  | TMod
  | TPow
  | TNot
  | TAnd
  | TOr
  | TIfErr
  | TAvg
  | TCount
  | TSum
  | TMin
  | TMax
  | TColon
  | TNeq
  | TIfs
  | TSwitch
  | TCounta
  | TRangeSize
  (* Literal tokens for the three non-integer Cell types. *)
  | TFloat : PrimFloat.float -> token
  | TStr : PrimString.string -> token
  | TTrue
  | TFalse
  (* IF-aggregates. *)
  | TSumIf
  | TCountIf
  | TAvgIf
  (* Variance / standard deviation. *)
  | TVar
  | TVarP
  | TStdev
  | TStdevP
  (* String operators. *)
  | TUpper
  | TLower
  | TTrim
  | TFind
  | TReplaceS
  (* Order statistics and NPV. *)
  | TMedian
  | TModeV
  | TRank
  | TPercentile
  | TNpv
  (* Exact-match lookups. *)
  | TVLookup
  | THLookup
  | TMatchV
  | TIndex
  (* Date functions. *)
  | TDate3
  | TWeekday
  | TEdate
  | TEomonth
  | TDatedif
  (* Wall clock and randomness. *)
  | TToday
  | TNow
  | TRand
  | TRandB
  (* Explicit type coercions. *)
  | TToInt
  | TToFloat
  | TToStr
  | TToBool
  | TToDate
  (* Financial functions. *)
  | TPv
  | TFv
  | TPmt
  | TIrr
  (* #REF!, a reference that a row or column deletion removed. *)
  | TRefErr
  (* String, boolean and float operators with function syntax. *)
  | TConcat
  | TLen
  | TSubstr
  | TBAnd
  | TBOr
  | TBNot
  | TFAdd
  | TFSub
  | TFMul
  | TFDiv.

(* INT64_MAX / 10 = 922337203685477580; one extra digit must not
   exceed (INT64_MAX mod 10) = 7.  The negated form accepts one extra
   ones-digit because |INT64_MIN| = INT64_MAX + 1 (last digit `8`). *)
Definition Z_int_max_div10 : Z := 922337203685477580%Z.
Definition Z_int_max_lastd : Z := 7%Z.
Definition Z_int_neg_lastd : Z := 8%Z.

Definition acc_digit (acc : Z) (d : Z) : option Z :=
  if Z.ltb acc Z_int_max_div10 then Some (Z.add (Z.mul acc 10) d)
  else if Z.gtb acc Z_int_max_div10 then None
  else if Z.leb d Z_int_max_lastd then Some (Z.add (Z.mul acc 10) d)
  else None.

(* Variant of [acc_digit] used when a leading minus sign has already
   been consumed.  Accumulates negative values directly: acc starts at
   0 and steps to [acc*10 - d].  Necessary because the extracted Z
   arithmetic saturates, so the positive-then-negate path stops one
   short of INT64_MIN (INT64_MAX+1 saturates back to INT64_MAX). *)
Definition acc_digit_neg (acc : Z) (d : Z) : option Z :=
  if Z.ltb acc (Z.opp Z_int_max_div10) then None
  else if Z.eqb acc (Z.opp Z_int_max_div10) then
    if Z.leb d Z_int_neg_lastd then Some (Z.sub (Z.mul acc 10) d)
    else None
  else Some (Z.sub (Z.mul acc 10) d).

(* Read a run of digits starting at position [i] of [s].  Returns
   the accumulated value and the next position, or None on
   overflow.  Fuel is a hard bound on the number of digits read. *)
Fixpoint read_digits
    (fuel : nat) (s : PrimString.string) (len i : int) (acc : Z)
    (any : bool)
    : option (Z * int * bool) :=
  match fuel with
  | O => Some (acc, i, any)
  | S fuel' =>
    if PrimInt63.ltb i len then
      let c := PrimString.get s i in
      if is_digit c then
        match acc_digit acc (digit_value c) with
        | None => None
        | Some acc' =>
            read_digits fuel' s len (PrimInt63.add i 1) acc' true
        end
      else Some (acc, i, any)
    else Some (acc, i, any)
  end.

(* Variant of [read_digits] used when a leading minus is in effect.
   Uses [acc_digit_neg] so [9223372036854775808] (the digits of
   |INT64_MIN|) accumulates without overflow. *)
Fixpoint read_digits_neg
    (fuel : nat) (s : PrimString.string) (len i : int) (acc : Z)
    (any : bool)
    : option (Z * int * bool) :=
  match fuel with
  | O => Some (acc, i, any)
  | S fuel' =>
    if PrimInt63.ltb i len then
      let c := PrimString.get s i in
      if is_digit c then
        match acc_digit_neg acc (digit_value c) with
        | None => None
        | Some acc' =>
            read_digits_neg fuel' s len (PrimInt63.add i 1) acc' true
        end
      else Some (acc, i, any)
    else Some (acc, i, any)
  end.

(* Skip whitespace.  Bounded by fuel; the live caller supplies
   [length s] which exceeds the worst-case run of spaces. *)
Fixpoint skip_ws (fuel : nat) (s : PrimString.string) (len i : int) : int :=
  match fuel with
  | O => i
  | S fuel' =>
    if PrimInt63.ltb i len then
      if is_space (PrimString.get s i)
      then skip_ws fuel' s len (PrimInt63.add i 1)
      else i
    else i
  end.

(* Try to read an integer literal starting at [i].  Returns the
   token plus the position past the last digit, or None if [i]
   does not point at a digit. *)
Definition read_int (fuel : nat) (s : PrimString.string) (len i : int)
    : option (Z * int) :=
  match read_digits fuel s len i 0%Z false with
  | Some (v, i', true) => Some (v, i')
  | _ => None
  end.

(* Try to read a cell reference: one or two letters (case-insensitive)
   followed by one or more digits.  Returns None if either piece is
   missing or out of range. *)
Definition read_ref (fuel : nat) (s : PrimString.string) (len i : int)
    : option (CellRef * int) :=
  if PrimInt63.ltb i len then
    let c1 := PrimString.get s i in
    if is_alpha c1 then
      let i1 := PrimInt63.add i 1 in
      let '(col, i2) :=
        if PrimInt63.ltb i1 len then
          let c2 := PrimString.get s i1 in
          if is_alpha c2 then
            (PrimInt63.add (PrimInt63.add 26 (PrimInt63.mul (letter_index c1) 26))
                           (letter_index c2),
             PrimInt63.add i1 1)
          else (letter_index c1, i1)
        else (letter_index c1, i1) in
      match read_int fuel s len i2 with
      | None => None
      | Some (row1, i3) =>
        if Z.leb row1 0 then None
        else
          let row := Z.sub row1 1 in
          if Z.geb row (Uint63.to_Z NUM_ROWS) then None
          else if PrimInt63.leb NUM_COLS col then None
          else
            let r := mkRef col (Uint63.of_Z row) in
            Some (r, i3)
      end
    else None
  else None.

(* Scan forward for the next double-quote character.  Returns its
   index, or None when there is none before [len]. *)
Fixpoint find_quote (fuel : nat) (s : PrimString.string) (len i : int)
    : option int :=
  match fuel with
  | O => None
  | S fuel' =>
    if PrimInt63.ltb i len then
      if PrimInt63.eqb (char_to_int (PrimString.get s i)) 34
      then Some i
      else find_quote fuel' s len (PrimInt63.add i 1)
    else None
  end.

(* The body of a double-quoted string literal starting at [i] (just
   past the opening quote).  A doubled quote inside the literal stands
   for one quote character.  Returns the payload and the index past
   the closing quote, or None when the literal is unterminated.  The
   quote character appended for a doubled quote is taken from the
   input itself. *)
Fixpoint scan_string_lit (fuel : nat) (s : PrimString.string) (len i : int)
    (acc : PrimString.string) : option (PrimString.string * int) :=
  match fuel with
  | O => None
  | S fuel' =>
    match find_quote fuel s len i with
    | None => None
    | Some j =>
      let acc' := PrimString.cat acc (PrimString.sub s i (PrimInt63.sub j i)) in
      let j1 := PrimInt63.add j 1 in
      if andb (PrimInt63.ltb j1 len)
              (PrimInt63.eqb (char_to_int (PrimString.get s j1)) 34)
      then scan_string_lit fuel' s len (PrimInt63.add j1 1)
             (PrimString.cat acc' (PrimString.sub s j 1))
      else Some (acc', j1)
    end
  end.

(* Index past a run of decimal digits starting at [i]. *)
Fixpoint scan_digits (fuel : nat) (s : PrimString.string) (len i : int)
    : int :=
  match fuel with
  | O => i
  | S fuel' =>
    if PrimInt63.ltb i len then
      if is_digit (PrimString.get s i)
      then scan_digits fuel' s len (PrimInt63.add i 1)
      else i
    else i
  end.

(* An exponent at [i]: e or E, an optional sign, and one or more
   digits.  Returns the index past it, or [i] when there is none. *)
Definition scan_exponent (fuel : nat) (s : PrimString.string) (len i : int)
    : int :=
  if PrimInt63.ltb i len then
    if PrimInt63.eqb (to_upper_int (char_to_int (PrimString.get s i))) 69
    then
      let j := PrimInt63.add i 1 in
      let j' :=
        if PrimInt63.ltb j len then
          let d := char_to_int (PrimString.get s j) in
          if orb (PrimInt63.eqb d 43) (PrimInt63.eqb d 45)
          then PrimInt63.add j 1 else j
        else j in
      let k := scan_digits fuel s len j' in
      if PrimInt63.ltb j' k then k else i
    else i
  else i.

(* The shape of a number starting with a digit at [i]: an integer, a
   float literal ending at the given index (a fraction, an exponent or
   both), or malformed (a point with no digit after it). *)
Inductive num_class : Type :=
  | NumInt : num_class
  | NumFloat : int -> num_class
  | NumBad : num_class.

Definition classify_number (fuel : nat) (s : PrimString.string) (len i : int)
    : num_class :=
  let j := scan_digits fuel s len i in
  if andb (PrimInt63.ltb j len)
          (PrimInt63.eqb (char_to_int (PrimString.get s j)) 46)
  then
    let f := PrimInt63.add j 1 in
    let k := scan_digits fuel s len f in
    if PrimInt63.eqb k f then NumBad
    else NumFloat (scan_exponent fuel s len k)
  else
    let k := scan_exponent fuel s len j in
    if PrimInt63.eqb k j then NumInt else NumFloat k.

(* Walk through the string emitting tokens.  Fuel is the number of
   characters; reaching it without consuming the whole string is a
   tokenizer bug. *)
Fixpoint tokenize_aux
    (fuel : nat) (s : PrimString.string) (len i : int)
    (acc : list token)
    : option (list token) :=
  match fuel with
  | O => None
  | S fuel' =>
    let i := skip_ws fuel s len i in
    if PrimInt63.leb len i then Some (rev acc)
    else
      let c := PrimString.get s i in
      let n := char_to_int c in
      if PrimInt63.eqb n 43 then
        tokenize_aux fuel' s len (PrimInt63.add i 1) (TPlus :: acc)
      else if PrimInt63.eqb n 45 then
        tokenize_aux fuel' s len (PrimInt63.add i 1) (TMinus :: acc)
      else if PrimInt63.eqb n 42 then
        tokenize_aux fuel' s len (PrimInt63.add i 1) (TMul :: acc)
      else if PrimInt63.eqb n 47 then
        tokenize_aux fuel' s len (PrimInt63.add i 1) (TDiv :: acc)
      else if PrimInt63.eqb n 61 then
        tokenize_aux fuel' s len (PrimInt63.add i 1) (TEq :: acc)
      else if PrimInt63.eqb n 60 then
        (* `<` followed by `>` is the not-equal operator. *)
        let i1 := PrimInt63.add i 1 in
        if andb (PrimInt63.ltb i1 len)
                (PrimInt63.eqb (char_to_int (PrimString.get s i1)) 62)
        then tokenize_aux fuel' s len (PrimInt63.add i1 1) (TNeq :: acc)
        else tokenize_aux fuel' s len i1 (TLt :: acc)
      else if PrimInt63.eqb n 62 then
        tokenize_aux fuel' s len (PrimInt63.add i 1) (TGt :: acc)
      else if PrimInt63.eqb n 40 then
        tokenize_aux fuel' s len (PrimInt63.add i 1) (TLParen :: acc)
      else if PrimInt63.eqb n 41 then
        tokenize_aux fuel' s len (PrimInt63.add i 1) (TRParen :: acc)
      else if PrimInt63.eqb n 44 then
        tokenize_aux fuel' s len (PrimInt63.add i 1) (TComma :: acc)
      else if PrimInt63.eqb n 37 then
        tokenize_aux fuel' s len (PrimInt63.add i 1) (TMod :: acc)
      else if PrimInt63.eqb n 94 then
        tokenize_aux fuel' s len (PrimInt63.add i 1) (TPow :: acc)
      else if PrimInt63.eqb n 58 then
        tokenize_aux fuel' s len (PrimInt63.add i 1) (TColon :: acc)
      else if PrimInt63.eqb n 34 then
        (* Double-quoted string literal; a doubled quote inside it
           stands for one quote character. *)
        match scan_string_lit fuel s len (PrimInt63.add i 1) ""%pstring with
        | None => None
        | Some (payload, j) =>
          tokenize_aux fuel' s len j (TStr payload :: acc)
        end
      else if PrimInt63.eqb n 35 then
        (* "#REF!" *)
        let chr j :=
          if PrimInt63.ltb j len
          then to_upper_int (char_to_int (PrimString.get s j)) else 0 in
        if andb (andb (PrimInt63.eqb (chr (PrimInt63.add i 1)) 82)
                      (PrimInt63.eqb (chr (PrimInt63.add i 2)) 69))
                (andb (PrimInt63.eqb (chr (PrimInt63.add i 3)) 70)
                      (PrimInt63.eqb (chr (PrimInt63.add i 4)) 33))
        then tokenize_aux fuel' s len (PrimInt63.add i 5) (TRefErr :: acc)
        else None
      else if is_digit c then
        (* An integer, or a float literal: digits with a fraction
           ("1.5"), an exponent ("1e5"), or both.  "1." is malformed.
           A float's value is the nearest double to its decimal text. *)
        match classify_number fuel s len i with
        | NumBad => None
        | NumInt =>
          match read_int fuel s len i with
          | None => None
          | Some (v, i') => tokenize_aux fuel' s len i' (TInt v :: acc)
          end
        | NumFloat e =>
          let f := float_of_literal (PrimString.sub s i (PrimInt63.sub e i)) in
          tokenize_aux fuel' s len e (TFloat f :: acc)
        end
      else if is_alpha c then
        let c0 := to_upper_int (char_to_int c) in
        let i1 := PrimInt63.add i 1 in
        let i2 := PrimInt63.add i 2 in
        let i3 := PrimInt63.add i 3 in
        let i4 := PrimInt63.add i 4 in
        let i5 := PrimInt63.add i 5 in
        let i6 := PrimInt63.add i 6 in
        let i7 := PrimInt63.add i 7 in
        let i8 := PrimInt63.add i 8 in
        let chr j :=
          if PrimInt63.ltb j len then to_upper_int (char_to_int (PrimString.get s j))
          else 0 in
        let lparen j :=
          PrimInt63.ltb j len &&
          PrimInt63.eqb (char_to_int (PrimString.get s j)) 40 in
        let c1u := chr i1 in
        let c2u := chr i2 in
        let c3u := chr i3 in
        let c4u := chr i4 in
        let c5u := chr i5 in
        let c6u := chr i6 in
        let seven_letter_kw_lp := lparen i7 in
        let six_letter_kw_lp := lparen i6 in
        let five_letter_kw_lp := lparen i5 in
        let four_letter_kw_lp := lparen i4 in
        let three_letter_kw_lp := lparen i3 in
        let i9  := PrimInt63.add i 9 in
        let i10 := PrimInt63.add i 10 in
        let i11 := PrimInt63.add i 11 in
        let c7u := chr i7 in
        let c8u := chr i8 in
        let c9u := chr i9 in
        let c10u := chr i10 in
        if PrimInt63.eqb c0 73 && PrimInt63.eqb c1u 70 &&
           PrimInt63.eqb c2u 69 && PrimInt63.eqb c3u 82 &&
           PrimInt63.eqb c4u 82 && PrimInt63.eqb c5u 79 &&
           PrimInt63.eqb c6u 82 && seven_letter_kw_lp
        then
          (* "IFERROR(" *)
          tokenize_aux fuel' s len i8 (TIfErr :: acc)
        else if PrimInt63.eqb c0 82 && PrimInt63.eqb c1u 65 &&
                PrimInt63.eqb c2u 78 && PrimInt63.eqb c3u 71 &&
                PrimInt63.eqb c4u 69 && PrimInt63.eqb c5u 95 &&
                PrimInt63.eqb c6u 83 && PrimInt63.eqb c7u 73 &&
                PrimInt63.eqb c8u 90 && PrimInt63.eqb c9u 69 &&
                lparen i10
        then
          (* "RANGE_SIZE(" — alias for the existing ECount semantics. *)
          tokenize_aux fuel' s len (PrimInt63.add i10 1) (TRangeSize :: acc)
        else if PrimInt63.eqb c0 83 && PrimInt63.eqb c1u 87 &&
                PrimInt63.eqb c2u 73 && PrimInt63.eqb c3u 84 &&
                PrimInt63.eqb c4u 67 && PrimInt63.eqb c5u 72 &&
                six_letter_kw_lp
        then
          (* "SWITCH(" *)
          tokenize_aux fuel' s len i7 (TSwitch :: acc)
        else if PrimInt63.eqb c0 65 && PrimInt63.eqb c1u 86 &&
                PrimInt63.eqb c2u 69 && PrimInt63.eqb c3u 82 &&
                PrimInt63.eqb c4u 65 && PrimInt63.eqb c5u 71 &&
                PrimInt63.eqb c6u 69 && PrimInt63.eqb c7u 73 &&
                PrimInt63.eqb c8u 70 && lparen i9
        then
          (* "AVERAGEIF(" *)
          tokenize_aux fuel' s len (PrimInt63.add i9 1) (TAvgIf :: acc)
        else if PrimInt63.eqb c0 67 && PrimInt63.eqb c1u 79 &&
                PrimInt63.eqb c2u 85 && PrimInt63.eqb c3u 78 &&
                PrimInt63.eqb c4u 84 && PrimInt63.eqb c5u 73 &&
                PrimInt63.eqb c6u 70 && lparen i7
        then
          (* "COUNTIF(" *)
          tokenize_aux fuel' s len i8 (TCountIf :: acc)
        else if PrimInt63.eqb c0 83 && PrimInt63.eqb c1u 85 &&
                PrimInt63.eqb c2u 77 && PrimInt63.eqb c3u 73 &&
                PrimInt63.eqb c4u 70 && five_letter_kw_lp
        then
          (* "SUMIF(" *)
          tokenize_aux fuel' s len i6 (TSumIf :: acc)
        else if PrimInt63.eqb c0 83 && PrimInt63.eqb c1u 84 &&
                PrimInt63.eqb c2u 68 && PrimInt63.eqb c3u 69 &&
                PrimInt63.eqb c4u 86 && PrimInt63.eqb c5u 80 &&
                six_letter_kw_lp
        then
          (* "STDEVP(" *)
          tokenize_aux fuel' s len i7 (TStdevP :: acc)
        else if PrimInt63.eqb c0 83 && PrimInt63.eqb c1u 84 &&
                PrimInt63.eqb c2u 68 && PrimInt63.eqb c3u 69 &&
                PrimInt63.eqb c4u 86 && five_letter_kw_lp
        then
          (* "STDEV(" *)
          tokenize_aux fuel' s len i6 (TStdev :: acc)
        else if PrimInt63.eqb c0 86 && PrimInt63.eqb c1u 65 &&
                PrimInt63.eqb c2u 82 && PrimInt63.eqb c3u 80 &&
                four_letter_kw_lp
        then
          (* "VARP(" *)
          tokenize_aux fuel' s len i5 (TVarP :: acc)
        else if PrimInt63.eqb c0 82 && PrimInt63.eqb c1u 69 &&
                PrimInt63.eqb c2u 80 && PrimInt63.eqb c3u 76 &&
                PrimInt63.eqb c4u 65 && PrimInt63.eqb c5u 67 &&
                PrimInt63.eqb c6u 69 && seven_letter_kw_lp
        then
          (* "REPLACE(" *)
          tokenize_aux fuel' s len i8 (TReplaceS :: acc)
        else if PrimInt63.eqb c0 85 && PrimInt63.eqb c1u 80 &&
                PrimInt63.eqb c2u 80 && PrimInt63.eqb c3u 69 &&
                PrimInt63.eqb c4u 82 && five_letter_kw_lp
        then
          (* "UPPER(" *)
          tokenize_aux fuel' s len i6 (TUpper :: acc)
        else if PrimInt63.eqb c0 76 && PrimInt63.eqb c1u 79 &&
                PrimInt63.eqb c2u 87 && PrimInt63.eqb c3u 69 &&
                PrimInt63.eqb c4u 82 && five_letter_kw_lp
        then
          (* "LOWER(" *)
          tokenize_aux fuel' s len i6 (TLower :: acc)
        else if PrimInt63.eqb c0 84 && PrimInt63.eqb c1u 82 &&
                PrimInt63.eqb c2u 73 && PrimInt63.eqb c3u 77 &&
                four_letter_kw_lp
        then
          (* "TRIM(" *)
          tokenize_aux fuel' s len i5 (TTrim :: acc)
        else if PrimInt63.eqb c0 70 && PrimInt63.eqb c1u 73 &&
                PrimInt63.eqb c2u 78 && PrimInt63.eqb c3u 68 &&
                four_letter_kw_lp
        then
          (* "FIND(" *)
          tokenize_aux fuel' s len i5 (TFind :: acc)
        else if PrimInt63.eqb c0 80 && PrimInt63.eqb c1u 69 &&
                PrimInt63.eqb c2u 82 && PrimInt63.eqb c3u 67 &&
                PrimInt63.eqb c4u 69 && PrimInt63.eqb c5u 78 &&
                PrimInt63.eqb c6u 84 && PrimInt63.eqb c7u 73 &&
                PrimInt63.eqb c8u 76 && PrimInt63.eqb c9u 69 &&
                lparen i10
        then
          (* "PERCENTILE(" *)
          tokenize_aux fuel' s len (PrimInt63.add i10 1)
            (TPercentile :: acc)
        else if PrimInt63.eqb c0 77 && PrimInt63.eqb c1u 69 &&
                PrimInt63.eqb c2u 68 && PrimInt63.eqb c3u 73 &&
                PrimInt63.eqb c4u 65 && PrimInt63.eqb c5u 78 &&
                six_letter_kw_lp
        then
          (* "MEDIAN(" *)
          tokenize_aux fuel' s len i7 (TMedian :: acc)
        else if PrimInt63.eqb c0 77 && PrimInt63.eqb c1u 79 &&
                PrimInt63.eqb c2u 68 && PrimInt63.eqb c3u 69 &&
                four_letter_kw_lp
        then
          (* "MODE(" *)
          tokenize_aux fuel' s len i5 (TModeV :: acc)
        else if PrimInt63.eqb c0 82 && PrimInt63.eqb c1u 65 &&
                PrimInt63.eqb c2u 78 && PrimInt63.eqb c3u 75 &&
                four_letter_kw_lp
        then
          (* "RANK(" *)
          tokenize_aux fuel' s len i5 (TRank :: acc)
        else if PrimInt63.eqb c0 78 && PrimInt63.eqb c1u 80 &&
                PrimInt63.eqb c2u 86 && three_letter_kw_lp
        then
          (* "NPV(" *)
          tokenize_aux fuel' s len i4 (TNpv :: acc)
        else if PrimInt63.eqb c0 86 && PrimInt63.eqb c1u 76 &&
                PrimInt63.eqb c2u 79 && PrimInt63.eqb c3u 79 &&
                PrimInt63.eqb c4u 75 && PrimInt63.eqb c5u 85 &&
                PrimInt63.eqb c6u 80 && seven_letter_kw_lp
        then
          (* "VLOOKUP(" *)
          tokenize_aux fuel' s len i8 (TVLookup :: acc)
        else if PrimInt63.eqb c0 72 && PrimInt63.eqb c1u 76 &&
                PrimInt63.eqb c2u 79 && PrimInt63.eqb c3u 79 &&
                PrimInt63.eqb c4u 75 && PrimInt63.eqb c5u 85 &&
                PrimInt63.eqb c6u 80 && seven_letter_kw_lp
        then
          (* "HLOOKUP(" *)
          tokenize_aux fuel' s len i8 (THLookup :: acc)
        else if PrimInt63.eqb c0 77 && PrimInt63.eqb c1u 65 &&
                PrimInt63.eqb c2u 84 && PrimInt63.eqb c3u 67 &&
                PrimInt63.eqb c4u 72 && five_letter_kw_lp
        then
          (* "MATCH(" *)
          tokenize_aux fuel' s len i6 (TMatchV :: acc)
        else if PrimInt63.eqb c0 73 && PrimInt63.eqb c1u 78 &&
                PrimInt63.eqb c2u 68 && PrimInt63.eqb c3u 69 &&
                PrimInt63.eqb c4u 88 && five_letter_kw_lp
        then
          (* "INDEX(" *)
          tokenize_aux fuel' s len i6 (TIndex :: acc)
        else if PrimInt63.eqb c0 87 && PrimInt63.eqb c1u 69 &&
                PrimInt63.eqb c2u 69 && PrimInt63.eqb c3u 75 &&
                PrimInt63.eqb c4u 68 && PrimInt63.eqb c5u 65 &&
                PrimInt63.eqb c6u 89 && seven_letter_kw_lp
        then
          (* "WEEKDAY(" *)
          tokenize_aux fuel' s len i8 (TWeekday :: acc)
        else if PrimInt63.eqb c0 69 && PrimInt63.eqb c1u 79 &&
                PrimInt63.eqb c2u 77 && PrimInt63.eqb c3u 79 &&
                PrimInt63.eqb c4u 78 && PrimInt63.eqb c5u 84 &&
                PrimInt63.eqb c6u 72 && seven_letter_kw_lp
        then
          (* "EOMONTH(" *)
          tokenize_aux fuel' s len i8 (TEomonth :: acc)
        else if PrimInt63.eqb c0 69 && PrimInt63.eqb c1u 68 &&
                PrimInt63.eqb c2u 65 && PrimInt63.eqb c3u 84 &&
                PrimInt63.eqb c4u 69 && five_letter_kw_lp
        then
          (* "EDATE(" *)
          tokenize_aux fuel' s len i6 (TEdate :: acc)
        else if PrimInt63.eqb c0 68 && PrimInt63.eqb c1u 65 &&
                PrimInt63.eqb c2u 84 && PrimInt63.eqb c3u 69 &&
                PrimInt63.eqb c4u 68 && PrimInt63.eqb c5u 73 &&
                PrimInt63.eqb c6u 70 && seven_letter_kw_lp
        then
          (* "DATEDIF(" *)
          tokenize_aux fuel' s len i8 (TDatedif :: acc)
        else if PrimInt63.eqb c0 68 && PrimInt63.eqb c1u 65 &&
                PrimInt63.eqb c2u 84 && PrimInt63.eqb c3u 69 &&
                four_letter_kw_lp
        then
          (* "DATE(" *)
          tokenize_aux fuel' s len i5 (TDate3 :: acc)
        else if PrimInt63.eqb c0 84 && PrimInt63.eqb c1u 79 &&
                PrimInt63.eqb c2u 68 && PrimInt63.eqb c3u 65 &&
                PrimInt63.eqb c4u 89 && five_letter_kw_lp
        then
          (* "TODAY(" *)
          tokenize_aux fuel' s len i6 (TToday :: acc)
        else if PrimInt63.eqb c0 78 && PrimInt63.eqb c1u 79 &&
                PrimInt63.eqb c2u 87 && three_letter_kw_lp
        then
          (* "NOW(" *)
          tokenize_aux fuel' s len i4 (TNow :: acc)
        else if PrimInt63.eqb c0 82 && PrimInt63.eqb c1u 65 &&
                PrimInt63.eqb c2u 78 && PrimInt63.eqb c3u 68 &&
                PrimInt63.eqb c4u 66 && PrimInt63.eqb c5u 69 &&
                PrimInt63.eqb c6u 84 && PrimInt63.eqb c7u 87 &&
                PrimInt63.eqb c8u 69 && PrimInt63.eqb c9u 69 &&
                PrimInt63.eqb c10u 78 && lparen i11
        then
          (* "RANDBETWEEN(" *)
          tokenize_aux fuel' s len (PrimInt63.add i11 1) (TRandB :: acc)
        else if PrimInt63.eqb c0 82 && PrimInt63.eqb c1u 65 &&
                PrimInt63.eqb c2u 78 && PrimInt63.eqb c3u 68 &&
                four_letter_kw_lp
        then
          (* "RAND(" *)
          tokenize_aux fuel' s len i5 (TRand :: acc)
        else if PrimInt63.eqb c0 84 && PrimInt63.eqb c1u 79 &&
                PrimInt63.eqb c2u 95 && PrimInt63.eqb c3u 73 &&
                PrimInt63.eqb c4u 78 && PrimInt63.eqb c5u 84 &&
                six_letter_kw_lp
        then
          (* "TO_INT(" *)
          tokenize_aux fuel' s len i7 (TToInt :: acc)
        else if PrimInt63.eqb c0 84 && PrimInt63.eqb c1u 79 &&
                PrimInt63.eqb c2u 95 && PrimInt63.eqb c3u 70 &&
                PrimInt63.eqb c4u 76 && PrimInt63.eqb c5u 79 &&
                PrimInt63.eqb c6u 65 && PrimInt63.eqb c7u 84 &&
                lparen i8
        then
          (* "TO_FLOAT(" *)
          tokenize_aux fuel' s len i9 (TToFloat :: acc)
        else if PrimInt63.eqb c0 84 && PrimInt63.eqb c1u 79 &&
                PrimInt63.eqb c2u 95 && PrimInt63.eqb c3u 83 &&
                PrimInt63.eqb c4u 84 && PrimInt63.eqb c5u 82 &&
                six_letter_kw_lp
        then
          (* "TO_STR(" *)
          tokenize_aux fuel' s len i7 (TToStr :: acc)
        else if PrimInt63.eqb c0 84 && PrimInt63.eqb c1u 79 &&
                PrimInt63.eqb c2u 95 && PrimInt63.eqb c3u 66 &&
                PrimInt63.eqb c4u 79 && PrimInt63.eqb c5u 79 &&
                PrimInt63.eqb c6u 76 && seven_letter_kw_lp
        then
          (* "TO_BOOL(" *)
          tokenize_aux fuel' s len i8 (TToBool :: acc)
        else if PrimInt63.eqb c0 84 && PrimInt63.eqb c1u 79 &&
                PrimInt63.eqb c2u 95 && PrimInt63.eqb c3u 68 &&
                PrimInt63.eqb c4u 65 && PrimInt63.eqb c5u 84 &&
                PrimInt63.eqb c6u 69 && seven_letter_kw_lp
        then
          (* "TO_DATE(" *)
          tokenize_aux fuel' s len i8 (TToDate :: acc)
        else if PrimInt63.eqb c0 67 && PrimInt63.eqb c1u 79 &&
                PrimInt63.eqb c2u 78 && PrimInt63.eqb c3u 67 &&
                PrimInt63.eqb c4u 65 && PrimInt63.eqb c5u 84 &&
                six_letter_kw_lp
        then
          (* "CONCAT(" *)
          tokenize_aux fuel' s len i7 (TConcat :: acc)
        else if PrimInt63.eqb c0 83 && PrimInt63.eqb c1u 85 &&
                PrimInt63.eqb c2u 66 && PrimInt63.eqb c3u 83 &&
                PrimInt63.eqb c4u 84 && PrimInt63.eqb c5u 82 &&
                six_letter_kw_lp
        then
          (* "SUBSTR(" *)
          tokenize_aux fuel' s len i7 (TSubstr :: acc)
        else if PrimInt63.eqb c0 66 && PrimInt63.eqb c1u 65 &&
                PrimInt63.eqb c2u 78 && PrimInt63.eqb c3u 68 &&
                four_letter_kw_lp
        then
          (* "BAND(" *)
          tokenize_aux fuel' s len i5 (TBAnd :: acc)
        else if PrimInt63.eqb c0 66 && PrimInt63.eqb c1u 78 &&
                PrimInt63.eqb c2u 79 && PrimInt63.eqb c3u 84 &&
                four_letter_kw_lp
        then
          (* "BNOT(" *)
          tokenize_aux fuel' s len i5 (TBNot :: acc)
        else if PrimInt63.eqb c0 66 && PrimInt63.eqb c1u 79 &&
                PrimInt63.eqb c2u 82 && three_letter_kw_lp
        then
          (* "BOR(" *)
          tokenize_aux fuel' s len i4 (TBOr :: acc)
        else if PrimInt63.eqb c0 70 && PrimInt63.eqb c1u 65 &&
                PrimInt63.eqb c2u 68 && PrimInt63.eqb c3u 68 &&
                four_letter_kw_lp
        then
          (* "FADD(" *)
          tokenize_aux fuel' s len i5 (TFAdd :: acc)
        else if PrimInt63.eqb c0 70 && PrimInt63.eqb c1u 83 &&
                PrimInt63.eqb c2u 85 && PrimInt63.eqb c3u 66 &&
                four_letter_kw_lp
        then
          (* "FSUB(" *)
          tokenize_aux fuel' s len i5 (TFSub :: acc)
        else if PrimInt63.eqb c0 70 && PrimInt63.eqb c1u 77 &&
                PrimInt63.eqb c2u 85 && PrimInt63.eqb c3u 76 &&
                four_letter_kw_lp
        then
          (* "FMUL(" *)
          tokenize_aux fuel' s len i5 (TFMul :: acc)
        else if PrimInt63.eqb c0 70 && PrimInt63.eqb c1u 68 &&
                PrimInt63.eqb c2u 73 && PrimInt63.eqb c3u 86 &&
                four_letter_kw_lp
        then
          (* "FDIV(" *)
          tokenize_aux fuel' s len i5 (TFDiv :: acc)
        else if PrimInt63.eqb c0 76 && PrimInt63.eqb c1u 69 &&
                PrimInt63.eqb c2u 78 && three_letter_kw_lp
        then
          (* "LEN(" *)
          tokenize_aux fuel' s len i4 (TLen :: acc)
        else if PrimInt63.eqb c0 86 && PrimInt63.eqb c1u 65 &&
                PrimInt63.eqb c2u 82 && three_letter_kw_lp
        then
          (* "VAR(" *)
          tokenize_aux fuel' s len i4 (TVar :: acc)
        else if PrimInt63.eqb c0 67 && PrimInt63.eqb c1u 79 &&
                PrimInt63.eqb c2u 85 && PrimInt63.eqb c3u 78 &&
                PrimInt63.eqb c4u 84 && PrimInt63.eqb c5u 65 &&
                six_letter_kw_lp
        then
          (* "COUNTA(" *)
          tokenize_aux fuel' s len i7 (TCounta :: acc)
        else if PrimInt63.eqb c0 67 && PrimInt63.eqb c1u 79 &&
                PrimInt63.eqb c2u 85 && PrimInt63.eqb c3u 78 &&
                PrimInt63.eqb c4u 84 && five_letter_kw_lp
        then
          (* "COUNT(" *)
          tokenize_aux fuel' s len i6 (TCount :: acc)
        else if PrimInt63.eqb c0 73 && PrimInt63.eqb c1u 70 &&
                PrimInt63.eqb c2u 83 && three_letter_kw_lp
        then
          (* "IFS(" *)
          tokenize_aux fuel' s len i4 (TIfs :: acc)
        else if PrimInt63.eqb c0 78 && PrimInt63.eqb c1u 79 &&
                PrimInt63.eqb c2u 84 && three_letter_kw_lp
        then
          tokenize_aux fuel' s len i4 (TNot :: acc)
        else if PrimInt63.eqb c0 65 && PrimInt63.eqb c1u 78 &&
                PrimInt63.eqb c2u 68 && three_letter_kw_lp
        then
          tokenize_aux fuel' s len i4 (TAnd :: acc)
        else if PrimInt63.eqb c0 65 && PrimInt63.eqb c1u 86 &&
                PrimInt63.eqb c2u 71 && three_letter_kw_lp
        then
          (* "AVG(" *)
          tokenize_aux fuel' s len i4 (TAvg :: acc)
        else if PrimInt63.eqb c0 83 && PrimInt63.eqb c1u 85 &&
                PrimInt63.eqb c2u 77 && three_letter_kw_lp
        then
          (* "SUM(" *)
          tokenize_aux fuel' s len i4 (TSum :: acc)
        else if PrimInt63.eqb c0 80 && PrimInt63.eqb c1u 77 &&
                PrimInt63.eqb c2u 84 && three_letter_kw_lp
        then
          (* "PMT(" *)
          tokenize_aux fuel' s len i4 (TPmt :: acc)
        else if PrimInt63.eqb c0 73 && PrimInt63.eqb c1u 82 &&
                PrimInt63.eqb c2u 82 && three_letter_kw_lp
        then
          (* "IRR(" *)
          tokenize_aux fuel' s len i4 (TIrr :: acc)
        else if PrimInt63.eqb c0 77 && PrimInt63.eqb c1u 73 &&
                PrimInt63.eqb c2u 78 && three_letter_kw_lp
        then
          (* "MIN(" *)
          tokenize_aux fuel' s len i4 (TMin :: acc)
        else if PrimInt63.eqb c0 77 && PrimInt63.eqb c1u 65 &&
                PrimInt63.eqb c2u 88 && three_letter_kw_lp
        then
          (* "MAX(" *)
          tokenize_aux fuel' s len i4 (TMax :: acc)
        else
          let two_letter_kw_lp := lparen i2 in
          (* TRUE / FALSE bare keyword literals.  The boundary
             check (next char not alphanumeric) keeps "TRUEX" flowing
             into the read_ref fallback where it fails as before. *)
          let alnum_at j :=
            if PrimInt63.ltb j len then
              let cj := PrimString.get s j in
              is_alpha cj || is_digit cj
            else false in
          if PrimInt63.eqb c0 73 && PrimInt63.eqb c1u 70 && two_letter_kw_lp
          then
            tokenize_aux fuel' s len i3 (TIf :: acc)
          else if PrimInt63.eqb c0 79 && PrimInt63.eqb c1u 82 && two_letter_kw_lp
          then
            tokenize_aux fuel' s len i3 (TOr :: acc)
          else if PrimInt63.eqb c0 80 && PrimInt63.eqb c1u 86 && two_letter_kw_lp
          then
            (* "PV(" *)
            tokenize_aux fuel' s len i3 (TPv :: acc)
          else if PrimInt63.eqb c0 70 && PrimInt63.eqb c1u 86 && two_letter_kw_lp
          then
            (* "FV(" *)
            tokenize_aux fuel' s len i3 (TFv :: acc)
          else if PrimInt63.eqb c0 84 && PrimInt63.eqb c1u 82 &&
                  PrimInt63.eqb c2u 85 && PrimInt63.eqb c3u 69 &&
                  negb (alnum_at i4)
          then
            (* "TRUE" *)
            tokenize_aux fuel' s len i4 (TTrue :: acc)
          else if PrimInt63.eqb c0 70 && PrimInt63.eqb c1u 65 &&
                  PrimInt63.eqb c2u 76 && PrimInt63.eqb c3u 83 &&
                  PrimInt63.eqb c4u 69 && negb (alnum_at i5)
          then
            (* "FALSE" *)
            tokenize_aux fuel' s len i5 (TFalse :: acc)
          else
            match read_ref fuel s len i with
            | None => None
            | Some (r, i') => tokenize_aux fuel' s len i' (TRef r :: acc)
            end
      else None
  end.

Definition tokenize (s : PrimString.string) : option (list token) :=
  let len := PrimString.length s in
  let fuel := S (nat_of_int len) in
  tokenize_aux fuel s len 0 [].

(* ----- Parsing ----- *)

(* PV (kind 0), FV (1) or PMT (2) of three to five arguments, the
   fourth and fifth 0 when left out. *)
Definition tvm_call (k : Z) (args : list Expr) : option Expr :=
  match args with
  | [a; b; c] => Some (ETvm k a b c (EInt 0%Z) (EInt 0%Z))
  | [a; b; c; d] => Some (ETvm k a b c d (EInt 0%Z))
  | [a; b; c; d; e] => Some (ETvm k a b c d e)
  | _ => None
  end.

(* IRR's guess when none is given: 0.1. *)
Definition irr_default_guess : Expr :=
  EFloat (PrimFloat.div (PrimFloat.of_uint63 1) (PrimFloat.of_uint63 10)).

(* Recursive descent.  Each non-terminal returns the parsed Expr
   plus the remaining tokens, or None on syntax error. *)

(* Desugar IFS(c1, v1, c2, v2, ..., default) into a right-nested
   chain of EIf nodes.  The argument list must have an odd length
   >= 3 (at least one (cond, val) pair plus a default).  Returns
   None on a malformed argument list. *)
Fixpoint build_ifs_chain (args : list Expr) : option Expr :=
  match args with
  | nil => None
  | default :: nil => Some default
  | c :: v :: rest =>
    match build_ifs_chain rest with
    | None => None
    | Some tail => Some (EIf c v tail)
    end
  end.

Definition desugar_ifs (args : list Expr) : option Expr :=
  match args with
  | _ :: _ :: _ :: _ => build_ifs_chain args
  | _ => None
  end.

(* SWITCH(value, c1, v1, ..., default) ≡ IFS(value=c1, v1, ..., default). *)
Fixpoint build_switch_chain (value : Expr) (args : list Expr) : option Expr :=
  match args with
  | nil => None
  | default :: nil => Some default
  | c :: v :: rest =>
    match build_switch_chain value rest with
    | None => None
    | Some tail => Some (EIf (EEq value c) v tail)
    end
  end.

Definition desugar_switch (args : list Expr) : option Expr :=
  match args with
  | value :: rest => build_switch_chain value rest
  | _ => None
  end.

(* Parse the predicate of an IF-aggregate — a comparison
   operator followed by an integer literal (optionally negated). *)
Definition parse_pred (toks : list token) : option (CmpOp * Z * list token) :=
  match toks with
  | TGt :: TInt n :: rest => Some (CmpGt, n, rest)
  | TGt :: TMinus :: TInt n :: rest => Some (CmpGt, Z.opp n, rest)
  | TLt :: TInt n :: rest => Some (CmpLt, n, rest)
  | TLt :: TMinus :: TInt n :: rest => Some (CmpLt, Z.opp n, rest)
  | TEq :: TInt n :: rest => Some (CmpEq, n, rest)
  | TEq :: TMinus :: TInt n :: rest => Some (CmpEq, Z.opp n, rest)
  | _ => None
  end.

Fixpoint parse_top (fuel : nat) (toks : list token)
    : option (Expr * list token) :=
  match fuel with
  | O => None
  | S fuel' =>
    match parse_expr fuel' toks with
    | None => None
    | Some (lhs, rest) =>
      match rest with
      | TEq :: rest' =>
        match parse_expr fuel' rest' with
        | Some (rhs, rest2) => Some (EEq lhs rhs, rest2)
        | None => None
        end
      | TLt :: rest' =>
        match parse_expr fuel' rest' with
        | Some (rhs, rest2) => Some (ELt lhs rhs, rest2)
        | None => None
        end
      | TGt :: rest' =>
        match parse_expr fuel' rest' with
        | Some (rhs, rest2) => Some (EGt lhs rhs, rest2)
        | None => None
        end
      | TNeq :: rest' =>
        (* `a <> b` desugars to `NOT(a = b)` so no new Expr constructor is
           required for the kernel; the surface change is parser-only. *)
        match parse_expr fuel' rest' with
        | Some (rhs, rest2) => Some (ENot (EEq lhs rhs), rest2)
        | None => None
        end
      | _ => Some (lhs, rest)
      end
    end
  end

with parse_expr (fuel : nat) (toks : list token)
    : option (Expr * list token) :=
  match fuel with
  | O => None
  | S fuel' =>
    match parse_term fuel' toks with
    | None => None
    | Some (lhs, rest) => parse_expr_tail fuel' lhs rest
    end
  end

with parse_expr_tail (fuel : nat) (lhs : Expr) (toks : list token)
    : option (Expr * list token) :=
  match fuel with
  | O => Some (lhs, toks)
  | S fuel' =>
    match toks with
    | TPlus :: rest =>
      match parse_term fuel' rest with
      | Some (rhs, rest') => parse_expr_tail fuel' (EAdd lhs rhs) rest'
      | None => None
      end
    | TMinus :: rest =>
      match parse_term fuel' rest with
      | Some (rhs, rest') => parse_expr_tail fuel' (ESub lhs rhs) rest'
      | None => None
      end
    | _ => Some (lhs, toks)
    end
  end

with parse_term (fuel : nat) (toks : list token)
    : option (Expr * list token) :=
  match fuel with
  | O => None
  | S fuel' =>
    match parse_factor fuel' toks with
    | None => None
    | Some (lhs, rest) => parse_term_tail fuel' lhs rest
    end
  end

with parse_term_tail (fuel : nat) (lhs : Expr) (toks : list token)
    : option (Expr * list token) :=
  match fuel with
  | O => Some (lhs, toks)
  | S fuel' =>
    match toks with
    | TMul :: rest =>
      match parse_factor fuel' rest with
      | Some (rhs, rest') => parse_term_tail fuel' (EMul lhs rhs) rest'
      | None => None
      end
    | TDiv :: rest =>
      match parse_factor fuel' rest with
      | Some (rhs, rest') => parse_term_tail fuel' (EDiv lhs rhs) rest'
      | None => None
      end
    | TMod :: rest =>
      match parse_factor fuel' rest with
      | Some (rhs, rest') => parse_term_tail fuel' (EMod lhs rhs) rest'
      | None => None
      end
    | TPow :: rest =>
      match parse_factor fuel' rest with
      | Some (rhs, rest') => parse_term_tail fuel' (EPow lhs rhs) rest'
      | None => None
      end
    | _ => Some (lhs, toks)
    end
  end

with parse_factor (fuel : nat) (toks : list token)
    : option (Expr * list token) :=
  match fuel with
  | O => None
  | S fuel' =>
    match toks with
    | TMinus :: rest =>
      match parse_factor fuel' rest with
      (* Negate a float literal in place so "-2.5" yields
         [EFloat (-2.5)] instead of the integer-typed [ESub] that
         would degrade to EErr at evaluation. *)
      | Some (EFloat f, rest') => Some (EFloat (PrimFloat.opp f), rest')
      | Some (e, rest') => Some (ESub (EInt 0%Z) e, rest')
      | None => None
      end
    | TLParen :: rest =>
      match parse_top fuel' rest with
      | Some (e, TRParen :: rest') => Some (e, rest')
      | _ => None
      end
    | TInt n :: rest => Some (EInt n, rest)
    | TRef r :: rest => Some (ERef r, rest)
    (* Literal tokens map directly onto the existing
       EFloat / EStr / EBool constructors. *)
    | TFloat f :: rest => Some (EFloat f, rest)
    | TStr sv :: rest => Some (EStr sv, rest)
    | TTrue :: rest => Some (EBool true, rest)
    | TFalse :: rest => Some (EBool false, rest)
    | TIf :: rest =>
      match parse_top fuel' rest with
      | Some (cnd, TComma :: rest1) =>
        match parse_top fuel' rest1 with
        | Some (th, TComma :: rest2) =>
          match parse_top fuel' rest2 with
          | Some (el, TRParen :: rest3) => Some (EIf cnd th el, rest3)
          | _ => None
          end
        | _ => None
        end
      | _ => None
      end
    | TNot :: rest =>
      match parse_top fuel' rest with
      | Some (a, TRParen :: rest') => Some (ENot a, rest')
      | _ => None
      end
    | TAnd :: rest =>
      match parse_top fuel' rest with
      | Some (a, TComma :: rest1) =>
        match parse_top fuel' rest1 with
        | Some (b, TRParen :: rest2) => Some (EAnd a b, rest2)
        | _ => None
        end
      | _ => None
      end
    | TOr :: rest =>
      match parse_top fuel' rest with
      | Some (a, TComma :: rest1) =>
        match parse_top fuel' rest1 with
        | Some (b, TRParen :: rest2) => Some (EOr a b, rest2)
        | _ => None
        end
      | _ => None
      end
    | TIfErr :: rest =>
      match parse_top fuel' rest with
      | Some (a, TComma :: rest1) =>
        match parse_top fuel' rest1 with
        | Some (fb, TRParen :: rest2) => Some (EIfErr a fb, rest2)
        | _ => None
        end
      | _ => None
      end
    | TSum :: TRef r1 :: TColon :: TRef r2 :: TRParen :: rest' =>
      Some (ESum r1 r2, rest')
    | TAvg :: TRef r1 :: TColon :: TRef r2 :: TRParen :: rest' =>
      Some (EAvg r1 r2, rest')
    | TCount :: TRef r1 :: TColon :: TRef r2 :: TRParen :: rest' =>
      (* COUNT now counts numeric cells (Excel semantics);
         the rectangle-cardinality ECount is reachable as RANGE_SIZE. *)
      Some (ECountN r1 r2, rest')
    | TMin :: TRef r1 :: TColon :: TRef r2 :: TRParen :: rest' =>
      Some (EMin r1 r2, rest')
    | TMax :: TRef r1 :: TColon :: TRef r2 :: TRParen :: rest' =>
      Some (EMax r1 r2, rest')
    (* RANGE_SIZE is the rectangle-cardinality semantics of the
       original ECount constructor, kept under its own spelling now
       that COUNT means "numeric cells". *)
    | TRangeSize :: TRef r1 :: TColon :: TRef r2 :: TRParen :: rest' =>
      Some (ECount r1 r2, rest')
    (* SUMIF(range, pred, sum_anchor) / COUNTIF(range, pred)
       / AVERAGEIF(range, pred, sum_anchor).  The predicate is a
       comparison against an integer literal, e.g. >3, <0, =42. *)
    | TSumIf :: TRef r1 :: TColon :: TRef r2 :: TComma :: rest =>
      match parse_pred rest with
      | Some (op, lit, TComma :: TRef r3 :: TRParen :: rest') =>
        Some (ESumIf r1 r2 op lit r3, rest')
      | _ => None
      end
    | TCountIf :: TRef r1 :: TColon :: TRef r2 :: TComma :: rest =>
      match parse_pred rest with
      | Some (op, lit, TRParen :: rest') =>
        Some (ECountIf r1 r2 op lit, rest')
      | _ => None
      end
    | TAvgIf :: TRef r1 :: TColon :: TRef r2 :: TComma :: rest =>
      match parse_pred rest with
      | Some (op, lit, TComma :: TRef r3 :: TRParen :: rest') =>
        Some (EAvgIf r1 r2 op lit r3, rest')
      | _ => None
      end
    | TCounta :: TRef r1 :: TColon :: TRef r2 :: TRParen :: rest' =>
      (* COUNTA counts non-empty cells. *)
      Some (ECountA r1 r2, rest')
    (* String operators. *)
    | TUpper :: rest =>
      match parse_top fuel' rest with
      | Some (a, TRParen :: rest') => Some (EUpper a, rest')
      | _ => None
      end
    | TLower :: rest =>
      match parse_top fuel' rest with
      | Some (a, TRParen :: rest') => Some (ELower a, rest')
      | _ => None
      end
    | TTrim :: rest =>
      match parse_top fuel' rest with
      | Some (a, TRParen :: rest') => Some (ETrim a, rest')
      | _ => None
      end
    | TFind :: rest =>
      match parse_top fuel' rest with
      | Some (n, TComma :: rest1) =>
        match parse_top fuel' rest1 with
        | Some (h, TRParen :: rest2) => Some (EFind n h, rest2)
        | _ => None
        end
      | _ => None
      end
    | TReplaceS :: rest =>
      match parse_top fuel' rest with
      | Some (t, TComma :: rest1) =>
        match parse_top fuel' rest1 with
        | Some (st, TComma :: rest2) =>
          match parse_top fuel' rest2 with
          | Some (ct, TComma :: rest3) =>
            match parse_top fuel' rest3 with
            | Some (rp, TRParen :: rest4) =>
              Some (EReplaceS t st ct rp, rest4)
            | _ => None
            end
          | _ => None
          end
        | _ => None
        end
      | _ => None
      end
    (* Date functions. *)
    | TDate3 :: rest =>
      match parse_top fuel' rest with
      | Some (y, TComma :: rest1) =>
        match parse_top fuel' rest1 with
        | Some (m, TComma :: rest2) =>
          match parse_top fuel' rest2 with
          | Some (d, TRParen :: rest3) => Some (EDate3 y m d, rest3)
          | _ => None
          end
        | _ => None
        end
      | _ => None
      end
    | TWeekday :: rest =>
      match parse_top fuel' rest with
      | Some (a, TRParen :: rest') => Some (EWeekdayF a, rest')
      | _ => None
      end
    | TEdate :: rest =>
      match parse_top fuel' rest with
      | Some (a, TComma :: rest1) =>
        match parse_top fuel' rest1 with
        | Some (b, TRParen :: rest2) => Some (EEdateF a b, rest2)
        | _ => None
        end
      | _ => None
      end
    | TEomonth :: rest =>
      match parse_top fuel' rest with
      | Some (a, TComma :: rest1) =>
        match parse_top fuel' rest1 with
        | Some (b, TRParen :: rest2) => Some (EEomonthF a b, rest2)
        | _ => None
        end
      | _ => None
      end
    | TDatedif :: rest =>
      (* DATEDIF(start, end, unit): unit 0 = days, 1 = months,
         2 = years. *)
      match parse_top fuel' rest with
      | Some (a, TComma :: rest1) =>
        match parse_top fuel' rest1 with
        | Some (b, TComma :: rest2) =>
          match parse_top fuel' rest2 with
          | Some (u, TRParen :: rest3) => Some (EDatedif a b u, rest3)
          | _ => None
          end
        | _ => None
        end
      | _ => None
      end
    (* Wall clock (nullary). *)
    | TToday :: TRParen :: rest' => Some (ETodayF, rest')
    | TNow :: TRParen :: rest' => Some (ENowF, rest')
    (* Randomness.  RAND() and RANDBETWEEN(lo, hi) parse to the
       unseeded forms; commit-time [subst_rand] bakes the draws. *)
    | TRand :: TRParen :: rest' => Some (ERand, rest')
    | TRandB :: rest =>
      match parse_top fuel' rest with
      | Some (lo, TComma :: rest1) =>
        match parse_top fuel' rest1 with
        | Some (hi, TRParen :: rest2) =>
          Some (ERandK 0%Z lo hi, rest2)
        | _ => None
        end
      | _ => None
      end
    (* Explicit coercions. *)
    | TToInt :: rest =>
      match parse_top fuel' rest with
      | Some (a, TRParen :: rest') => Some (EToInt a, rest')
      | _ => None
      end
    | TToFloat :: rest =>
      match parse_top fuel' rest with
      | Some (a, TRParen :: rest') => Some (EToFloat a, rest')
      | _ => None
      end
    | TToStr :: rest =>
      match parse_top fuel' rest with
      | Some (a, TRParen :: rest') => Some (EToStr a, rest')
      | _ => None
      end
    | TToBool :: rest =>
      match parse_top fuel' rest with
      | Some (a, TRParen :: rest') => Some (EToBool a, rest')
      | _ => None
      end
    | TToDate :: rest =>
      match parse_top fuel' rest with
      | Some (a, TRParen :: rest') => Some (EToDate a, rest')
      | _ => None
      end
    (* Financial functions. *)
    | TPv :: rest =>
      match parse_arg_list fuel' rest [] with
      | Some (args, rest') =>
        match tvm_call 0%Z args with Some e => Some (e, rest') | None => None end
      | None => None
      end
    | TFv :: rest =>
      match parse_arg_list fuel' rest [] with
      | Some (args, rest') =>
        match tvm_call 1%Z args with Some e => Some (e, rest') | None => None end
      | None => None
      end
    | TPmt :: rest =>
      match parse_arg_list fuel' rest [] with
      | Some (args, rest') =>
        match tvm_call 2%Z args with Some e => Some (e, rest') | None => None end
      | None => None
      end
    | TIrr :: TRef r1 :: TColon :: TRef r2 :: TRParen :: rest' =>
      Some (EIrr irr_default_guess r1 r2, rest')
    | TIrr :: TRef r1 :: TColon :: TRef r2 :: TComma :: rest =>
      match parse_top fuel' rest with
      | Some (g, TRParen :: rest') => Some (EIrr g r1 r2, rest')
      | _ => None
      end
    (* #REF! *)
    | TRefErr :: rest => Some (ERef ref_invalid, rest)
    (* String operators with function syntax. *)
    | TConcat :: rest =>
      match parse_top fuel' rest with
      | Some (a, TComma :: rest1) =>
        match parse_top fuel' rest1 with
        | Some (b, TRParen :: rest2) => Some (EConcat a b, rest2)
        | _ => None
        end
      | _ => None
      end
    | TLen :: rest =>
      match parse_top fuel' rest with
      | Some (a, TRParen :: rest') => Some (ELen a, rest')
      | _ => None
      end
    | TSubstr :: rest =>
      (* SUBSTR(text, start(0-based), length) *)
      match parse_top fuel' rest with
      | Some (a, TComma :: rest1) =>
        match parse_top fuel' rest1 with
        | Some (b, TComma :: rest2) =>
          match parse_top fuel' rest2 with
          | Some (c, TRParen :: rest3) => Some (ESubstr a b c, rest3)
          | _ => None
          end
        | _ => None
        end
      | _ => None
      end
    (* Boolean-only operators. *)
    | TBAnd :: rest =>
      match parse_top fuel' rest with
      | Some (a, TComma :: rest1) =>
        match parse_top fuel' rest1 with
        | Some (b, TRParen :: rest2) => Some (EBAnd a b, rest2)
        | _ => None
        end
      | _ => None
      end
    | TBOr :: rest =>
      match parse_top fuel' rest with
      | Some (a, TComma :: rest1) =>
        match parse_top fuel' rest1 with
        | Some (b, TRParen :: rest2) => Some (EBOr a b, rest2)
        | _ => None
        end
      | _ => None
      end
    | TBNot :: rest =>
      match parse_top fuel' rest with
      | Some (a, TRParen :: rest') => Some (EBNot a, rest')
      | _ => None
      end
    (* Float-only arithmetic. *)
    | TFAdd :: rest =>
      match parse_top fuel' rest with
      | Some (a, TComma :: rest1) =>
        match parse_top fuel' rest1 with
        | Some (b, TRParen :: rest2) => Some (EFAdd a b, rest2)
        | _ => None
        end
      | _ => None
      end
    | TFSub :: rest =>
      match parse_top fuel' rest with
      | Some (a, TComma :: rest1) =>
        match parse_top fuel' rest1 with
        | Some (b, TRParen :: rest2) => Some (EFSub a b, rest2)
        | _ => None
        end
      | _ => None
      end
    | TFMul :: rest =>
      match parse_top fuel' rest with
      | Some (a, TComma :: rest1) =>
        match parse_top fuel' rest1 with
        | Some (b, TRParen :: rest2) => Some (EFMul a b, rest2)
        | _ => None
        end
      | _ => None
      end
    | TFDiv :: rest =>
      match parse_top fuel' rest with
      | Some (a, TComma :: rest1) =>
        match parse_top fuel' rest1 with
        | Some (b, TRParen :: rest2) => Some (EFDiv a b, rest2)
        | _ => None
        end
      | _ => None
      end
    (* Exact-match lookups. *)
    | TVLookup :: rest =>
      (* VLOOKUP(x, range, col[, mode]): a literal fourth argument of
         1 or TRUE selects approximate (sorted-range) matching; 0 or
         FALSE keeps the exact form. *)
      match parse_top fuel' rest with
      | Some (x, TComma :: TRef r1 :: TColon :: TRef r2
                   :: TComma :: rest1) =>
        match parse_top fuel' rest1 with
        | Some (ci, TRParen :: rest2) =>
          Some (EVLookup x r1 r2 ci, rest2)
        | Some (ci, TComma :: rest2) =>
          match parse_top fuel' rest2 with
          | Some (EInt 0%Z, TRParen :: rest3) =>
            Some (EVLookup x r1 r2 ci, rest3)
          | Some (EBool false, TRParen :: rest3) =>
            Some (EVLookup x r1 r2 ci, rest3)
          | Some (EInt 1%Z, TRParen :: rest3) =>
            Some (EVLookupA x r1 r2 ci, rest3)
          | Some (EBool true, TRParen :: rest3) =>
            Some (EVLookupA x r1 r2 ci, rest3)
          | _ => None
          end
        | _ => None
        end
      | _ => None
      end
    | THLookup :: rest =>
      (* HLOOKUP(x, range, row[, mode]) — mode as in VLOOKUP. *)
      match parse_top fuel' rest with
      | Some (x, TComma :: TRef r1 :: TColon :: TRef r2
                   :: TComma :: rest1) =>
        match parse_top fuel' rest1 with
        | Some (ri, TRParen :: rest2) =>
          Some (EHLookup x r1 r2 ri, rest2)
        | Some (ri, TComma :: rest2) =>
          match parse_top fuel' rest2 with
          | Some (EInt 0%Z, TRParen :: rest3) =>
            Some (EHLookup x r1 r2 ri, rest3)
          | Some (EBool false, TRParen :: rest3) =>
            Some (EHLookup x r1 r2 ri, rest3)
          | Some (EInt 1%Z, TRParen :: rest3) =>
            Some (EHLookupA x r1 r2 ri, rest3)
          | Some (EBool true, TRParen :: rest3) =>
            Some (EHLookupA x r1 r2 ri, rest3)
          | _ => None
          end
        | _ => None
        end
      | _ => None
      end
    | TMatchV :: rest =>
      (* MATCH(x, range[, type]): literal type 0 = exact (default),
         1 = approximate. *)
      match parse_top fuel' rest with
      | Some (x, TComma :: TRef r1 :: TColon :: TRef r2
                   :: TRParen :: rest') =>
        Some (EMatchV x r1 r2, rest')
      | Some (x, TComma :: TRef r1 :: TColon :: TRef r2
                   :: TComma :: rest1) =>
        match parse_top fuel' rest1 with
        | Some (EInt 0%Z, TRParen :: rest2) =>
          Some (EMatchV x r1 r2, rest2)
        | Some (EInt 1%Z, TRParen :: rest2) =>
          Some (EMatchA x r1 r2, rest2)
        | _ => None
        end
      | _ => None
      end
    | TIndex :: TRef r1 :: TColon :: TRef r2 :: TComma :: rest =>
      (* INDEX(range, row, col) *)
      match parse_top fuel' rest with
      | Some (ri, TComma :: rest1) =>
        match parse_top fuel' rest1 with
        | Some (ci, TRParen :: rest2) =>
          Some (EIndex r1 r2 ri ci, rest2)
        | _ => None
        end
      | _ => None
      end
    (* Order statistics and NPV. *)
    | TMedian :: TRef r1 :: TColon :: TRef r2 :: TRParen :: rest' =>
      Some (EMedian r1 r2, rest')
    | TModeV :: TRef r1 :: TColon :: TRef r2 :: TRParen :: rest' =>
      Some (EModeV r1 r2, rest')
    | TRank :: rest =>
      (* RANK(x, range) *)
      match parse_top fuel' rest with
      | Some (x, TComma :: TRef r1 :: TColon :: TRef r2
                   :: TRParen :: rest') =>
        Some (ERank x r1 r2, rest')
      | _ => None
      end
    | TPercentile :: TRef r1 :: TColon :: TRef r2 :: TComma :: rest =>
      (* PERCENTILE(range, k) *)
      match parse_top fuel' rest with
      | Some (k, TRParen :: rest') => Some (EPercentile k r1 r2, rest')
      | _ => None
      end
    | TNpv :: rest =>
      (* NPV(d, range) *)
      match parse_top fuel' rest with
      | Some (d, TComma :: TRef r1 :: TColon :: TRef r2
                   :: TRParen :: rest') =>
        Some (ENpvZ d r1 r2, rest')
      | _ => None
      end
    (* Variance / standard deviation. *)
    | TVar :: TRef r1 :: TColon :: TRef r2 :: TRParen :: rest' =>
      Some (EVarSamp r1 r2, rest')
    | TVarP :: TRef r1 :: TColon :: TRef r2 :: TRParen :: rest' =>
      Some (EVarPop r1 r2, rest')
    | TStdev :: TRef r1 :: TColon :: TRef r2 :: TRParen :: rest' =>
      Some (EStdevSamp r1 r2, rest')
    | TStdevP :: TRef r1 :: TColon :: TRef r2 :: TRParen :: rest' =>
      Some (EStdevPop r1 r2, rest')
    | TIfs :: rest =>
      (* IFS(c1, v1, c2, v2, ..., default).  Parsed as a flat
         comma-separated list with the final entry treated as the
         default; the result is the right-nested EIf chain. *)
      match parse_arg_list fuel' rest [] with
      | Some (args, rest') =>
          match desugar_ifs args with
          | Some e => Some (e, rest')
          | None => None
          end
      | None => None
      end
    | TSwitch :: rest =>
      (* SWITCH(value, c1, v1, c2, v2, ..., default).  Equivalent to
         IFS(value = c1, v1, value = c2, v2, ..., default). *)
      match parse_arg_list fuel' rest [] with
      | Some (args, rest') =>
          match desugar_switch args with
          | Some e => Some (e, rest')
          | None => None
          end
      | None => None
      end
    | _ => None
    end
  end

with parse_arg_list (fuel : nat) (toks : list token) (acc : list Expr)
    : option (list Expr * list token) :=
  match fuel with
  | O => None
  | S fuel' =>
    match toks with
    | TRParen :: rest => Some (rev acc, rest)
    | _ =>
      match parse_top fuel' toks with
      | None => None
      | Some (e, rest) =>
        match rest with
        | TComma :: rest' => parse_arg_list fuel' rest' (e :: acc)
        | TRParen :: rest' => Some (rev (e :: acc), rest')
        | _ => None
        end
      end
    end
  end.

(* ----- Top-level entry points ----- *)

(* Maximum formula input length.  Past this point the parser rejects
   without tokenizing — a pathological 1MB string in a cell otherwise
   pegs a CPU core.  4096 chars is well past any realistic formula. *)
Definition formula_input_max : int := 4096%uint63.

(* Maximum tree depth for parsed expressions.  Past this point the
   parser rejects with `None`.  Deep nesting that bypasses this cap
   would otherwise fuel-exhaust silently at evaluation time. *)
Definition formula_depth_max : nat := 64%nat.

(* Recursive depth check on an [Expr]: returns the maximum nesting
   depth.  Constant subtrees count as 1. *)
Fixpoint expr_depth (e : Expr) : nat :=
  match e with
  | EInt _ | ERef _ | EFloat _ | EStr _ | EBool _
  | ETodayF | ENowF | ERand => 1
  | ESum _ _ | EAvg _ _ | ECount _ _ | EMin _ _ | EMax _ _
  | ECountN _ _ | ECountA _ _
  | ESumIf _ _ _ _ _ | ECountIf _ _ _ _ | EAvgIf _ _ _ _ _
  | EVarSamp _ _ | EVarPop _ _ | EStdevSamp _ _ | EStdevPop _ _
  | EMedian _ _ | EModeV _ _ => 1
  | ERandK _ a b => S (Nat.max (expr_depth a) (expr_depth b))
  | ERank x _ _ | EPercentile x _ _ | ENpvZ x _ _
  | EMatchV x _ _ | EMatchA x _ _ | EIrr x _ _ => S (expr_depth x)
  | ETvm _ a b c d e =>
    S (Nat.max (expr_depth a)
         (Nat.max (expr_depth b)
            (Nat.max (expr_depth c) (Nat.max (expr_depth d) (expr_depth e)))))
  | EVLookup x _ _ i | EHLookup x _ _ i
  | EVLookupA x _ _ i | EHLookupA x _ _ i =>
    S (Nat.max (expr_depth x) (expr_depth i))
  | EIndex _ _ a b => S (Nat.max (expr_depth a) (expr_depth b))
  | EWeekdayF a => S (expr_depth a)
  | EEdateF a b | EEomonthF a b =>
    S (Nat.max (expr_depth a) (expr_depth b))
  | EDate3 a b c | EDatedif a b c =>
    S (Nat.max (expr_depth a) (Nat.max (expr_depth b) (expr_depth c)))
  | ENot a | ELen a | EBNot a
  | EUpper a | ELower a | ETrim a
  | EToInt a | EToFloat a | EToStr a | EToBool a | EToDate a =>
    S (expr_depth a)
  | EAdd a b | ESub a b | EMul a b | EDiv a b
  | EEq a b | ELt a b | EGt a b
  | EMod a b | EPow a b
  | EAnd a b | EOr a b
  | EIfErr a b
  | EFAdd a b | EFSub a b | EFMul a b | EFDiv a b
  | EConcat a b
  | EBAnd a b | EBOr a b
  | EFind a b => S (Nat.max (expr_depth a) (expr_depth b))
  | EIf a b c | ESubstr a b c =>
    S (Nat.max (expr_depth a) (Nat.max (expr_depth b) (expr_depth c)))
  | EReplaceS a b c d =>
    S (Nat.max (Nat.max (expr_depth a) (expr_depth b))
               (Nat.max (expr_depth c) (expr_depth d)))
  end.

Definition parse_formula (s : PrimString.string) : option Expr :=
  let len := PrimString.length s in
  if PrimInt63.ltb formula_input_max len then None
  else
    match tokenize s with
    | None => None
    | Some toks =>
      (* parse_top -> parse_expr -> parse_term -> parse_factor consumes
         four levels per leaf, plus deeper nesting through TLParen,
         TMinus, and TIf.  The bound is linear in token count with a
         constant safety margin. *)
      let fuel := plus 100 (mult 8 (length toks)) in
      match parse_top fuel toks with
      | Some (e, []) =>
          if Nat.ltb formula_depth_max (expr_depth e) then None
          else Some e
      | _ => None
      end
    end.

(* YYYY-MM-DD date literal for non-formula cell input and
   CSV import.  Whole-string match; the month and day must be in
   range for the given year (no normalization at the literal level). *)
Definition parse_date_literal (s : PrimString.string) : option Z :=
  let len := PrimString.length s in
  let fuel := S (nat_of_int len) in
  let i0 := skip_ws fuel s len 0 in
  match read_int fuel s len i0 with
  | None => None
  | Some (y, i1) =>
    if negb (andb (PrimInt63.ltb i1 len)
                  (PrimInt63.eqb (char_to_int (PrimString.get s i1)) 45))
    then None
    else
      match read_int fuel s len (PrimInt63.add i1 1) with
      | None => None
      | Some (m, i2) =>
        if negb (andb (PrimInt63.ltb i2 len)
                      (PrimInt63.eqb (char_to_int (PrimString.get s i2))
                                     45))
        then None
        else
          match read_int fuel s len (PrimInt63.add i2 1) with
          | None => None
          | Some (d, i3) =>
            let i4 := skip_ws fuel s len i3 in
            if negb (PrimInt63.leb len i4) then None
            else if orb (orb (Z.ltb m 1%Z) (Z.gtb m 12%Z))
                        (orb (Z.ltb d 1%Z)
                             (Z.gtb d (days_in_month y m)))
            then None
            else Some (date_to_days y m d)
          end
      end
  end.

(* The cell a reference such as B5 names, in either case, with spaces
   around it. *)
Definition parse_ref_text (s : PrimString.string) : option CellRef :=
  let t := str_upper (str_trim s) in
  let len := PrimString.length t in
  match read_ref (S (nat_of_int len)) t len 0 with
  | Some (r, i) => if PrimInt63.eqb i len then Some r else None
  | None => None
  end.

(* The first place from [i] on where [s] holds the byte [b]. *)
Fixpoint find_byte (fuel : nat) (s : PrimString.string) (len i b : int)
  : option int :=
  match fuel with
  | O => None
  | S fuel' =>
    if PrimInt63.leb len i then None
    else if PrimInt63.eqb (char_to_int (PrimString.get s i)) b then Some i
    else find_byte fuel' s len (PrimInt63.add i 1) b
  end.

(* The corners of a range written as two references around a colon,
   such as A1:C5, or as one reference, which is a range of one cell,
   with the top-left corner first whichever corners are written. *)
Definition parse_range_text (s : PrimString.string)
  : option (CellRef * CellRef) :=
  let len := PrimString.length s in
  let corners :=
    match find_byte (S (nat_of_int len)) s len 0 58 with
    | Some i =>
      match parse_ref_text (PrimString.sub s 0 i),
            parse_ref_text (PrimString.sub s (PrimInt63.add i 1)
                              (PrimInt63.sub len (PrimInt63.add i 1))) with
      | Some a, Some b => Some (a, b)
      | _, _ => None
      end
    | None =>
      match parse_ref_text s with
      | Some a => Some (a, a)
      | None => None
      end
    end in
  match corners with
  | Some (a, b) =>
    let c1 := cell_col_of a in let c2 := cell_col_of b in
    let r1 := cell_row_of a in let r2 := cell_row_of b in
    Some (mkRef (if PrimInt63.ltb c2 c1 then c2 else c1)
                (if PrimInt63.ltb r2 r1 then r2 else r1),
          mkRef (if PrimInt63.ltb c2 c1 then c1 else c2)
                (if PrimInt63.ltb r2 r1 then r1 else r2))
  | None => None
  end.

(* Standalone integer-literal parser used for non-formula cell
   input.  Accepts surrounding whitespace and an optional leading
   minus sign.  The negated path uses [read_digits_neg] so the user
   can enter [-9223372036854775808] (INT64_MIN). *)
Definition parse_int_literal (s : PrimString.string) : option Z :=
  let len := PrimString.length s in
  let fuel := S (nat_of_int len) in
  let i := skip_ws fuel s len 0 in
  let '(neg, j) :=
    if PrimInt63.ltb i len &&
       PrimInt63.eqb (char_to_int (PrimString.get s i)) 45
    then (true, PrimInt63.add i 1) else (false, i) in
  let result :=
    if neg
    then read_digits_neg fuel s len j 0%Z false
    else read_digits fuel s len j 0%Z false in
  match result with
  | Some (v, k, true) =>
      let k' := skip_ws fuel s len k in
      if PrimInt63.leb len k' then
        (* read_digits_neg already returns a negative value. *)
        Some v
      else None
  | _ => None
  end.

(* Standalone float literal for non-formula cell input: optional
   surrounding whitespace, an optional leading minus, then digits with
   a fraction and/or an exponent ("2.5", "-1e3", "6.02E+23"). *)
Definition parse_float_literal (s : PrimString.string)
    : option PrimFloat.float :=
  let len := PrimString.length s in
  let fuel := S (nat_of_int len) in
  let i := skip_ws fuel s len 0 in
  let '(neg, j) :=
    if PrimInt63.ltb i len &&
       PrimInt63.eqb (char_to_int (PrimString.get s i)) 45
    then (true, PrimInt63.add i 1) else (false, i) in
  if negb (PrimInt63.ltb j len && is_digit (PrimString.get s j)) then None
  else
    match classify_number fuel s len j with
    | NumFloat e =>
      if PrimInt63.leb len (skip_ws fuel s len e) then
        let f := float_of_literal (PrimString.sub s j (PrimInt63.sub e j)) in
        Some (if neg then PrimFloat.opp f else f)
      else None
    | NumInt | NumBad => None
    end.

(* TRUE / FALSE typed as plain text, in any case, with surrounding
   whitespace allowed. *)
Definition parse_bool_literal (s : PrimString.string) : option bool :=
  let t := str_upper (str_trim s) in
  if str_eqb t "TRUE" then Some true
  else if str_eqb t "FALSE" then Some false
  else None.

Theorem parse_bool_literal_mixed_case :
  parse_bool_literal " tRuE "%pstring = Some true.
Proof. vm_compute. reflexivity. Qed.

(* ----- Plain-text cell input ----- *)

Fixpoint all_ws_aux (fuel : nat) (s : PrimString.string) (len i : int) : bool :=
  match fuel with
  | O => true
  | S fuel' =>
    if PrimInt63.ltb i len then
      if is_space (PrimString.get s i)
      then all_ws_aux fuel' s len (PrimInt63.add i 1)
      else false
    else true
  end.

Definition all_whitespace (s : PrimString.string) : bool :=
  let len := PrimString.length s in
  all_ws_aux (S (nat_of_int len)) s len 0.

(* True when the text, after leading spaces, starts with '=', which
   makes the input a formula. *)
Definition starts_with_eq (s : PrimString.string) : bool :=
  let len := PrimString.length s in
  let fix find_first (fuel : nat) (i : int) : bool :=
    match fuel with
    | O => false
    | S fuel' =>
      if PrimInt63.ltb i len then
        let c := char_to_int (PrimString.get s i) in
        if PrimInt63.eqb c 32 then find_first fuel' (PrimInt63.add i 1)
        else PrimInt63.eqb c 61
      else false
    end in
  find_first (S (nat_of_int len)) 0.

(* The formula body after the leading '=' (and any spaces before it). *)
Definition strip_leading_eq (s : PrimString.string) : PrimString.string :=
  let len := PrimString.length s in
  let fix find_start (fuel : nat) (i : int) : int :=
    match fuel with
    | O => i
    | S fuel' =>
      if PrimInt63.ltb i len then
        let c := char_to_int (PrimString.get s i) in
        if PrimInt63.eqb c 32 then find_start fuel' (PrimInt63.add i 1)
        else if PrimInt63.eqb c 61 then PrimInt63.add i 1
        else i
      else i
    end in
  let start := find_start (S (nat_of_int len)) 0 in
  PrimString.sub s start (PrimInt63.sub len start).

(* ----- Links ----- *)

(* Whether [s] begins with [p], a lower-case prefix, comparing the
   letters of [s] in lower case. *)
Definition prefix_ci (p s : PrimString.string) : bool :=
  let pl := PrimString.length p in
  let sl := PrimString.length s in
  andb (PrimInt63.leb pl sl)
       (str_eqb (str_lower (PrimString.sub s 0 pl)) p).

(* The length of the scheme [s] starts with when it is one a link may
   open (http://, https:// or mailto:), and 0 otherwise. *)
Definition url_scheme_len (s : PrimString.string) : int :=
  if prefix_ci "https://" s then 8
  else if prefix_ci "http://" s then 7
  else if prefix_ci "mailto:" s then 7
  else 0.

(* True when no byte of s[i..len) is a space, a control character, DEL
   or an angle bracket. *)
Fixpoint url_bytes_ok (s : PrimString.string) (len i : int) (fuel : nat)
  : bool :=
  match fuel with
  | O => true
  | S fuel' =>
    if PrimInt63.leb len i then true
    else
      let c := char_to_int (PrimString.get s i) in
      if orb (orb (PrimInt63.leb c 32) (PrimInt63.eqb c 127))
             (orb (PrimInt63.eqb c 60) (PrimInt63.eqb c 62))
      then false
      else url_bytes_ok s len (PrimInt63.add i 1) fuel'
  end.

(* A URL a link may open: one of those schemes, at least one byte after
   it, and no byte [url_bytes_ok] refuses.  The opener in the C++
   binding applies the same test. *)
Definition url_ok (s : PrimString.string) : bool :=
  let len := PrimString.length s in
  let k := url_scheme_len s in
  andb (andb (PrimInt63.ltb 0 k) (PrimInt63.ltb k len))
       (url_bytes_ok s len 0 (S (Z.to_nat (Uint63.to_Z len)))).

(* The index of the last '<' in s[0..i), if there is one. *)
Fixpoint last_lt (s : PrimString.string) (i : int) (fuel : nat)
  : option int :=
  match fuel with
  | O => None
  | S fuel' =>
    if PrimInt63.eqb i 0 then None
    else
      let j := PrimInt63.sub i 1 in
      if PrimInt63.eqb (char_to_int (PrimString.get s j)) 60 then Some j
      else last_lt s j fuel'
  end.

(* The link that text spells, if any.  A URL a link may open links to
   itself, "label <URL>" shows the label and links to the URL, and
   "<URL>" shows the URL.  Spaces around the text and around the label
   are dropped. *)
Definition link_of_text (s : PrimString.string) : option Cell :=
  let t := str_trim s in
  let len := PrimString.length t in
  if url_ok t then Some (CHyperlink t t)
  else if PrimInt63.eqb len 0 then None
  else if negb (PrimInt63.eqb
                  (char_to_int (PrimString.get t (PrimInt63.sub len 1))) 62)
  then None
  else
    match last_lt t (PrimInt63.sub len 1) (S (Z.to_nat (Uint63.to_Z len))) with
    | None => None
    | Some j =>
      let u := PrimString.sub t (PrimInt63.add j 1)
                 (PrimInt63.sub (PrimInt63.sub len j) 2) in
      let d := str_trim (PrimString.sub t 0 j) in
      if negb (url_ok u) then None
      else if PrimInt63.eqb (PrimString.length d) 0
      then Some (CHyperlink u u)
      else Some (CHyperlink d u)
    end.

Theorem link_of_text_bare :
  link_of_text " https://example.com/a?b=1 "
  = Some (CHyperlink "https://example.com/a?b=1" "https://example.com/a?b=1").
Proof. vm_compute. reflexivity. Qed.

Theorem link_of_text_labelled :
  link_of_text "Docs  <HTTPS://example.com/x>"
  = Some (CHyperlink "Docs" "HTTPS://example.com/x")
  /\ link_of_text "<mailto:a@b.org>"
     = Some (CHyperlink "mailto:a@b.org" "mailto:a@b.org").
Proof. vm_compute. split; reflexivity. Qed.

Theorem link_of_text_refused :
  link_of_text "javascript:alert(1)" = None
  /\ link_of_text "https://" = None
  /\ link_of_text "see https://example.com" = None
  /\ link_of_text "x <https://a b>" = None
  /\ link_of_text "x <ftp://a>" = None.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* The cell that non-formula, non-blank text commits as: an integer,
   a float, a YYYY-MM-DD date, a boolean, a link, or otherwise the text
   itself.  CSV import classifies its fields the same way. *)
Definition plain_cell (s : PrimString.string) : Cell :=
  match parse_int_literal s with
  | Some v => CLit v
  | None =>
    match parse_float_literal s with
    | Some f => CFloat f
    | None =>
      match parse_date_literal s with
      | Some d => CDate d
      | None =>
        match parse_bool_literal s with
        | Some b => CBool b
        | None =>
          match link_of_text s with
          | Some c => c
          | None => CStr s
          end
        end
      end
    end
  end.

(* True when typing [s] as plain text gives back the text cell [CStr s]:
   it is not blank, is not a formula, and reads as no other literal. *)
Definition plain_text_ok (s : PrimString.string) : bool :=
  andb (negb (all_whitespace s))
       (andb (negb (starts_with_eq s))
             (match plain_cell s with
              | CStr _ => true
              | _ => false
              end)).

