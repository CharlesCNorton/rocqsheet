(* Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License. *)
(* Loop-state record, demo content, the cell printer, and the pure
   helpers (cell_display, select_cell, update_fbar, snapshots for undo)
   that every higher-level module in the runtime builds on. *)

From Corelib Require Import PrimString PrimInt63.
From Stdlib Require Import List BinInt.
From Stdlib.Numbers.Cyclic.Int63 Require Import Uint63.
From Crane Require Extraction.
From Crane Require Import Mapping.NatIntStd Mapping.ZInt.
From Crane Require Import Monads.ITree.
From Rocqsheet Require Import Rocqsheet.
From Rocqsheet Require Import Parser.
From Rocqsheet Require Import ImGuiE.
From Rocqsheet Require Import Formatting.
From Rocqsheet Require Import NumberFormat.
From Rocqsheet Require Import Charts.
From Rocqsheet Require Import Merges.
From Rocqsheet Require Import Validation.
From Rocqsheet Require Import Comments.
From Rocqsheet Require Import Filter.
From Rocqsheet Require Import Conditional.
Import ListNotations.
Import Rocqsheet.

Open Scope itree_scope.
Open Scope int63_scope.
Local Open Scope pstring_scope.

(* Encode the [Align] enum as a Z so the imgui FFI can carry it as a
   single primitive. *)
Definition align_to_z (a : Align) : Z :=
  match a with
  | AlignLeft   => 0%Z
  | AlignCenter => 1%Z
  | AlignRight  => 2%Z
  end.

(* Coercions used by the rendering layer. *)
Axiom int_of_nat : nat -> int.
Crane Extract Inlined Constant int_of_nat =>
  "static_cast<int64_t>(%a0)".

Axiom string_of_z : Z -> PrimString.string.
Crane Extract Inlined Constant string_of_z =>
  "std::to_string(%a0)".

(* Column-header label generation: A..Z then AA..IZ. *)
Definition letters : list PrimString.string :=
  ["A"; "B"; "C"; "D"; "E"; "F"; "G"; "H"; "I"; "J"; "K"; "L"; "M";
   "N"; "O"; "P"; "Q"; "R"; "S"; "T"; "U"; "V"; "W"; "X"; "Y"; "Z"].

Definition letter_at (n : nat) : PrimString.string :=
  nth n letters "?".

Definition col_label_nat (n : nat) : PrimString.string :=
  if Nat.ltb n 26 then letter_at n
  else PrimString.cat (letter_at (Nat.pred (Nat.div n 26)))
                     (letter_at (Nat.modulo n 26)).

Definition col_label_int (n : int) : PrimString.string :=
  col_label_nat (nat_of_int n).

(* Row and column accessors for [CellRef] computed via [cell_index]. *)
Definition cell_col_of (r : CellRef) : int :=
  PrimInt63.mod (cell_index r) NUM_COLS.

Definition cell_row_of (r : CellRef) : int :=
  PrimInt63.div (cell_index r) NUM_COLS.

Definition cell_label (r : CellRef) : PrimString.string :=
  PrimString.cat (col_label_int (cell_col_of r))
                 (string_of_z (Z.add (Uint63.to_Z (cell_row_of r)) 1)).

(* ----- Comment text ----------------------------------------------- *)

Definition two_digits (n : Z) : PrimString.string :=
  if Z.ltb n 10 then PrimString.cat "0" (string_of_z n) else string_of_z n.

(* A time in seconds since 1970-01-01 UTC as YYYY-MM-DD HH:MM UTC. *)
Definition time_text (t : Z) : PrimString.string :=
  PrimString.cat (date_to_string (Z.div t 86400))
    (PrimString.cat " "
      (PrimString.cat (two_digits (Z.div (Z.modulo t 86400) 3600))
        (PrimString.cat ":"
          (PrimString.cat (two_digits (Z.div (Z.modulo t 3600) 60)) " UTC")))).

Definition comment_text (c : Comment) : PrimString.string :=
  let '(au, tm, tx) := c in
  PrimString.cat au (PrimString.cat ", " (PrimString.cat (time_text tm)
                                           (PrimString.cat ": " tx))).

(* A thread, one comment to a line, oldest first. *)
Fixpoint thread_text (cs : list Comment) : PrimString.string :=
  match cs with
  | nil => ""
  | c :: nil => comment_text c
  | c :: rest =>
    PrimString.cat (comment_text c) (PrimString.cat newline_str (thread_text rest))
  end.

(* Demo state: arithmetic, IF, comparison, and error branches. *)
Definition put_lit (s : Sheet) (c r : nat) (v : Z) : Sheet :=
  set_cell s (mkRef (int_of_nat c) (int_of_nat r)) (CLit v).

Definition put_form (s : Sheet) (c r : nat) (e : Expr) : Sheet :=
  set_cell s (mkRef (int_of_nat c) (int_of_nat r)) (CForm e).

Definition put_cell (s : Sheet) (c r : nat) (cell : Cell) : Sheet :=
  set_cell s (mkRef (int_of_nat c) (int_of_nat r)) cell.

Definition ref_at (c r : nat) : CellRef :=
  mkRef (int_of_nat c) (int_of_nat r).

Definition demo_sheet : Sheet :=
  let s := new_sheet in
  let s := put_lit s 0 0 2%Z in
  let s := put_lit s 1 0 3%Z in
  let s := put_form s 2 0
             (EAdd (ERef (ref_at 0 0)) (ERef (ref_at 1 0))) in
  let s := put_form s 3 0
             (EMul (EAdd (ERef (ref_at 0 0)) (ERef (ref_at 1 0)))
                   (EInt 7%Z)) in
  let s := put_lit s 0 2 12%Z in
  let s := put_lit s 1 2 5%Z in
  let s := put_form s 2 2
             (EMul (ERef (ref_at 0 2)) (ERef (ref_at 1 2))) in
  let s := put_form s 3 2
             (EDiv (ERef (ref_at 0 2)) (ERef (ref_at 1 2))) in
  let s := put_lit s 0 4 100%Z in
  let s := put_lit s 1 4 50%Z in
  let s := put_form s 2 4
             (ESub (ERef (ref_at 0 4)) (ERef (ref_at 1 4))) in
  let s := put_lit s 0 6 7%Z in
  let s := put_lit s 1 6 3%Z in
  let s := put_form s 2 6
             (EIf (EGt (ERef (ref_at 0 6)) (ERef (ref_at 1 6)))
                  (ERef (ref_at 0 6)) (ERef (ref_at 1 6))) in
  let s := put_form s 3 6
             (EEq (ERef (ref_at 0 6)) (ERef (ref_at 1 6))) in
  let s := put_lit s 0 8 10%Z in
  let s := put_form s 2 8
             (EIf (ELt (ERef (ref_at 0 8)) (EInt 5%Z))
                  (EMul (ERef (ref_at 0 8)) (EInt 2%Z))
                  (ESub (ERef (ref_at 0 8)) (EInt 5%Z))) in
  let s := put_lit s 0 10 8%Z in
  let s := put_form s 2 10
             (EDiv (ERef (ref_at 0 10)) (EInt 0%Z)) in
  let s := put_form s 0 12 (ERef (ref_at 0 12)) in
  let s := put_form s 1 12 (ERef (ref_at 0 12)) in

  let s := put_lit s 0 15 4%Z in
  let s := put_lit s 1 15 7%Z in
  let s := put_lit s 2 15 12%Z in
  let s := put_lit s 3 15 9%Z in
  let s := put_form s 4 15 (ESum (ref_at 0 15) (ref_at 3 15)) in
  let s := put_form s 5 15 (EAvg (ref_at 0 15) (ref_at 3 15)) in
  let s := put_lit s 0 16 2%Z in
  let s := put_lit s 1 16 8%Z in
  let s := put_lit s 2 16 5%Z in
  let s := put_lit s 3 16 11%Z in
  let s := put_form s 4 16 (ESum (ref_at 0 16) (ref_at 3 16)) in
  let s := put_lit s 0 17 3%Z in
  let s := put_lit s 1 17 6%Z in
  let s := put_lit s 2 17 9%Z in
  let s := put_lit s 3 17 14%Z in
  let s := put_form s 4 17 (ESum (ref_at 0 17) (ref_at 3 17)) in
  let s := put_lit s 0 18 10%Z in
  let s := put_lit s 1 18 3%Z in
  let s := put_lit s 2 18 8%Z in
  let s := put_lit s 3 18 7%Z in
  let s := put_form s 4 18 (ESum (ref_at 0 18) (ref_at 3 18)) in
  let s := put_form s 0 19 (ESum (ref_at 0 15) (ref_at 0 18)) in
  let s := put_form s 1 19 (ESum (ref_at 1 15) (ref_at 1 18)) in
  let s := put_form s 2 19 (ESum (ref_at 2 15) (ref_at 2 18)) in
  let s := put_form s 3 19 (ESum (ref_at 3 15) (ref_at 3 18)) in
  let s := put_form s 4 19 (ESum (ref_at 0 15) (ref_at 3 18)) in
  let s := put_form s 6 19 (ECount (ref_at 0 15) (ref_at 3 18)) in

  let s := put_form s 0 21
             (EIfErr (EDiv (ERef (ref_at 0 10)) (EInt 0%Z))
                     (EInt (-1)%Z)) in

  let s := put_cell s 0 23
             (CFloat (PrimFloat.of_uint63 2%uint63)) in
  let s := put_cell s 1 23
             (CFloat (PrimFloat.of_uint63 3%uint63)) in
  let s := put_form s 2 23
             (EFAdd (ERef (ref_at 0 23)) (ERef (ref_at 1 23))) in
  let s := put_form s 3 23
             (EFMul (ERef (ref_at 0 23)) (ERef (ref_at 1 23))) in
  let s := put_form s 4 23
             (EFDiv (ERef (ref_at 1 23)) (ERef (ref_at 0 23))) in

  let s := put_cell s 0 25 (CStr "Rocq"%pstring) in
  let s := put_cell s 1 25 (CStr "sheet"%pstring) in
  let s := put_form s 2 25
             (EConcat (ERef (ref_at 0 25)) (ERef (ref_at 1 25))) in
  let s := put_form s 3 25
             (ELen (ERef (ref_at 2 25))) in
  let s := put_form s 4 25
             (ESubstr (ERef (ref_at 2 25)) (EInt 0%Z) (EInt 4%Z)) in

  let s := put_cell s 0 27 (CBool true) in
  let s := put_cell s 1 27 (CBool false) in
  let s := put_form s 2 27
             (EBAnd (ERef (ref_at 0 27)) (ERef (ref_at 1 27))) in
  let s := put_form s 3 27
             (EBOr (ERef (ref_at 0 27)) (ERef (ref_at 1 27))) in
  let s := put_form s 4 27
             (EBNot (ERef (ref_at 0 27))) in

  let s := put_form s 0 29
             (EMin (ref_at 0 0) (ref_at 1 0)) in
  let s := put_form s 1 29
             (EMax (ref_at 0 0) (ref_at 1 0)) in

  let s := put_form s 0 31
             (EMod (EInt 17%Z) (EInt 5%Z)) in
  let s := put_form s 1 31
             (EPow (EInt 2%Z) (EInt 10%Z)) in

  (* Date demo: a CDate literal, a shifted month, and the gap in
     whole days — the formula cells render as dates via the NFDate
     entries in demo_formats. *)
  let s := put_cell s 0 33 (CDate 20608%Z) in
  let s := put_form s 1 33
             (EEdateF (ERef (ref_at 0 33)) (EInt 1%Z)) in
  let s := put_form s 2 33
             (EDatedif (ERef (ref_at 0 33)) (ERef (ref_at 1 33))
                       (EInt 0%Z)) in
  s.

(* ----- Printer (Cell -> source text) ------------------------------ *)
(* [show_cell] prints the text that, typed into the cell, commits back
   to the same cell; the formula bar shows it and the save file stores
   it.  Formulas print with the parentheses the grammar needs and no
   others. *)

Definition paren (b : bool) (t : PrimString.string) : PrimString.string :=
  if b then PrimString.cat "(" (PrimString.cat t ")") else t.

(* A reference as text; one outside the grid prints as #REF!. *)
Definition ref_label (r : CellRef) : PrimString.string :=
  if valid_ref r then cell_label r else "#REF!".

Definition range_label (tl br : CellRef) : PrimString.string :=
  PrimString.cat (ref_label tl) (PrimString.cat ":" (ref_label br)).

(* An integer literal.  A negative one prints with a leading minus;
   INT64_MIN, whose magnitude does not fit, prints as a difference. *)
Definition show_int (n : Z) : PrimString.string :=
  if Z.ltb n (-9223372036854775807)%Z
  then "(-9223372036854775807-1)"
  else string_of_z n.

(* Double every quote character of [s]. *)
Fixpoint dq_escape_aux (s : PrimString.string) (len i : int)
    (acc : PrimString.string) (fuel : nat) : PrimString.string :=
  match fuel with
  | O => acc
  | S fuel' =>
    if PrimInt63.leb len i then acc
    else
      let piece := PrimString.sub s i 1 in
      let acc' :=
        if PrimInt63.eqb (PrimString.get s i) 34
        then PrimString.cat acc (PrimString.cat piece piece)
        else PrimString.cat acc piece in
      dq_escape_aux s len (PrimInt63.add i 1) acc' fuel'
  end.

(* A string literal: quoted, with each quote inside doubled. *)
Definition str_literal (s : PrimString.string) : PrimString.string :=
  PrimString.cat dquote_str
    (PrimString.cat (dq_escape_aux s (PrimString.length s) 0 "" STR_FUEL)
                    dquote_str).

Theorem str_literal_doubles_quotes :
  str_literal (PrimString.cat "a" (PrimString.cat dquote_str "b"))
  = PrimString.cat dquote_str
      (PrimString.cat "a"
        (PrimString.cat dquote_str
          (PrimString.cat dquote_str (PrimString.cat "b" dquote_str)))).
Proof. vm_compute. reflexivity. Qed.

Definition is_int_zero (e : Expr) : bool :=
  match e with EInt z => Z.eqb z 0%Z | _ => false end.

Definition tvm_name (k : Z) : PrimString.string :=
  if Z.eqb k 0%Z then "PV(" else if Z.eqb k 1%Z then "FV(" else "PMT(".

(* The fourth and fifth arguments of PV, FV or PMT, printed [ds] and
   [es], as they print after the third: only those up to the last that
   is not 0 ([dz] and [ez] say which are 0). *)
Definition tvm_tail (dz ez : bool) (ds es : PrimString.string)
  : PrimString.string :=
  if ez then (if dz then "" else PrimString.cat "," ds)
  else PrimString.cat "," (PrimString.cat ds (PrimString.cat "," es)).

(* Precedence levels of the formula grammar: 0 is a comparison (the
   top of a formula or of an argument), 1 a sum, 2 a product, 3 a
   factor.  A binary operator prints its left operand at its own level
   and its right operand one level up, matching the grammar's
   left-associative chains. *)
Fixpoint show_expr_at (lvl : nat) (e : Expr) : PrimString.string :=
  match e with
  | EInt n => show_int n
  | ERef r => ref_label r
  | EFloat f => float_to_literal f
  | EStr sv => str_literal sv
  | EBool b => if b then "TRUE" else "FALSE"
  | ENot (EEq a b) =>
    paren (Nat.ltb 0 lvl)
      (PrimString.cat (show_expr_at 1 a)
        (PrimString.cat "<>" (show_expr_at 1 b)))
  | ENot a => PrimString.cat "NOT(" (PrimString.cat (show_expr_at 0 a) ")")
  | EEq a b =>
    paren (Nat.ltb 0 lvl)
      (PrimString.cat (show_expr_at 1 a)
        (PrimString.cat "=" (show_expr_at 1 b)))
  | ELt a b =>
    paren (Nat.ltb 0 lvl)
      (PrimString.cat (show_expr_at 1 a)
        (PrimString.cat "<" (show_expr_at 1 b)))
  | EGt a b =>
    paren (Nat.ltb 0 lvl)
      (PrimString.cat (show_expr_at 1 a)
        (PrimString.cat ">" (show_expr_at 1 b)))
  | EAdd a b =>
    paren (Nat.ltb 1 lvl)
      (PrimString.cat (show_expr_at 1 a)
        (PrimString.cat "+" (show_expr_at 2 b)))
  | ESub (EInt 0%Z) b =>
    (* The parser's reading of a unary minus. *)
    PrimString.cat "-" (show_expr_at 3 b)
  | ESub a b =>
    paren (Nat.ltb 1 lvl)
      (PrimString.cat (show_expr_at 1 a)
        (PrimString.cat "-" (show_expr_at 2 b)))
  | EMul a b =>
    paren (Nat.ltb 2 lvl)
      (PrimString.cat (show_expr_at 2 a)
        (PrimString.cat "*" (show_expr_at 3 b)))
  | EDiv a b =>
    paren (Nat.ltb 2 lvl)
      (PrimString.cat (show_expr_at 2 a)
        (PrimString.cat "/" (show_expr_at 3 b)))
  | EMod a b =>
    paren (Nat.ltb 2 lvl)
      (PrimString.cat (show_expr_at 2 a)
        (PrimString.cat "%" (show_expr_at 3 b)))
  | EPow a b =>
    paren (Nat.ltb 2 lvl)
      (PrimString.cat (show_expr_at 2 a)
        (PrimString.cat "^" (show_expr_at 3 b)))
  | EIf c t f =>
    PrimString.cat "IF("
      (PrimString.cat (show_expr_at 0 c)
        (PrimString.cat ","
          (PrimString.cat (show_expr_at 0 t)
            (PrimString.cat ","
              (PrimString.cat (show_expr_at 0 f) ")")))))
  | EAnd a b =>
    PrimString.cat "AND("
      (PrimString.cat (show_expr_at 0 a)
        (PrimString.cat "," (PrimString.cat (show_expr_at 0 b) ")")))
  | EOr a b =>
    PrimString.cat "OR("
      (PrimString.cat (show_expr_at 0 a)
        (PrimString.cat "," (PrimString.cat (show_expr_at 0 b) ")")))
  | ESum tl br =>
    PrimString.cat "SUM(" (PrimString.cat (range_label tl br) ")")
  | EAvg tl br =>
    PrimString.cat "AVG(" (PrimString.cat (range_label tl br) ")")
  | ECount tl br =>
    (* The rectangle-cardinality constructor is spelled
       RANGE_SIZE at the surface; COUNT is the numeric counter. *)
    PrimString.cat "RANGE_SIZE(" (PrimString.cat (range_label tl br) ")")
  | ECountN tl br =>
    PrimString.cat "COUNT(" (PrimString.cat (range_label tl br) ")")
  | ECountA tl br =>
    PrimString.cat "COUNTA(" (PrimString.cat (range_label tl br) ")")
  | ESumIf tl br op lit sumtl =>
    PrimString.cat "SUMIF("
      (PrimString.cat (range_label tl br)
        (PrimString.cat ","
          (PrimString.cat (show_cmp op)
            (PrimString.cat (string_of_z lit)
              (PrimString.cat ","
                (PrimString.cat (ref_label sumtl) ")"))))))
  | ECountIf tl br op lit =>
    PrimString.cat "COUNTIF("
      (PrimString.cat (range_label tl br)
        (PrimString.cat ","
          (PrimString.cat (show_cmp op)
            (PrimString.cat (string_of_z lit) ")"))))
  | EAvgIf tl br op lit sumtl =>
    PrimString.cat "AVERAGEIF("
      (PrimString.cat (range_label tl br)
        (PrimString.cat ","
          (PrimString.cat (show_cmp op)
            (PrimString.cat (string_of_z lit)
              (PrimString.cat ","
                (PrimString.cat (ref_label sumtl) ")"))))))
  | EVarSamp tl br =>
    PrimString.cat "VAR(" (PrimString.cat (range_label tl br) ")")
  | EVarPop tl br =>
    PrimString.cat "VARP(" (PrimString.cat (range_label tl br) ")")
  | EStdevSamp tl br =>
    PrimString.cat "STDEV(" (PrimString.cat (range_label tl br) ")")
  | EStdevPop tl br =>
    PrimString.cat "STDEVP(" (PrimString.cat (range_label tl br) ")")
  | EIfErr a fb =>
    PrimString.cat "IFERROR("
      (PrimString.cat (show_expr_at 0 a)
        (PrimString.cat "," (PrimString.cat (show_expr_at 0 fb) ")")))
  | EFAdd a b =>
    PrimString.cat "FADD("
      (PrimString.cat (show_expr_at 0 a)
        (PrimString.cat "," (PrimString.cat (show_expr_at 0 b) ")")))
  | EFSub a b =>
    PrimString.cat "FSUB("
      (PrimString.cat (show_expr_at 0 a)
        (PrimString.cat "," (PrimString.cat (show_expr_at 0 b) ")")))
  | EFMul a b =>
    PrimString.cat "FMUL("
      (PrimString.cat (show_expr_at 0 a)
        (PrimString.cat "," (PrimString.cat (show_expr_at 0 b) ")")))
  | EFDiv a b =>
    PrimString.cat "FDIV("
      (PrimString.cat (show_expr_at 0 a)
        (PrimString.cat "," (PrimString.cat (show_expr_at 0 b) ")")))
  | EConcat a b =>
    PrimString.cat "CONCAT("
      (PrimString.cat (show_expr_at 0 a)
        (PrimString.cat "," (PrimString.cat (show_expr_at 0 b) ")")))
  | ELen a =>
    PrimString.cat "LEN(" (PrimString.cat (show_expr_at 0 a) ")")
  | ESubstr a b c =>
    PrimString.cat "SUBSTR("
      (PrimString.cat (show_expr_at 0 a)
        (PrimString.cat ","
          (PrimString.cat (show_expr_at 0 b)
            (PrimString.cat ","
              (PrimString.cat (show_expr_at 0 c) ")")))))
  | EBNot a =>
    PrimString.cat "BNOT(" (PrimString.cat (show_expr_at 0 a) ")")
  | EBAnd a b =>
    PrimString.cat "BAND("
      (PrimString.cat (show_expr_at 0 a)
        (PrimString.cat "," (PrimString.cat (show_expr_at 0 b) ")")))
  | EBOr a b =>
    PrimString.cat "BOR("
      (PrimString.cat (show_expr_at 0 a)
        (PrimString.cat "," (PrimString.cat (show_expr_at 0 b) ")")))
  | EUpper a =>
    PrimString.cat "UPPER(" (PrimString.cat (show_expr_at 0 a) ")")
  | ELower a =>
    PrimString.cat "LOWER(" (PrimString.cat (show_expr_at 0 a) ")")
  | ETrim a =>
    PrimString.cat "TRIM(" (PrimString.cat (show_expr_at 0 a) ")")
  | EFind a b =>
    PrimString.cat "FIND("
      (PrimString.cat (show_expr_at 0 a)
        (PrimString.cat "," (PrimString.cat (show_expr_at 0 b) ")")))
  | EReplaceS a b c d =>
    PrimString.cat "REPLACE("
      (PrimString.cat (show_expr_at 0 a)
        (PrimString.cat ","
          (PrimString.cat (show_expr_at 0 b)
            (PrimString.cat ","
              (PrimString.cat (show_expr_at 0 c)
                (PrimString.cat ","
                  (PrimString.cat (show_expr_at 0 d) ")")))))))
  | EMedian tl br =>
    PrimString.cat "MEDIAN(" (PrimString.cat (range_label tl br) ")")
  | EModeV tl br =>
    PrimString.cat "MODE(" (PrimString.cat (range_label tl br) ")")
  | ERank x tl br =>
    PrimString.cat "RANK("
      (PrimString.cat (show_expr_at 0 x)
        (PrimString.cat "," (PrimString.cat (range_label tl br) ")")))
  | EPercentile x tl br =>
    PrimString.cat "PERCENTILE("
      (PrimString.cat (range_label tl br)
        (PrimString.cat "," (PrimString.cat (show_expr_at 0 x) ")")))
  | ENpvZ x tl br =>
    PrimString.cat "NPV("
      (PrimString.cat (show_expr_at 0 x)
        (PrimString.cat "," (PrimString.cat (range_label tl br) ")")))
  | EVLookup x tl br i =>
    PrimString.cat "VLOOKUP("
      (PrimString.cat (show_expr_at 0 x)
        (PrimString.cat ","
          (PrimString.cat (range_label tl br)
            (PrimString.cat ","
              (PrimString.cat (show_expr_at 0 i) ")")))))
  | EHLookup x tl br i =>
    PrimString.cat "HLOOKUP("
      (PrimString.cat (show_expr_at 0 x)
        (PrimString.cat ","
          (PrimString.cat (range_label tl br)
            (PrimString.cat ","
              (PrimString.cat (show_expr_at 0 i) ")")))))
  | EMatchV x tl br =>
    PrimString.cat "MATCH("
      (PrimString.cat (show_expr_at 0 x)
        (PrimString.cat "," (PrimString.cat (range_label tl br) ")")))
  | EIndex tl br a b =>
    PrimString.cat "INDEX("
      (PrimString.cat (range_label tl br)
        (PrimString.cat ","
          (PrimString.cat (show_expr_at 0 a)
            (PrimString.cat ","
              (PrimString.cat (show_expr_at 0 b) ")")))))
  | EDate3 a b c =>
    PrimString.cat "DATE("
      (PrimString.cat (show_expr_at 0 a)
        (PrimString.cat ","
          (PrimString.cat (show_expr_at 0 b)
            (PrimString.cat ","
              (PrimString.cat (show_expr_at 0 c) ")")))))
  | EWeekdayF a =>
    PrimString.cat "WEEKDAY(" (PrimString.cat (show_expr_at 0 a) ")")
  | EEdateF a b =>
    PrimString.cat "EDATE("
      (PrimString.cat (show_expr_at 0 a)
        (PrimString.cat "," (PrimString.cat (show_expr_at 0 b) ")")))
  | EEomonthF a b =>
    PrimString.cat "EOMONTH("
      (PrimString.cat (show_expr_at 0 a)
        (PrimString.cat "," (PrimString.cat (show_expr_at 0 b) ")")))
  | EDatedif a b c =>
    PrimString.cat "DATEDIF("
      (PrimString.cat (show_expr_at 0 a)
        (PrimString.cat ","
          (PrimString.cat (show_expr_at 0 b)
            (PrimString.cat ","
              (PrimString.cat (show_expr_at 0 c) ")")))))
  | EVLookupA x tl br i =>
    PrimString.cat "VLOOKUP("
      (PrimString.cat (show_expr_at 0 x)
        (PrimString.cat ","
          (PrimString.cat (range_label tl br)
            (PrimString.cat ","
              (PrimString.cat (show_expr_at 0 i) ",1)")))))
  | EHLookupA x tl br i =>
    PrimString.cat "HLOOKUP("
      (PrimString.cat (show_expr_at 0 x)
        (PrimString.cat ","
          (PrimString.cat (range_label tl br)
            (PrimString.cat ","
              (PrimString.cat (show_expr_at 0 i) ",1)")))))
  | EMatchA x tl br =>
    PrimString.cat "MATCH("
      (PrimString.cat (show_expr_at 0 x)
        (PrimString.cat "," (PrimString.cat (range_label tl br) ",1)")))
  | ETodayF => "TODAY()"
  | ENowF => "NOW()"
  | ERand => "RAND()"
  (* The baked draw is randomness, not source: re-committing the
     rendered text re-rolls it from the workbook seed. *)
  | ERandK _ lo hi =>
    PrimString.cat "RANDBETWEEN("
      (PrimString.cat (show_expr_at 0 lo)
        (PrimString.cat "," (PrimString.cat (show_expr_at 0 hi) ")")))
  | EToInt a =>
    PrimString.cat "TO_INT(" (PrimString.cat (show_expr_at 0 a) ")")
  | EToFloat a =>
    PrimString.cat "TO_FLOAT(" (PrimString.cat (show_expr_at 0 a) ")")
  | EToStr a =>
    PrimString.cat "TO_STR(" (PrimString.cat (show_expr_at 0 a) ")")
  | EToBool a =>
    PrimString.cat "TO_BOOL(" (PrimString.cat (show_expr_at 0 a) ")")
  | EToDate a =>
    PrimString.cat "TO_DATE(" (PrimString.cat (show_expr_at 0 a) ")")
  | ETvm k a b c d e =>
    (* The fourth and fifth arguments print only when they are not 0. *)
    PrimString.cat (tvm_name k)
      (PrimString.cat (show_expr_at 0 a)
        (PrimString.cat ","
          (PrimString.cat (show_expr_at 0 b)
            (PrimString.cat ","
              (PrimString.cat (show_expr_at 0 c)
                (PrimString.cat
                   (tvm_tail (is_int_zero d) (is_int_zero e)
                      (show_expr_at 0 d) (show_expr_at 0 e))
                   ")"))))))
  | EIrr g tl br =>
    PrimString.cat "IRR("
      (PrimString.cat (range_label tl br)
        (PrimString.cat "," (PrimString.cat (show_expr_at 0 g) ")")))
  | EMin tl br =>
    PrimString.cat "MIN(" (PrimString.cat (range_label tl br) ")")
  | EMax tl br =>
    PrimString.cat "MAX(" (PrimString.cat (range_label tl br) ")")
  end.

Definition show_expr (e : Expr) : PrimString.string := show_expr_at 0 e.

(* A text cell's source: the text when typing it back gives the same
   text cell, otherwise a string-literal formula. *)
Definition show_text (sv : PrimString.string) : PrimString.string :=
  if plain_text_ok sv then sv else PrimString.cat "=" (str_literal sv).

(* How a link is typed: the URL alone when it shows itself, otherwise
   the label and then the URL in angle brackets. *)
Definition link_text (d u : PrimString.string) : PrimString.string :=
  if str_eqb d u then u
  else PrimString.cat d (PrimString.cat " <" (PrimString.cat u ">")).

(* Whether typing [txt] commits the link showing [d] and opening [u]. *)
Definition link_text_ok (txt d u : PrimString.string) : bool :=
  andb (negb (starts_with_eq txt))
       (match plain_cell txt with
        | CHyperlink d' u' => andb (str_eqb d d') (str_eqb u u')
        | _ => false
        end).

(* A link's source, or its label as text for a link no typed text
   makes, such as one whose label starts with '='. *)
Definition show_link (d u : PrimString.string) : PrimString.string :=
  if link_text_ok (link_text d u) d u then link_text d u else show_text d.

Definition show_cell (c : Cell) : PrimString.string :=
  match c with
  | CEmpty   => ""
  | CLit n   => string_of_z n
  | CFloat f => float_to_literal f
  | CStr sv  => show_text sv
  | CBool b  => if b then "TRUE" else "FALSE"
  | CForm e  => PrimString.cat "=" (show_expr e)
  | CDate d  => date_to_string d
  | CHyperlink d u => show_link d u
  end.

(* ----- Undo snapshots ----------------------------------------- *)

(* Everything an edit can change on the active sheet, kept by undo and
   redo: the cells, the pending invalid entries, and the cell-attached
   formats, charts, merges, validation rules, column widths and named
   ranges that row and column edits move. *)
Record undo_entry : Type := mkUndo {
  ue_sheet        : Sheet;
  ue_edit_buf     : list (CellRef * PrimString.string);
  ue_parse_errs   : list CellRef;
  ue_formats      : FormatMap;
  ue_charts       : list Chart;
  ue_merges       : MergeList;
  ue_validation   : ValidationMap;
  ue_col_widths   : list (int * Z);
  ue_named_ranges : list (PrimString.string * CellRef);
  ue_comments     : CommentMap;
  ue_cond         : list CondRule;
  ue_desc         : PrimString.string
}.

(* ----- Loop state --------------------------------------------- *)

(* Assoc-list workbook keyed by int63. *)
Fixpoint assoc_int_lookup (xs : list (int * Sheet)) (k : int) : option Sheet :=
  match xs with
  | nil => None
  | (k', v) :: rest =>
    if PrimInt63.eqb k k' then Some v else assoc_int_lookup rest k
  end.

Fixpoint assoc_int_remove (xs : list (int * Sheet)) (k : int)
    : list (int * Sheet) :=
  match xs with
  | nil => nil
  | (k', v) :: rest =>
    if PrimInt63.eqb k k' then assoc_int_remove rest k
    else (k', v) :: assoc_int_remove rest k
  end.

Record loop_state : Type := mkLoop {
  ls_sheet        : Sheet;
  ls_selected     : option CellRef;
  ls_fbar_text    : PrimString.string;
  (* Pending invalid input on the active sheet: text whose commit was
     rejected (a formula that does not parse, or text a validation rule
     refuses).  The cell itself keeps its previous content; the text
     shows in the formula bar and the cell shows #PARSE until a commit
     succeeds. *)
  ls_edit_buf     : list (CellRef * PrimString.string);
  ls_parse_errs   : list CellRef;
  ls_undo         : list undo_entry;
  ls_redo         : list undo_entry;
  ls_formats      : FormatMap;
  ls_other_sheets : list (int * Sheet);
  ls_active       : int;
  ls_charts       : list Chart;
  ls_merges       : MergeList;
  ls_sheet_names  : list PrimString.string;
  (* Render mode: when [true], cell_display returns the raw formula
     text (with leading `=`) instead of the evaluated value.  Toggled
     by Ctrl+` (Excel convention). *)
  ls_show_formulas : bool;
  (* Zoom factor as a percentage.  100 = no scaling; +10 per Ctrl+=
     press, -10 per Ctrl+-, clamped to [50, 300].  Used by render
     to scale column widths. *)
  ls_zoom : Z;
  (* The Auto-Recalc preference.  Every frame evaluates the visible
     cells, so values are always current; the flag is kept for the
     View menu and the future dependency-graph recalculation. *)
  ls_auto_recalc : bool;
  (* Workbook randomness seed.  Commit-time [seed_formula] folds it
     with the cell index, so RAND / RANDBETWEEN draws reproduce bit
     for bit across save / load under the same seed. *)
  ls_seed : Z;
  (* Per-cell input validation rules, enforced by [commit_to]. *)
  ls_validation : ValidationMap;
  (* Per-column display width overrides in pixels (at 100% zoom);
     columns absent from the list use the 80px default. *)
  ls_col_widths : list (int * Z);
  (* Frozen pane counts as (columns, rows): the leading
     [fst] grid columns and [snd] grid rows stay pinned while the
     rest scrolls.  (0, 0) freezes only the built-in header row and
     row-number column. *)
  ls_freeze : int * int;
  (* Named ranges: surface names resolvable to cell refs at parse
     time. *)
  ls_named_ranges : list (PrimString.string * CellRef);
  (* The comment threads of the cells that have any. *)
  ls_comments : CommentMap;
  (* The conditional formatting rules of every sheet, each holding its
     sheet's index; the first rule a cell meets styles it. *)
  ls_cond : list CondRule;
  (* The column filters of the grid's view: rows whose cell in a
     filtered column shows a text its filter hides are not drawn.  A
     view setting, outside the undo history and the save file. *)
  ls_filters : ColumnFilters;
  (* The far corner of a range selection: [Some e] selects the
     rectangle between the active cell [ls_selected] and [e], and
     [None] the active cell alone.  Shift+click, a drag and
     Shift+arrows move the far corner; the active cell, which the
     formula bar shows and a commit writes, stays put. *)
  ls_sel_extent : option CellRef;
  (* True when the workbook has edits not yet written by a
     user-initiated save.  Set by every mutating commit, cleared by
     save / load.  Drives the 30-second autosave and the
     save-before-exit confirm. *)
  ls_dirty : bool;
  (* The document file: where Save writes, and the base of the
     autosave path. *)
  ls_path : PrimString.string;
  (* The protected sheets, by index.  On a protected sheet only the
     cells whose format is unlocked take new contents, and formats,
     merges, rows, columns, charts, comments, validation rules and
     column widths stay as they are.  Saved with the workbook. *)
  ls_protected : list int;
  (* What the last refused action has to tell the user, shown once in
     a notice; empty when there is nothing. *)
  ls_notice : PrimString.string;
  (* Revision of the active sheet's cells, advanced whenever they
     change or another sheet becomes active; caches of values computed
     from the sheet key on it. *)
  ls_rev : Z
}.

(* Column-width override helpers. *)
Fixpoint lookup_col_width (ws : list (int * Z)) (c : int) : option Z :=
  match ws with
  | nil => None
  | (c', w) :: rest =>
    if PrimInt63.eqb c c' then Some w else lookup_col_width rest c
  end.

Fixpoint remove_col_width (ws : list (int * Z)) (c : int)
  : list (int * Z) :=
  match ws with
  | nil => nil
  | (c', w) :: rest =>
    if PrimInt63.eqb c c' then remove_col_width rest c
    else (c', w) :: remove_col_width rest c
  end.

Definition put_col_width (ws : list (int * Z)) (c : int) (w : Z)
  : list (int * Z) :=
  (c, w) :: remove_col_width ws c.

(* Helpers for the [ls_sheet_names] list. *)
Fixpoint list_set_nth_string (xs : list PrimString.string) (n : nat)
                             (v : PrimString.string)
  : list PrimString.string :=
  match xs, n with
  | nil, _      => nil
  | _ :: ys, O  => v :: ys
  | y :: ys, S n' => y :: list_set_nth_string ys n' v
  end.

Fixpoint list_nth_string (xs : list PrimString.string) (n : nat)
                         (default : PrimString.string)
  : PrimString.string :=
  match xs, n with
  | nil, _ => default
  | y :: _, O => y
  | _ :: ys, S n' => list_nth_string ys n' default
  end.

Definition default_sheet_names : list PrimString.string :=
  ["Sheet 1"; "Sheet 2"; "Sheet 3"; "Sheet 4";
   "Sheet 5"; "Sheet 6"; "Sheet 7"; "Sheet 8";
   "Sheet 9"; "Sheet 10"; "Sheet 11"; "Sheet 12";
   "Sheet 13"; "Sheet 14"; "Sheet 15"; "Sheet 16"].

(* The name of sheet [idx]. *)
Definition sheet_name_at (ls : loop_state) (idx : int) : PrimString.string :=
  list_nth_string (ls_sheet_names ls) (nat_of_int idx) "".

Definition demo_formats : FormatMap :=
  [ (ref_at 2 0, mkFormat true 16711680%Z (* 0xFF0000 red *)
                          false AlignRight NFCurrency true)
  ; (ref_at 3 0, mkFormat true 16711680%Z false AlignRight (NFDecimal 2%Z) true)
  ; (ref_at 2 2, mkFormat false 32768%Z   (* 0x008000 green *)
                          true  AlignRight NFInteger true)
  ; (ref_at 3 2, mkFormat true 255%Z      (* 0x0000FF blue *)
                          true  AlignCenter NFPercent true)
  ; (ref_at 2 4, mkFormat false 8388736%Z (* 0x800080 purple *)
                          false AlignRight NFInteger true)
  (* The EDATE result on the date demo row renders as a calendar
     date rather than a bare epoch-day integer. *)
  ; (ref_at 1 33, mkFormat false 0%Z false AlignRight NFDate true) ].

Definition sales_sheet : Sheet :=
  let s := new_sheet in
  let s := put_lit s 0 0 100%Z in
  let s := put_lit s 1 0 7%Z in
  let s := put_form s 2 0
             (EMul (ERef (ref_at 0 0)) (ERef (ref_at 1 0))) in
  let s := put_lit s 0 1 250%Z in
  let s := put_lit s 1 1 12%Z in
  let s := put_form s 2 1
             (EMul (ERef (ref_at 0 1)) (ERef (ref_at 1 1))) in s.

Definition initial_other_sheets : list (int * Sheet) :=
  [(1%uint63, sales_sheet)].

Definition initial_charts : list Chart :=
  [ mkChart ChartLine    (ref_at 0 0) (ref_at 3 0) "" "" ""
  ; mkChart ChartBar     (ref_at 0 2) (ref_at 3 2) "" "" ""
  ; mkChart ChartScatter (ref_at 0 4) (ref_at 2 4) "" "" "" ].

(* Default workbook randomness seed; any fixed value works, the
   reproducibility contract only needs save / load to preserve it. *)
Definition default_seed : Z := 20608%Z.

(* The document a fresh session saves to. *)
Definition default_doc_path : PrimString.string := "rocqsheet.txt".

Definition initial_loop_state : loop_state :=
  {| ls_sheet := demo_sheet;
     ls_selected := None;
     ls_fbar_text := "";
     ls_edit_buf := nil;
     ls_parse_errs := nil;
     ls_undo := nil;
     ls_redo := nil;
     ls_formats := demo_formats;
     ls_other_sheets := initial_other_sheets;
     ls_active := 0%uint63;
     ls_charts := initial_charts;
     ls_merges := nil;
     ls_sheet_names := default_sheet_names;
     ls_show_formulas := false;
     ls_zoom := 100%Z;
     ls_auto_recalc := true;
     ls_seed := default_seed;
     ls_validation := nil;
     ls_col_widths := nil;
     ls_freeze := (0, 0);
     ls_named_ranges := nil;
     ls_comments := nil;
     ls_filters := nil;
     ls_sel_extent := None;
     ls_dirty := false;
     ls_path := default_doc_path;
     ls_protected := nil;
     ls_cond := nil;
     ls_notice := "";
     ls_rev := 0%Z |}.

(* ----- Edit-buffer / parse-error helpers -------------------- *)

Fixpoint lookup_edit (eb : list (CellRef * PrimString.string)) (r : CellRef)
  : option PrimString.string :=
  match eb with
  | nil => None
  | (r', s) :: rest =>
    if cellref_eqb r r' then Some s else lookup_edit rest r
  end.

Fixpoint remove_edit (eb : list (CellRef * PrimString.string)) (r : CellRef)
  : list (CellRef * PrimString.string) :=
  match eb with
  | nil => nil
  | (r', s) :: rest =>
    if cellref_eqb r r' then rest else (r', s) :: remove_edit rest r
  end.

Definition put_edit (eb : list (CellRef * PrimString.string))
    (r : CellRef) (s : PrimString.string)
  : list (CellRef * PrimString.string) :=
  (r, s) :: remove_edit eb r.

Fixpoint mem_ref (xs : list CellRef) (r : CellRef) : bool :=
  match xs with
  | nil => false
  | r' :: rest => if cellref_eqb r r' then true else mem_ref rest r
  end.

Fixpoint remove_ref (xs : list CellRef) (r : CellRef) : list CellRef :=
  match xs with
  | nil => nil
  | r' :: rest =>
    if cellref_eqb r r' then rest else r' :: remove_ref rest r
  end.

Definition add_ref (xs : list CellRef) (r : CellRef) : list CellRef :=
  if mem_ref xs r then xs else r :: xs.

(* ----- Cell display ----------------------------------------- *)

Definition err_marker : PrimString.string := "#ERR".
Definition parse_marker : PrimString.string := "#PARSE".
(* Distinguish fuel exhaustion from genuine evaluation errors. *)
Definition fuel_marker : PrimString.string := "#FUEL".

(* Display text and an is-error flag (errors render red). *)
Definition cell_display (s : Sheet) (ms : MergeList) (errs : list CellRef)
                        (fm : FormatMap) (r : CellRef)
  : PrimString.string * bool :=
  if mem_ref errs r then (parse_marker, true)
  else
    let resolved := resolve ms r in
    let nf := fmt_number (lookup_format fm resolved) in
    match get_cell s resolved with
    | CEmpty   => ("", false)
    | CLit n   => (format_z n nf, false)
    | CFloat f => (format_float f nf, false)
    | CStr str => (str, false)
    | CBool b  => ((if b then "TRUE" else "FALSE"), false)
    | CDate d  => (date_to_string d, false)
    | CHyperlink d _ => (d, false)
    | CForm e =>
      match eval_expr DEFAULT_FUEL (mark_visited empty_visited resolved) s e with
      | EVal v   => (format_z v nf, false)
      | EFVal f  => (format_float f nf, false)
      | EValS sv => (sv, false)
      | EValB b  => ((if b then "TRUE" else "FALSE"), false)
      | EErr     => (err_marker, true)
      | EFuel    => (fuel_marker, true)
      end
    end.

(* The URL of the link cell [r] shows, read through merges; empty when
   [r] shows no link, or shows #PARSE. *)
Definition cell_url (s : Sheet) (ms : MergeList) (errs : list CellRef)
                    (r : CellRef) : PrimString.string :=
  if mem_ref errs r then ""
  else
    match get_cell s (resolve ms r) with
    | CHyperlink _ u => u
    | _ => ""
    end.

(* The formula bar's text for a cell: pending invalid input when there
   is some, otherwise the cell's source. *)
Definition fbar_for_cell
    (eb : list (CellRef * PrimString.string)) (s : Sheet) (r : CellRef)
  : PrimString.string :=
  match lookup_edit eb r with
  | Some t => t
  | None => show_cell (get_cell s r)
  end.

(* ----- Pure event handlers --------------------------------- *)

(* Maximum undo-stack depth.  Every push trims the head to keep
   long-running sessions from accumulating unbounded snapshots on the
   heap. *)
Definition undo_max_depth : nat := 100.

Definition trim_undo (xs : list undo_entry) : list undo_entry :=
  firstn undo_max_depth xs.

(* The current state of everything undo restores, labelled [desc]. *)
Definition snapshot (ls : loop_state) (desc : PrimString.string)
    : undo_entry :=
  {| ue_sheet := ls_sheet ls;
     ue_edit_buf := ls_edit_buf ls;
     ue_parse_errs := ls_parse_errs ls;
     ue_formats := ls_formats ls;
     ue_charts := ls_charts ls;
     ue_merges := ls_merges ls;
     ue_validation := ls_validation ls;
     ue_col_widths := ls_col_widths ls;
     ue_named_ranges := ls_named_ranges ls;
     ue_comments := ls_comments ls;
     ue_cond := ls_cond ls;
     ue_desc := desc |}.

(* What text to show in the menu bar's "Undo" / "Redo" item: the
   description of the head entry, or the empty string when the stack
   is empty (the menu item also greys out in that case). *)
Definition next_undo_desc (ls : loop_state) : PrimString.string :=
  match ls_undo ls with
  | nil => ""
  | u :: _ => ue_desc u
  end.

Definition next_redo_desc (ls : loop_state) : PrimString.string :=
  match ls_redo ls with
  | nil => ""
  | u :: _ => ue_desc u
  end.

(* Selecting a cell collapses any range anchor: a plain click or
   arrow move is a single-cell selection. *)
Definition select_cell (ls : loop_state) (r : CellRef) : loop_state :=
  {| ls_sheet := ls_sheet ls;
     ls_selected := Some r;
     ls_fbar_text := fbar_for_cell (ls_edit_buf ls) (ls_sheet ls) r;
     ls_edit_buf := ls_edit_buf ls;
     ls_parse_errs := ls_parse_errs ls;
     ls_undo := ls_undo ls;
     ls_redo := ls_redo ls;
     ls_formats := ls_formats ls;
     ls_other_sheets := ls_other_sheets ls;
     ls_active := ls_active ls;
     ls_charts := ls_charts ls;
     ls_merges := ls_merges ls;
     ls_sheet_names := ls_sheet_names ls;
     ls_show_formulas := ls_show_formulas ls;
     ls_zoom := ls_zoom ls;
     ls_auto_recalc := ls_auto_recalc ls;
     ls_seed := ls_seed ls;
     ls_validation := ls_validation ls;
     ls_col_widths := ls_col_widths ls;
     ls_freeze := ls_freeze ls;
     ls_named_ranges := ls_named_ranges ls;
     ls_comments := ls_comments ls;
     ls_filters := ls_filters ls;
     ls_sel_extent := None;
     ls_dirty := ls_dirty ls;
     ls_path := ls_path ls;
     ls_protected := ls_protected ls;
     ls_cond := ls_cond ls;
     ls_notice := ls_notice ls;
     ls_rev := ls_rev ls |}.

(* ----- Range selection --------------------------------------------- *)

Definition int_min (a b : int) : int := if PrimInt63.leb a b then a else b.
Definition int_max (a b : int) : int := if PrimInt63.leb a b then b else a.

(* The rectangle with corners [a] and [b], as (top-left,
   bottom-right). *)
Definition rect_of (a b : CellRef) : CellRef * CellRef :=
  (mkRef (int_min (cell_col_of a) (cell_col_of b))
         (int_min (cell_row_of a) (cell_row_of b)),
   mkRef (int_max (cell_col_of a) (cell_col_of b))
         (int_max (cell_row_of a) (cell_row_of b))).

(* The selected rectangle as (top-left, bottom-right); [None] when no
   cell is selected. *)
Definition selection_rect (ls : loop_state) : option (CellRef * CellRef) :=
  match ls_selected ls with
  | None => None
  | Some a =>
    match ls_sel_extent ls with
    | Some e => Some (rect_of a e)
    | None => Some (a, a)
    end
  end.

Definition rect_contains (tl br r : CellRef) : bool :=
  andb (andb (PrimInt63.leb (cell_col_of tl) (cell_col_of r))
             (PrimInt63.leb (cell_col_of r) (cell_col_of br)))
       (andb (PrimInt63.leb (cell_row_of tl) (cell_row_of r))
             (PrimInt63.leb (cell_row_of r) (cell_row_of br))).

Definition in_selection (ls : loop_state) (r : CellRef) : bool :=
  match selection_rect ls with
  | None => false
  | Some (tl, br) => rect_contains tl br r
  end.

(* [ls] with the far corner of the selection set to [e]. *)
Definition with_extent (ls : loop_state) (e : option CellRef) : loop_state :=
  {| ls_sheet := ls_sheet ls;
     ls_selected := ls_selected ls;
     ls_fbar_text := ls_fbar_text ls;
     ls_edit_buf := ls_edit_buf ls;
     ls_parse_errs := ls_parse_errs ls;
     ls_undo := ls_undo ls;
     ls_redo := ls_redo ls;
     ls_formats := ls_formats ls;
     ls_other_sheets := ls_other_sheets ls;
     ls_active := ls_active ls;
     ls_charts := ls_charts ls;
     ls_merges := ls_merges ls;
     ls_sheet_names := ls_sheet_names ls;
     ls_show_formulas := ls_show_formulas ls;
     ls_zoom := ls_zoom ls;
     ls_auto_recalc := ls_auto_recalc ls;
     ls_seed := ls_seed ls;
     ls_validation := ls_validation ls;
     ls_col_widths := ls_col_widths ls;
     ls_freeze := ls_freeze ls;
     ls_named_ranges := ls_named_ranges ls;
     ls_comments := ls_comments ls;
     ls_filters := ls_filters ls;
     ls_sel_extent := e;
     ls_dirty := ls_dirty ls;
     ls_path := ls_path ls;
     ls_protected := ls_protected ls;
     ls_cond := ls_cond ls;
     ls_notice := ls_notice ls;
     ls_rev := ls_rev ls |}.

(* The selection grown or shrunk to reach [r]: the active cell stays
   and [r] becomes the far corner.  With no active cell, [r] is
   selected alone. *)
Definition extend_selection (ls : loop_state) (r : CellRef) : loop_state :=
  match ls_selected ls with
  | None => select_cell ls r
  | Some a => with_extent ls (if cellref_eqb a r then None else Some r)
  end.

Theorem extend_selection_rect_smoke :
  selection_rect
    (extend_selection (select_cell initial_loop_state (mkRef 3 1)) (mkRef 1 4))
  = Some (mkRef 1 1, mkRef 3 4).
Proof. vm_compute. reflexivity. Qed.

Theorem in_selection_smoke :
  let ls := extend_selection (select_cell initial_loop_state (mkRef 3 1))
                             (mkRef 1 4) in
  (in_selection ls (mkRef 2 3), in_selection ls (mkRef 0 3),
   in_selection ls (mkRef 2 5))
  = (true, false, false).
Proof. vm_compute. reflexivity. Qed.

(* The rectangle [tl:br] selected with its top-left corner as the
   active cell. *)
Definition select_rect (ls : loop_state) (tl br : CellRef) : loop_state :=
  extend_selection (select_cell ls tl) br.

(* Ctrl+Space, Shift+Space and Ctrl+Shift+Space: the active cell's
   column, its row, or the whole grid. *)
Definition select_column (ls : loop_state) : loop_state :=
  match ls_selected ls with
  | None => ls
  | Some a =>
    select_rect ls (mkRef (cell_col_of a) 0)
                   (mkRef (cell_col_of a) (PrimInt63.sub NUM_ROWS 1))
  end.

Definition select_row (ls : loop_state) : loop_state :=
  match ls_selected ls with
  | None => ls
  | Some a =>
    select_rect ls (mkRef 0 (cell_row_of a))
                   (mkRef (PrimInt63.sub NUM_COLS 1) (cell_row_of a))
  end.

Definition select_all (ls : loop_state) : loop_state :=
  select_rect ls (mkRef 0 0)
                 (mkRef (PrimInt63.sub NUM_COLS 1) (PrimInt63.sub NUM_ROWS 1)).

Theorem select_column_smoke :
  selection_rect (select_column (select_cell initial_loop_state (mkRef 2 5)))
  = Some (mkRef 2 0, mkRef 2 199).
Proof. vm_compute. reflexivity. Qed.

Theorem select_row_smoke :
  selection_rect (select_row (select_cell initial_loop_state (mkRef 2 5)))
  = Some (mkRef 0 5, mkRef 259 5).
Proof. vm_compute. reflexivity. Qed.

Theorem select_all_smoke :
  selection_rect (select_all (select_cell initial_loop_state (mkRef 2 5)))
  = Some (mkRef 0 0, mkRef 259 199).
Proof. vm_compute. reflexivity. Qed.

Theorem select_cell_collapses_selection_smoke :
  selection_rect
    (select_cell
       (extend_selection (select_cell initial_loop_state (mkRef 3 1))
                         (mkRef 1 4))
       (mkRef 5 5))
  = Some (mkRef 5 5, mkRef 5 5).
Proof. vm_compute. reflexivity. Qed.

(* Rename the active sheet.  Empty names are rejected; sheet
   names persist via the save format's N= directive, so a rename
   dirties the workbook. *)
Definition do_rename_sheet (ls : loop_state) (name : PrimString.string)
  : loop_state :=
  if PrimInt63.eqb (PrimString.length name) 0 then ls
  else
    {| ls_sheet := ls_sheet ls;
       ls_selected := ls_selected ls;
       ls_fbar_text := ls_fbar_text ls;
       ls_edit_buf := ls_edit_buf ls;
       ls_parse_errs := ls_parse_errs ls;
       ls_undo := ls_undo ls;
       ls_redo := ls_redo ls;
       ls_formats := ls_formats ls;
       ls_other_sheets := ls_other_sheets ls;
       ls_active := ls_active ls;
       ls_charts := ls_charts ls;
       ls_merges := ls_merges ls;
       ls_sheet_names := list_set_nth_string (ls_sheet_names ls)
                           (nat_of_int (ls_active ls)) name;
       ls_show_formulas := ls_show_formulas ls;
       ls_zoom := ls_zoom ls;
       ls_auto_recalc := ls_auto_recalc ls;
       ls_seed := ls_seed ls;
       ls_validation := ls_validation ls;
       ls_col_widths := ls_col_widths ls;
       ls_freeze := ls_freeze ls;
       ls_named_ranges := ls_named_ranges ls;
       ls_comments := ls_comments ls;
       ls_filters := ls_filters ls;
       ls_sel_extent := ls_sel_extent ls;
       ls_dirty := true;
       ls_path := ls_path ls;
       ls_protected := ls_protected ls;
       ls_cond := ls_cond ls;
       ls_notice := ls_notice ls;
       ls_rev := ls_rev ls |}.

(* Dirty-flag writer used by save (false), autosave recovery (true),
   and the discard-and-close path (false). *)
Definition set_dirty (ls : loop_state) (d : bool) : loop_state :=
  {| ls_sheet := ls_sheet ls;
     ls_selected := ls_selected ls;
     ls_fbar_text := ls_fbar_text ls;
     ls_edit_buf := ls_edit_buf ls;
     ls_parse_errs := ls_parse_errs ls;
     ls_undo := ls_undo ls;
     ls_redo := ls_redo ls;
     ls_formats := ls_formats ls;
     ls_other_sheets := ls_other_sheets ls;
     ls_active := ls_active ls;
     ls_charts := ls_charts ls;
     ls_merges := ls_merges ls;
     ls_sheet_names := ls_sheet_names ls;
     ls_show_formulas := ls_show_formulas ls;
     ls_zoom := ls_zoom ls;
     ls_auto_recalc := ls_auto_recalc ls;
     ls_seed := ls_seed ls;
     ls_validation := ls_validation ls;
     ls_col_widths := ls_col_widths ls;
     ls_freeze := ls_freeze ls;
     ls_named_ranges := ls_named_ranges ls;
     ls_comments := ls_comments ls;
     ls_filters := ls_filters ls;
     ls_sel_extent := ls_sel_extent ls;
     ls_dirty := d;
     ls_path := ls_path ls;
     ls_protected := ls_protected ls;
     ls_cond := ls_cond ls;
     ls_notice := ls_notice ls;
     ls_rev := ls_rev ls |}.

(* Point the workbook at a new document file. *)
Definition set_path (ls : loop_state) (p : PrimString.string) : loop_state :=
  {| ls_sheet := ls_sheet ls;
     ls_selected := ls_selected ls;
     ls_fbar_text := ls_fbar_text ls;
     ls_edit_buf := ls_edit_buf ls;
     ls_parse_errs := ls_parse_errs ls;
     ls_undo := ls_undo ls;
     ls_redo := ls_redo ls;
     ls_formats := ls_formats ls;
     ls_other_sheets := ls_other_sheets ls;
     ls_active := ls_active ls;
     ls_charts := ls_charts ls;
     ls_merges := ls_merges ls;
     ls_sheet_names := ls_sheet_names ls;
     ls_show_formulas := ls_show_formulas ls;
     ls_zoom := ls_zoom ls;
     ls_auto_recalc := ls_auto_recalc ls;
     ls_seed := ls_seed ls;
     ls_validation := ls_validation ls;
     ls_col_widths := ls_col_widths ls;
     ls_freeze := ls_freeze ls;
     ls_named_ranges := ls_named_ranges ls;
     ls_comments := ls_comments ls;
     ls_filters := ls_filters ls;
     ls_sel_extent := ls_sel_extent ls;
     ls_dirty := ls_dirty ls;
     ls_path := p;
     ls_protected := ls_protected ls;
     ls_cond := ls_cond ls;
     ls_notice := ls_notice ls;
     ls_rev := ls_rev ls |}.

Definition update_fbar (ls : loop_state) (s : PrimString.string) : loop_state :=
  {| ls_sheet := ls_sheet ls;
     ls_selected := ls_selected ls;
     ls_fbar_text := s;
     ls_edit_buf := ls_edit_buf ls;
     ls_parse_errs := ls_parse_errs ls;
     ls_undo := ls_undo ls;
     ls_redo := ls_redo ls;
     ls_formats := ls_formats ls;
     ls_other_sheets := ls_other_sheets ls;
     ls_active := ls_active ls;
     ls_charts := ls_charts ls;
     ls_merges := ls_merges ls;
     ls_sheet_names := ls_sheet_names ls;
     ls_show_formulas := ls_show_formulas ls;
     ls_zoom := ls_zoom ls;
     ls_auto_recalc := ls_auto_recalc ls;
     ls_seed := ls_seed ls;
     ls_validation := ls_validation ls;
     ls_col_widths := ls_col_widths ls;
     ls_freeze := ls_freeze ls;
     ls_named_ranges := ls_named_ranges ls;
     ls_comments := ls_comments ls;
     ls_filters := ls_filters ls;
     ls_sel_extent := ls_sel_extent ls;
     ls_dirty := ls_dirty ls;
     ls_path := ls_path ls;
     ls_protected := ls_protected ls;
     ls_cond := ls_cond ls;
     ls_notice := ls_notice ls;
     ls_rev := ls_rev ls |}.

(* [ls] with the column filters replaced. *)
Definition set_filters (ls : loop_state) (fs : ColumnFilters) : loop_state :=
  {| ls_sheet := ls_sheet ls;
     ls_selected := ls_selected ls;
     ls_fbar_text := ls_fbar_text ls;
     ls_edit_buf := ls_edit_buf ls;
     ls_parse_errs := ls_parse_errs ls;
     ls_undo := ls_undo ls;
     ls_redo := ls_redo ls;
     ls_formats := ls_formats ls;
     ls_other_sheets := ls_other_sheets ls;
     ls_active := ls_active ls;
     ls_charts := ls_charts ls;
     ls_merges := ls_merges ls;
     ls_sheet_names := ls_sheet_names ls;
     ls_show_formulas := ls_show_formulas ls;
     ls_zoom := ls_zoom ls;
     ls_auto_recalc := ls_auto_recalc ls;
     ls_seed := ls_seed ls;
     ls_validation := ls_validation ls;
     ls_col_widths := ls_col_widths ls;
     ls_freeze := ls_freeze ls;
     ls_named_ranges := ls_named_ranges ls;
     ls_comments := ls_comments ls;
     ls_filters := fs;
     ls_sel_extent := ls_sel_extent ls;
     ls_dirty := ls_dirty ls;
     ls_path := ls_path ls;
     ls_protected := ls_protected ls;
     ls_cond := ls_cond ls;
     ls_notice := ls_notice ls;
     ls_rev := ls_rev ls |}.

(* ----- Sheet protection ------------------------------------------- *)

Fixpoint mem_int (xs : list int) (k : int) : bool :=
  match xs with
  | nil => false
  | x :: rest => if PrimInt63.eqb x k then true else mem_int rest k
  end.

Fixpoint remove_int (xs : list int) (k : int) : list int :=
  match xs with
  | nil => nil
  | x :: rest => if PrimInt63.eqb x k then remove_int rest k else x :: remove_int rest k
  end.

(* Whether the active sheet is protected. *)
Definition sheet_protected (ls : loop_state) : bool :=
  mem_int (ls_protected ls) (ls_active ls).

(* Whether cell [r] refuses new contents: its sheet is protected and
   its format locked. *)
Definition cell_refuses (ls : loop_state) (r : CellRef) : bool :=
  andb (sheet_protected ls) (fmt_locked (lookup_format (ls_formats ls) r)).

(* [ls] with the protected sheets [ps] and its undo history cleared,
   so undo does not reach across a change of protection. *)
Definition with_protected (ls : loop_state) (ps : list int) : loop_state :=
  {| ls_sheet := ls_sheet ls;
     ls_selected := ls_selected ls;
     ls_fbar_text := ls_fbar_text ls;
     ls_edit_buf := ls_edit_buf ls;
     ls_parse_errs := ls_parse_errs ls;
     ls_undo := nil;
     ls_redo := nil;
     ls_formats := ls_formats ls;
     ls_other_sheets := ls_other_sheets ls;
     ls_active := ls_active ls;
     ls_charts := ls_charts ls;
     ls_merges := ls_merges ls;
     ls_sheet_names := ls_sheet_names ls;
     ls_show_formulas := ls_show_formulas ls;
     ls_zoom := ls_zoom ls;
     ls_auto_recalc := ls_auto_recalc ls;
     ls_seed := ls_seed ls;
     ls_validation := ls_validation ls;
     ls_col_widths := ls_col_widths ls;
     ls_freeze := ls_freeze ls;
     ls_named_ranges := ls_named_ranges ls;
     ls_comments := ls_comments ls;
     ls_filters := ls_filters ls;
     ls_sel_extent := ls_sel_extent ls;
     ls_dirty := true;
     ls_path := ls_path ls;
     ls_protected := ps;
     ls_cond := ls_cond ls;
     ls_notice := ls_notice ls;
     ls_rev := ls_rev ls |}.

(* [ls] with the notice [n] for the user. *)
Definition with_notice (ls : loop_state) (n : PrimString.string) : loop_state :=
  {| ls_sheet := ls_sheet ls;
     ls_selected := ls_selected ls;
     ls_fbar_text := ls_fbar_text ls;
     ls_edit_buf := ls_edit_buf ls;
     ls_parse_errs := ls_parse_errs ls;
     ls_undo := ls_undo ls;
     ls_redo := ls_redo ls;
     ls_formats := ls_formats ls;
     ls_other_sheets := ls_other_sheets ls;
     ls_active := ls_active ls;
     ls_charts := ls_charts ls;
     ls_merges := ls_merges ls;
     ls_sheet_names := ls_sheet_names ls;
     ls_show_formulas := ls_show_formulas ls;
     ls_zoom := ls_zoom ls;
     ls_auto_recalc := ls_auto_recalc ls;
     ls_seed := ls_seed ls;
     ls_validation := ls_validation ls;
     ls_col_widths := ls_col_widths ls;
     ls_freeze := ls_freeze ls;
     ls_named_ranges := ls_named_ranges ls;
     ls_comments := ls_comments ls;
     ls_filters := ls_filters ls;
     ls_sel_extent := ls_sel_extent ls;
     ls_dirty := ls_dirty ls;
     ls_path := ls_path ls;
     ls_protected := ls_protected ls;
     ls_cond := ls_cond ls;
     ls_notice := n;
     ls_rev := ls_rev ls |}.

(* Protect the active sheet, or lift its protection. *)
Definition do_toggle_protect (ls : loop_state) : loop_state :=
  let k := ls_active ls in
  with_protected ls
    (if mem_int (ls_protected ls) k then remove_int (ls_protected ls) k
     else k :: ls_protected ls).

(* Whether cell [i] of [s'] reads as in [s], or is unlocked under
   [fm].  Cells are compared by their source text. *)
Definition index_kept (fm : FormatMap) (s s' : Sheet) (i : int) : bool :=
  if str_eqb (show_cell (PrimArray.get s i)) (show_cell (PrimArray.get s' i))
  then true
  else
    negb (fmt_locked (lookup_format fm
                        (mkRef (PrimInt63.mod i NUM_COLS)
                               (PrimInt63.div i NUM_COLS)))).

Fixpoint locked_kept_aux (fm : FormatMap) (s s' : Sheet) (i : int)
    (fuel : nat) : bool :=
  match fuel with
  | O => true
  | S fuel' =>
    if PrimInt63.leb GRID_SIZE i then true
    else if index_kept fm s s' i
    then locked_kept_aux fm s s' (PrimInt63.add i 1) fuel'
    else false
  end.

(* Whether [s'] leaves every locked cell of [s] as it was.  The
   extraction scans the grid in a loop. *)
Definition locked_kept (fm : FormatMap) (s s' : Sheet) : bool :=
  locked_kept_aux fm s s' 0 60000.

Crane Extract Inlined Constant locked_kept =>
  "::sheet_helpers::all_indices(::Rocqsheet::GRID_SIZE, [&](int64_t _i) { return ::State::index_kept(%a0, %a1, %a2, _i); })"
  From "sheet_helpers.h".

(* ----- Conditional formatting --------------------------------------- *)

(* The rule that styles cell [r] of the active sheet, which shows
   [shown]: the first whose range holds it and whose condition its
   value meets.  An empty cell and a cell showing #PARSE meet none, and
   a cell no rule covers is not evaluated. *)
Definition rule_for (ls : loop_state) (r : CellRef) (shown : PrimString.string)
  : option CondRule :=
  if negb (any_rule_at (ls_cond ls) (ls_active ls) r) then None
  else if mem_ref (ls_parse_errs ls) r then None
  else
    let rr := resolve (ls_merges ls) r in
    match get_cell (ls_sheet ls) rr with
    | CEmpty => None
    | _ =>
      match_rule (ls_cond ls) (ls_active ls) r
        (eval_cell DEFAULT_FUEL (ls_sheet ls) rr) shown
    end.

(* The style of cell [r], which shows [shown] and whose own format
   gives the text colour [color] and boldness [bold]. *)
Definition cell_style_at (ls : loop_state) (r : CellRef)
    (shown : PrimString.string) (color : Z) (bold : bool) : CellStyle :=
  styled (rule_for ls r shown) color bold.

(* The notices of refused edits. *)
Definition locked_notice : PrimString.string :=
  "This sheet is protected, and the edit would change a locked cell. Unlock the cells before protecting the sheet, or unprotect it from the Data menu.".

Definition protected_notice : PrimString.string :=
  "This sheet is protected: its formats, merges, rows, columns, charts, comments, validation rules and column widths stay as they are. Unprotect it from the Data menu first.".
