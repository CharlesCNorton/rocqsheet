(* Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License. *)
(* CSV export and import for the active sheet.  Export writes each
   cell's value, formulas evaluated, over the rectangle from A1 to the
   last row and column holding a cell, quoting fields as RFC 4180 asks.
   Import reads RFC 4180 fields and classifies each like typed text. *)

From Corelib Require Import PrimString PrimInt63.
From Stdlib Require Import List BinInt.
From Stdlib.Numbers.Cyclic.Int63 Require Import Uint63.
From Crane Require Extraction.
From Crane Require Import Mapping.NatIntStd Mapping.ZInt.
From Rocqsheet Require Import Rocqsheet.
From Rocqsheet Require Import Parser.
From Rocqsheet Require Import State.
Import ListNotations.
Import Rocqsheet.

Open Scope int63_scope.
Local Open Scope pstring_scope.

(* ----- Used range -------------------------------------------------- *)

(* The cell at column [c], row [r], for loops counting in [nat]. *)
Definition cref (c r : nat) : CellRef :=
  mkRef (Uint63.of_Z (Z.of_nat c)) (Uint63.of_Z (Z.of_nat r)).

(* The number of leading columns of row [r] that end in a cell,
   scanning columns [c] onwards; [best] is the answer so far. *)
Fixpoint row_extent (s : Sheet) (r c : int) (fuel : nat) (best : int) : int :=
  match fuel with
  | O => best
  | S fuel' =>
    if PrimInt63.leb NUM_COLS c then best
    else
      let best' :=
        match get_cell s (mkRef c r) with
        | CEmpty => best
        | _ => PrimInt63.add c 1
        end in
      row_extent s r (PrimInt63.add c 1) fuel' best'
  end.

(* The used rectangle from row [r] on, given the counts [rows] and
   [cols] of leading rows and columns found so far to hold a cell. *)
Fixpoint used_extent_aux (s : Sheet) (r : int) (fuel : nat) (rows cols : int)
  : int * int :=
  match fuel with
  | O => (rows, cols)
  | S fuel' =>
    if PrimInt63.leb NUM_ROWS r then (rows, cols)
    else
      let w := row_extent s r 0 300 0 in
      if PrimInt63.eqb w 0 then used_extent_aux s (PrimInt63.add r 1) fuel' rows cols
      else
        used_extent_aux s (PrimInt63.add r 1) fuel' (PrimInt63.add r 1)
          (if PrimInt63.ltb cols w then w else cols)
  end.

(* (rows, columns): the counts of leading rows and columns that hold
   every cell of the sheet. *)
Definition used_extent (s : Sheet) : int * int :=
  used_extent_aux s 0 300 0 0.

Theorem used_extent_empty : used_extent new_sheet = (0, 0).
Proof. vm_compute. reflexivity. Qed.

Theorem used_extent_smoke :
  used_extent (set_cell (set_cell new_sheet (mkRef 2%uint63 0) (CLit 1%Z))
                        (mkRef 0 4%uint63) (CLit 2%Z))
  = (5%uint63, 3%uint63).
Proof. vm_compute. reflexivity. Qed.

(* ----- Export ------------------------------------------------------ *)

Fixpoint has_csv_special_aux (s : PrimString.string) (len i : int)
    (fuel : nat) : bool :=
  match fuel with
  | O => false
  | S fuel' =>
    if PrimInt63.leb len i then false
    else
      let c := char_to_int (PrimString.get s i) in
      if orb (orb (PrimInt63.eqb c 44) (PrimInt63.eqb c 34))
             (orb (PrimInt63.eqb c 10) (PrimInt63.eqb c 13))
      then true
      else has_csv_special_aux s len (PrimInt63.add i 1) fuel'
  end.

(* A field holding a comma, quote, line feed or carriage return is
   quoted, with each quote inside doubled. *)
Definition csv_quote (s : PrimString.string) : PrimString.string :=
  if has_csv_special_aux s (PrimString.length s) 0 STR_FUEL
  then str_literal s
  else s.

Theorem csv_quote_plain : csv_quote "abc" = "abc".
Proof. vm_compute. reflexivity. Qed.

Theorem csv_quote_comma :
  csv_quote "a,b" = PrimString.cat dquote_str (PrimString.cat "a,b" dquote_str).
Proof. vm_compute. reflexivity. Qed.

(* The text a cell exports as: its value, with a formula evaluated. *)
Definition csv_value (s : Sheet) (r : CellRef) : PrimString.string :=
  match get_cell s r with
  | CEmpty   => ""
  | CLit n   => string_of_z n
  | CFloat f => float_to_literal f
  | CStr t   => t
  | CBool b  => if b then "TRUE" else "FALSE"
  | CDate d  => date_to_string d
  | CHyperlink t _ => t
  | CForm e  =>
    match eval_expr DEFAULT_FUEL (mark_visited empty_visited r) s e with
    | EVal v   => string_of_z v
    | EFVal f  => float_to_literal f
    | EValS t  => t
    | EValB b  => if b then "TRUE" else "FALSE"
    | EErr     => "#ERR"
    | EFuel    => "#FUEL"
    end
  end.

Theorem csv_value_formula_text :
  let s := set_cell (set_cell new_sheet (mkRef 0 0) (CStr "x"))
             (mkRef 1%uint63 0)
             (CForm (EConcat (ERef (mkRef 0 0)) (EStr "y"))) in
  csv_value s (mkRef 1%uint63 0) = "xy".
Proof. vm_compute. reflexivity. Qed.

Theorem csv_value_formula_error :
  let s := set_cell new_sheet (mkRef 0 0)
             (CForm (EDiv (EInt 1%Z) (EInt 0%Z))) in
  csv_value s (mkRef 0 0) = "#ERR".
Proof. vm_compute. reflexivity. Qed.

(* Columns [c] to [cols - 1] of row [r], comma-separated. *)
Fixpoint csv_row (s : Sheet) (r c cols : int) (fuel : nat)
    (acc : PrimString.string) : PrimString.string :=
  match fuel with
  | O => acc
  | S fuel' =>
    if PrimInt63.leb cols c then acc
    else
      let field := csv_quote (csv_value s (mkRef c r)) in
      let acc' := if PrimInt63.eqb c 0 then field
                  else PrimString.cat acc (PrimString.cat "," field) in
      csv_row s r (PrimInt63.add c 1) cols fuel' acc'
  end.

(* Rows [r] to [rows - 1], one line each. *)
Fixpoint csv_rows (s : Sheet) (r rows cols : int) (fuel : nat)
    (acc : PrimString.string) : PrimString.string :=
  match fuel with
  | O => acc
  | S fuel' =>
    if PrimInt63.leb rows r then acc
    else
      csv_rows s (PrimInt63.add r 1) rows cols fuel'
        (PrimString.cat acc
           (PrimString.cat (csv_row s r 0 cols 300 "") newline_str))
  end.

(* The used rectangle of the sheet as CSV, one line per row. *)
Definition to_csv (s : Sheet) : PrimString.string :=
  let '(rows, cols) := used_extent s in
  csv_rows s 0 rows cols 300 "".

Theorem to_csv_empty : to_csv new_sheet = "".
Proof. vm_compute. reflexivity. Qed.

Theorem to_csv_text_cells :
  let s := set_cell (set_cell new_sheet (mkRef 0 0) (CStr "a"))
                    (mkRef 1%uint63 1%uint63) (CStr "b,c") in
  to_csv s
  = PrimString.cat "a,"
      (PrimString.cat newline_str
        (PrimString.cat ","
          (PrimString.cat (str_literal "b,c") newline_str))).
Proof. vm_compute. reflexivity. Qed.

(* ----- Import ------------------------------------------------------ *)
(* Comma-separated fields, LF- or CRLF-terminated rows; a double-quoted
   field may hold commas, line breaks and doubled quotes.  A field is
   classified by [plain_cell], so it lands as an integer, float, date,
   boolean or text cell; formulas are not interpreted.  Empty fields
   and fields outside the grid are skipped. *)

(* The write a finished field makes: the grid index and the cell. *)
Definition csv_field_out (field : PrimString.string) (col row : int)
  : option (int * Cell) :=
  if orb (PrimInt63.leb NUM_COLS col) (PrimInt63.leb NUM_ROWS row) then None
  else if PrimInt63.eqb (PrimString.length field) 0 then None
  else Some (cell_index (mkRef col row), plain_cell field).

(* Scanner state.  [cc_next] is the next input index, [cc_out] the
   write the last step finished, if any, and [cc_maxc] the largest
   column of a finished field. *)
Record csv_cursor : Type := mkCsvCursor {
  cc_col   : int;
  cc_row   : int;
  cc_field : PrimString.string;
  cc_inq   : bool;
  cc_next  : int;
  cc_out   : option (int * Cell);
  cc_maxc  : int
}.

Definition csv_start : csv_cursor :=
  mkCsvCursor 0 0 ""%pstring false 0 None 0.

(* Consume one character (two for a doubled quote) at [cc_next].
   Fields are separated by the character [delim], and [conv] turns a
   finished field at a grid column and row into the write it makes. *)
Definition csv_step (txt : PrimString.string) (len : int)
    (ac ar : int) (delim : int)
    (conv : PrimString.string -> int -> int -> option (int * Cell))
    (cur : csv_cursor) : csv_cursor :=
  let i := cc_next cur in
  let ch := char_to_int (PrimString.get txt i) in
  let i1 := PrimInt63.add i 1 in
  let m := cc_maxc cur in
  if cc_inq cur then
    if PrimInt63.eqb ch 34 then
      if andb (PrimInt63.ltb i1 len)
              (PrimInt63.eqb (char_to_int (PrimString.get txt i1)) 34)
      then
        (* A doubled quote: the quote character comes from the input,
           since a quote literal would extract unescaped. *)
        mkCsvCursor (cc_col cur) (cc_row cur)
          (PrimString.cat (cc_field cur) (PrimString.sub txt i 1)) true
          (PrimInt63.add i 2) None m
      else mkCsvCursor (cc_col cur) (cc_row cur) (cc_field cur) false i1 None m
    else mkCsvCursor (cc_col cur) (cc_row cur)
           (PrimString.cat (cc_field cur) (PrimString.sub txt i 1)) true i1
           None m
  else
    if PrimInt63.eqb ch 34 then
      mkCsvCursor (cc_col cur) (cc_row cur) (cc_field cur) true i1 None m
    else if PrimInt63.eqb ch delim then
      mkCsvCursor (PrimInt63.add (cc_col cur) 1) (cc_row cur) ""%pstring
        false i1
        (conv (cc_field cur)
           (PrimInt63.add ac (cc_col cur)) (PrimInt63.add ar (cc_row cur)))
        (int_max m (cc_col cur))
    else if PrimInt63.eqb ch 10 then
      mkCsvCursor 0 (PrimInt63.add (cc_row cur) 1) ""%pstring false i1
        (conv (cc_field cur)
           (PrimInt63.add ac (cc_col cur)) (PrimInt63.add ar (cc_row cur)))
        (int_max m (cc_col cur))
    else if PrimInt63.eqb ch 13 then
      mkCsvCursor (cc_col cur) (cc_row cur) (cc_field cur) false i1 None m
    else
      mkCsvCursor (cc_col cur) (cc_row cur)
        (PrimString.cat (cc_field cur) (PrimString.sub txt i 1)) false i1
        None m.

Definition apply_out (s : Sheet) (out : option (int * Cell)) : Sheet :=
  match out with
  | Some (idx, c) => PrimArray.set s idx c
  | None => s
  end.

(* The scan loop: each step's finished field is written into the
   sheet.  The extraction runs it as a loop that writes in place. *)
Fixpoint csv_run (fuel : nat) (txt : PrimString.string) (len ac ar : int)
    (delim : int)
    (conv : PrimString.string -> int -> int -> option (int * Cell))
    (s : Sheet) (cur : csv_cursor) : Sheet * csv_cursor :=
  match fuel with
  | O => (s, cur)
  | S fuel' =>
    if PrimInt63.leb len (cc_next cur) then (s, cur)
    else
      let cur' := csv_step txt len ac ar delim conv cur in
      csv_run fuel' txt len ac ar delim conv (apply_out s (cc_out cur')) cur'
  end.

Crane Extract Inlined Constant csv_run =>
  "::csv_helpers::run_impl(%a2, %a7, %a8, [&](csv_cursor _c) { return Csv::csv_step(%a1, %a2, %a3, %a4, %a5, %a6, std::move(_c)); })"
  From "csv_helpers.h".

(* [txt] read into [s] with its first field at [anchor]: the sheet with
   every field but the last written, and the final cursor. *)
Definition delimited_run (delim : int)
    (conv : PrimString.string -> int -> int -> option (int * Cell))
    (txt : PrimString.string) (s : Sheet) (anchor : CellRef)
  : Sheet * csv_cursor :=
  let len := PrimString.length txt in
  csv_run (S (nat_of_int len)) txt len (cell_col_of anchor)
    (cell_row_of anchor) delim conv s csv_start.

(* [txt] read into [s] with its first field at [anchor]. *)
Definition csv_import (txt : PrimString.string) (s : Sheet)
    (anchor : CellRef) : Sheet :=
  let ac := cell_col_of anchor in
  let ar := cell_row_of anchor in
  let '(s', final) := delimited_run 44 csv_field_out txt s anchor in
  (* The last field, when the text does not end in a line break. *)
  apply_out s'
    (csv_field_out (cc_field final)
       (PrimInt63.add ac (cc_col final)) (PrimInt63.add ar (cc_row final))).

(* --- Scanner step theorems --------------------------------------- *)

Theorem csv_step_comma_advances_column :
  cc_col (csv_step ",x" 2 0 0 44 csv_field_out csv_start) = 1.
Proof. reflexivity. Qed.

Theorem csv_step_newline_advances_row :
  let cur := csv_step (PrimString.cat newline_str "x") 2 0 0 44 csv_field_out
               (mkCsvCursor 4 0 "" false 0 None 0) in
  cc_row cur = 1 /\ cc_col cur = 0 /\ cc_maxc cur = 4.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem csv_step_quote_opens :
  cc_inq (csv_step (PrimString.cat dquote_str "x") 2 0 0 44 csv_field_out
            csv_start) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem csv_step_quoted_comma_accumulates :
  cc_field (csv_step ",x" 2 0 0 44 csv_field_out
              (mkCsvCursor 0 0 "" true 0 None 0)) = ",".
Proof. vm_compute. reflexivity. Qed.

(* A comma finishes the field at the anchor-relative position. *)
Theorem csv_step_comma_finishes_field :
  cc_out (csv_step ",x" 2 3%uint63 0 44 csv_field_out
            (mkCsvCursor 1%uint63 2%uint63 "TRUE" false 0 None 0))
  = Some (cell_index (mkRef 4%uint63 2%uint63), plain_cell "TRUE").
Proof. reflexivity. Qed.

(* A tab separates fields when it is the delimiter. *)
Theorem csv_step_tab_delimiter :
  cc_col (csv_step (PrimString.make 1 9) 1 0 0 9 csv_field_out csv_start) = 1.
Proof. vm_compute. reflexivity. Qed.
