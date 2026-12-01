(* Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License. *)
(* Save and load, and the file operators of the menus.  A save file is
   text: a version line, the workbook settings and the cell metadata as
   directive lines, one block of cell lines per sheet that holds cells
   or a name of its own with the active sheet's block last, and the
   active sheet's pending input.  From version 4 every line is escaped
   so no text spans two lines.  Loading replaces the whole workbook. *)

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
From Rocqsheet Require Import Merges.
From Rocqsheet Require Import Charts.
From Rocqsheet Require Import Csv.
From Rocqsheet Require Import Html.
From Rocqsheet Require Import Validation.
From Rocqsheet Require Import State.
From Rocqsheet Require Import Edit.
From Rocqsheet Require Import Functions.
From Rocqsheet Require Import GoalSeek.
From Rocqsheet Require Import Comments.
From Rocqsheet Require Import Conditional.
Import ListNotations.
Import Rocqsheet.

Open Scope itree_scope.
Open Scope int63_scope.
Local Open Scope pstring_scope.

Definition comma : PrimString.string := ",".

(* ----- Line escaping ----------------------------------------------- *)
(* A backslash, line feed and carriage return in a line become \\, \n
   and \r; unescaping reads them back and keeps any other backslash
   pair as its second character.  The extraction runs both as loops. *)

Fixpoint escape_aux (s : PrimString.string) (len i : int)
    (acc : PrimString.string) (fuel : nat) : PrimString.string :=
  match fuel with
  | O => acc
  | S fuel' =>
    if PrimInt63.leb len i then acc
    else
      let c := char_to_int (PrimString.get s i) in
      let piece :=
        if PrimInt63.eqb c 92 then PrimString.cat backslash_str backslash_str
        else if PrimInt63.eqb c 10 then PrimString.cat backslash_str "n"
        else if PrimInt63.eqb c 13 then PrimString.cat backslash_str "r"
        else PrimString.sub s i 1 in
      escape_aux s len (PrimInt63.add i 1) (PrimString.cat acc piece) fuel'
  end.

Definition escape_line (s : PrimString.string) : PrimString.string :=
  let len := PrimString.length s in
  escape_aux s len 0 "" (S (Z.to_nat (Uint63.to_Z len))).

Crane Extract Inlined Constant escape_line =>
  "::load_helpers::escape(%a0)" From "load_helpers.h".

Fixpoint unescape_aux (s : PrimString.string) (len i : int)
    (acc : PrimString.string) (fuel : nat) : PrimString.string :=
  match fuel with
  | O => acc
  | S fuel' =>
    if PrimInt63.leb len i then acc
    else
      let i1 := PrimInt63.add i 1 in
      if andb (PrimInt63.eqb (char_to_int (PrimString.get s i)) 92)
              (PrimInt63.ltb i1 len) then
        let d := char_to_int (PrimString.get s i1) in
        let piece :=
          if PrimInt63.eqb d 110 then newline_str
          else if PrimInt63.eqb d 114 then cr_str
          else PrimString.sub s i1 1 in
        unescape_aux s len (PrimInt63.add i 2) (PrimString.cat acc piece) fuel'
      else
        unescape_aux s len i1 (PrimString.cat acc (PrimString.sub s i 1)) fuel'
  end.

Definition unescape_line (s : PrimString.string) : PrimString.string :=
  let len := PrimString.length s in
  unescape_aux s len 0 "" (S (Z.to_nat (Uint63.to_Z len))).

Crane Extract Inlined Constant unescape_line =>
  "::load_helpers::unescape(%a0)" From "load_helpers.h".

Definition escape_sample : PrimString.string :=
  PrimString.cat "a"
    (PrimString.cat newline_str
      (PrimString.cat backslash_str (PrimString.cat "n" cr_str))).

Theorem escape_line_sample :
  escape_line escape_sample
  = PrimString.cat "a"
      (PrimString.cat backslash_str
        (PrimString.cat "n"
          (PrimString.cat backslash_str
            (PrimString.cat backslash_str
              (PrimString.cat "n"
                (PrimString.cat backslash_str "r")))))).
Proof. vm_compute. reflexivity. Qed.

Theorem escape_round_trip_sample :
  unescape_line (escape_line escape_sample) = escape_sample.
Proof. vm_compute. reflexivity. Qed.

(* ----- Save -------------------------------------------------------- *)

(* Save-format version.  Version 4 escapes every line, writes the
   active sheet's block last and the pending input as X= lines;
   version 3 added R=, W=, Z= and D=.  A loader stops at a version
   line newer than this one. *)
Definition save_format_version : Z := 4%Z.

Definition coord_text (r : CellRef) : PrimString.string :=
  PrimString.cat (string_of_z (Uint63.to_Z (cell_col_of r)))
    (PrimString.cat comma (string_of_z (Uint63.to_Z (cell_row_of r)))).

Fixpoint save_row_aux (s : Sheet) (r c count : nat) (acc : PrimString.string)
  : PrimString.string :=
  match count with
  | O => acc
  | S count' =>
    let txt := show_cell (get_cell s (ref_at c r)) in
    let acc' :=
      if PrimInt63.eqb (PrimString.length txt) 0 then acc
      else PrimString.cat acc
             (PrimString.cat (string_of_nat c)
               (PrimString.cat comma
                 (PrimString.cat (string_of_nat r)
                   (PrimString.cat comma
                     (PrimString.cat (escape_line txt) newline_str))))) in
    save_row_aux s r (S c) count' acc'
  end.

(* Each row is built on its own and then appended, so the save text is
   copied once per row rather than once per cell. *)
Fixpoint save_rows_aux (s : Sheet) (r count cols : nat)
    (acc : PrimString.string) : PrimString.string :=
  match count with
  | O => acc
  | S count' =>
    save_rows_aux s (S r) count' cols
      (PrimString.cat acc (save_row_aux s r 0 cols ""))
  end.

Fixpoint sheet_is_empty_aux (s : Sheet) (i : int) (fuel : nat) : bool :=
  match fuel with
  | O => true
  | S fuel' =>
    if PrimInt63.leb GRID_SIZE i then true
    else
      match PrimArray.get s i with
      | CEmpty => sheet_is_empty_aux s (PrimInt63.add i 1) fuel'
      | _ => false
      end
  end.

(* Whether every cell of the sheet is empty.  The extraction scans the
   grid in a loop. *)
Definition sheet_is_empty (s : Sheet) : bool :=
  sheet_is_empty_aux s 0 60000.

Crane Extract Inlined Constant sheet_is_empty =>
  "::sheet_helpers::all_empty(%a0, ::Rocqsheet::GRID_SIZE)"
  From "sheet_helpers.h".

Definition default_name_at (idx : int) : PrimString.string :=
  list_nth_string default_sheet_names (nat_of_int idx) "".

(* An S= line, an N= line and the sheet's cell lines. *)
Definition save_sheet_block (ls : loop_state) (idx : int) (s : Sheet)
  : PrimString.string :=
  PrimString.cat "S="
    (PrimString.cat (string_of_z (Uint63.to_Z idx))
      (PrimString.cat newline_str
        (PrimString.cat "N="
          (PrimString.cat (escape_line (sheet_name_at ls idx))
            (PrimString.cat newline_str (save_rows_aux s 0 200 260 "")))))).

(* The blocks of the sheets other than the active one that hold a cell
   or a name of their own, in index order. *)
Fixpoint save_other_sheets_aux (ls : loop_state) (i count : nat)
    (acc : PrimString.string) : PrimString.string :=
  match count with
  | O => acc
  | S count' =>
    let idx := int_of_nat i in
    let acc' :=
      if PrimInt63.eqb idx (ls_active ls) then acc
      else
        let s := lookup_sheet_or_new (ls_other_sheets ls) idx in
        if andb (sheet_is_empty s)
                (str_eqb (sheet_name_at ls idx) (default_name_at idx))
        then acc
        else PrimString.cat acc (save_sheet_block ls idx s) in
    save_other_sheets_aux ls (S i) count' acc'
  end.

(* Encode a NumberFormat as a save-file token: "I" for integer,
   "D<digits>" for decimal, "C" for currency, "P" for percent,
   "T" for date ("D" is taken by Decimal). *)
Definition save_nf_token (nf : NumberFormat) : PrimString.string :=
  match nf with
  | NFInteger     => "I"
  | NFDecimal n   => PrimString.cat "D" (string_of_z n)
  | NFCurrency    => "C"
  | NFPercent     => "P"
  | NFDate        => "T"
  end.

Definition save_align_token (a : Align) : PrimString.string :=
  match a with
  | AlignLeft   => "0"
  | AlignCenter => "1"
  | AlignRight  => "2"
  end.

Definition save_bool_token (b : bool) : PrimString.string :=
  if b then "1" else "0".

(* F=col,row,bold,color,border,align,nf,locked *)
Definition save_format_line (e : CellRef * CellFormat) : PrimString.string :=
  let f := snd e in
  PrimString.cat "F=" (
  PrimString.cat (coord_text (fst e)) (
  PrimString.cat comma (
  PrimString.cat (save_bool_token (fmt_bold f)) (
  PrimString.cat comma (
  PrimString.cat (string_of_z (fmt_color_rgb f)) (
  PrimString.cat comma (
  PrimString.cat (save_bool_token (fmt_border f)) (
  PrimString.cat comma (
  PrimString.cat (save_align_token (fmt_align f)) (
  PrimString.cat comma (
  PrimString.cat (save_nf_token (fmt_number f)) (
  PrimString.cat comma (
  PrimString.cat (save_bool_token (fmt_locked f)) newline_str))))))))))))).

(* P=<idx>: one per protected sheet. *)
Fixpoint save_protect_lines (ps : list int) : PrimString.string :=
  match ps with
  | nil => ""
  | k :: rest =>
    PrimString.cat "P="
      (PrimString.cat (string_of_z (Uint63.to_Z k))
        (PrimString.cat newline_str (save_protect_lines rest)))
  end.

Fixpoint save_all_formats_aux (fm : FormatMap) (acc : PrimString.string)
  : PrimString.string :=
  match fm with
  | nil => acc
  | e :: rest =>
    save_all_formats_aux rest (PrimString.cat acc (save_format_line e))
  end.

(* R=<seed>: the workbook randomness seed. *)
Definition save_seed_line (ls : loop_state) : PrimString.string :=
  PrimString.cat "R=" (PrimString.cat (string_of_z (ls_seed ls)) newline_str).

(* W=<col>,<width>: one per column-width override. *)
Definition save_width_line (e : int * Z) : PrimString.string :=
  PrimString.cat "W=" (
  PrimString.cat (string_of_z (Uint63.to_Z (fst e))) (
  PrimString.cat comma (
  PrimString.cat (string_of_z (snd e)) newline_str))).

Fixpoint save_all_widths_aux (ws : list (int * Z)) (acc : PrimString.string)
  : PrimString.string :=
  match ws with
  | nil => acc
  | e :: rest =>
    save_all_widths_aux rest (PrimString.cat acc (save_width_line e))
  end.

(* Z=<cols>,<rows>: the frozen pane counts, when anything is frozen. *)
Definition save_freeze_line (ls : loop_state) : PrimString.string :=
  let '(fc, fr) := ls_freeze ls in
  if andb (PrimInt63.eqb fc 0) (PrimInt63.eqb fr 0) then ""
  else
    PrimString.cat "Z=" (
    PrimString.cat (string_of_z (Uint63.to_Z fc)) (
    PrimString.cat comma (
    PrimString.cat (string_of_z (Uint63.to_Z fr)) newline_str))).

Fixpoint join_bar (xs : list PrimString.string) : PrimString.string :=
  match xs with
  | nil => ""
  | x :: nil => x
  | x :: rest => PrimString.cat x (PrimString.cat "|" (join_bar rest))
  end.

(* D=<col>,<row>,B,<lo>,<hi> for an integer range rule;
   D=<col>,<row>,O,<a|b|c> for an enumeration. *)
Definition save_validation_line (e : CellRef * ValidationRule)
  : PrimString.string :=
  let prefix := PrimString.cat "D=" (PrimString.cat (coord_text (fst e)) comma) in
  match snd e with
  | VRIntBetween lo hi =>
    PrimString.cat prefix (
    PrimString.cat "B," (
    PrimString.cat (string_of_z lo) (
    PrimString.cat comma (
    PrimString.cat (string_of_z hi) newline_str))))
  | VROneOf xs =>
    PrimString.cat prefix (
    PrimString.cat "O," (
    PrimString.cat (escape_line (join_bar xs)) newline_str))
  end.

Fixpoint save_all_validation_aux (vm : ValidationMap) (acc : PrimString.string)
  : PrimString.string :=
  match vm with
  | nil => acc
  | e :: rest =>
    save_all_validation_aux rest (PrimString.cat acc (save_validation_line e))
  end.

(* M=tl_col,tl_row,br_col,br_row *)
Definition save_merge_line (m : MergeRegion) : PrimString.string :=
  PrimString.cat "M=" (
  PrimString.cat (coord_text (fst m)) (
  PrimString.cat comma (
  PrimString.cat (coord_text (snd m)) newline_str))).

(* Written oldest first, like the charts below, so a load rebuilds the
   list in the same order; the first region containing a cell is the
   one that resolves it. *)
Fixpoint save_all_merges_aux (ms : MergeList) : PrimString.string :=
  match ms with
  | nil => ""
  | m :: rest => PrimString.cat (save_all_merges_aux rest) (save_merge_line m)
  end.

Definition save_chart_kind_token (k : ChartKind) : PrimString.string :=
  match k with
  | ChartLine    => "L"
  | ChartBar     => "B"
  | ChartPie     => "P"
  | ChartScatter => "S"
  | ChartArea    => "A"
  | ChartHistogram => "H"
  end.

(* [tag] and the escaped text [t] as a line; nothing for empty text. *)
Definition text_line (tag t : PrimString.string) : PrimString.string :=
  if PrimInt63.eqb (PrimString.length t) 0 then ""
  else PrimString.cat tag (PrimString.cat (escape_line t) newline_str).

(* C=kind,tl_col,tl_row,br_col,br_row, then T=title, U=x-axis label and
   Y=y-axis label for those that are set, which apply to the chart of
   the C= line before them. *)
Definition save_chart_line (c : Chart) : PrimString.string :=
  PrimString.cat "C=" (
  PrimString.cat (save_chart_kind_token (chart_kind c)) (
  PrimString.cat comma (
  PrimString.cat (coord_text (chart_tl c)) (
  PrimString.cat comma (
  PrimString.cat (coord_text (chart_br c)) (
  PrimString.cat newline_str (
  PrimString.cat (text_line "T=" (chart_title c)) (
  PrimString.cat (text_line "U=" (chart_xlabel c))
                 (text_line "Y=" (chart_ylabel c)))))))))).

(* K=col,row,time,author<TAB>text, one line per comment of each thread
   in thread order, author and text escaped as N= lines are. *)
Definition save_comment_line (r : CellRef) (c : Comment) : PrimString.string :=
  let '(au, tm, tx) := c in
  PrimString.cat "K=" (
  PrimString.cat (coord_text r) (
  PrimString.cat comma (
  PrimString.cat (string_of_z tm) (
  PrimString.cat comma (
  PrimString.cat (escape_line au) (
  PrimString.cat (PrimString.make 1 9) (
  PrimString.cat (escape_line tx) newline_str))))))).

Fixpoint save_thread (r : CellRef) (cs : list Comment) : PrimString.string :=
  match cs with
  | nil => ""
  | c :: rest => PrimString.cat (save_comment_line r c) (save_thread r rest)
  end.

Fixpoint save_all_comments (cm : CommentMap) : PrimString.string :=
  match cm with
  | nil => ""
  | (r, t) :: rest =>
    PrimString.cat (save_thread r (entries t)) (save_all_comments rest)
  end.

(* Q=sheet,tl_col,tl_row,br_col,br_row,op,color,fill,bold,value: a
   conditional formatting rule, written in rule order, the operand
   escaped as N= lines are. *)
Definition save_cond_line (c : CondRule) : PrimString.string :=
  PrimString.cat "Q=" (
  PrimString.cat (string_of_z (Uint63.to_Z (cr_sheet c))) (
  PrimString.cat comma (
  PrimString.cat (coord_text (cr_tl c)) (
  PrimString.cat comma (
  PrimString.cat (coord_text (cr_br c)) (
  PrimString.cat comma (
  PrimString.cat (string_of_z (z_of_cond_op (cr_op c))) (
  PrimString.cat comma (
  PrimString.cat (string_of_z (cr_color c)) (
  PrimString.cat comma (
  PrimString.cat (string_of_z (cr_fill c)) (
  PrimString.cat comma (
  PrimString.cat (save_bool_token (cr_bold c)) (
  PrimString.cat comma (
  PrimString.cat (escape_line (cr_value c)) newline_str))))))))))))))).

Fixpoint save_all_conds (cs : list CondRule) : PrimString.string :=
  match cs with
  | nil => ""
  | c :: rest => PrimString.cat (save_cond_line c) (save_all_conds rest)
  end.

(* Charts are kept newest first and written oldest first, so a load,
   which adds each to the front, rebuilds the same list. *)
Fixpoint save_all_charts_aux (cs : list Chart) : PrimString.string :=
  match cs with
  | nil => ""
  | c :: rest => PrimString.cat (save_all_charts_aux rest) (save_chart_line c)
  end.

(* X=col,row,text: the active sheet's pending input. *)
Definition save_overlay_line (e : CellRef * PrimString.string)
  : PrimString.string :=
  PrimString.cat "X=" (
  PrimString.cat (coord_text (fst e)) (
  PrimString.cat comma (
  PrimString.cat (escape_line (snd e)) newline_str))).

Fixpoint save_all_overlay_aux (eb : list (CellRef * PrimString.string))
    (acc : PrimString.string) : PrimString.string :=
  match eb with
  | nil => acc
  | e :: rest =>
    save_all_overlay_aux rest (PrimString.cat acc (save_overlay_line e))
  end.

Definition build_save_string (ls : loop_state) : PrimString.string :=
  PrimString.cat "# Rocqsheet save file" (
  PrimString.cat newline_str (
  PrimString.cat "V=" (
  PrimString.cat (string_of_z save_format_version) (
  PrimString.cat newline_str (
  PrimString.cat (save_seed_line ls) (
  PrimString.cat (save_all_widths_aux (ls_col_widths ls) "") (
  PrimString.cat (save_freeze_line ls) (
  PrimString.cat (save_all_validation_aux (ls_validation ls) "") (
  PrimString.cat (save_all_formats_aux (ls_formats ls) "") (
  PrimString.cat (save_protect_lines (ls_protected ls)) (
  PrimString.cat (save_all_merges_aux (ls_merges ls)) (
  PrimString.cat (save_all_charts_aux (ls_charts ls)) (
  PrimString.cat (save_all_comments (ls_comments ls)) (
  PrimString.cat (save_all_conds (ls_cond ls)) (
  PrimString.cat (save_other_sheets_aux ls 0 16 "") (
  PrimString.cat (save_sheet_block ls (ls_active ls) (ls_sheet ls))
                 (save_all_overlay_aux (ls_edit_buf ls) ""))))))))))))))))).

(* ----- Load -------------------------------------------------------- *)

(* The loader's state: the version the file declared (1 until a V=
   line), whether loading stopped at a newer version, and the workbook
   built so far. *)
Record load_state : Type := mkLoad {
  ld_version : Z;
  ld_stop : bool;
  ld_ls : loop_state
}.

(* What one line does: either a cell of the current sheet at a grid
   index, or a new loader state.  The extraction's loop writes cells
   into the sheet in place.  [LoadCell] comes first because the
   extracted variant's default constructor builds its first
   alternative, and a [load_state] has no default value. *)
Inductive load_step : Type :=
  | LoadCell : int -> Cell -> load_step
  | LoadNext : load_state -> load_step.

Definition with_ls (st : load_state) (ls : loop_state) : load_state :=
  mkLoad (ld_version st) (ld_stop st) ls.

Definition put_loaded_cell (ls : loop_state) (idx : int) (c : Cell)
  : loop_state :=
  restore ls (doc_cells ls (PrimArray.set (ls_sheet ls) idx c)
                (ls_edit_buf ls) (ls_parse_errs ls))
    (ls_undo ls) (ls_redo ls).

Definition apply_load_step (st : load_state) (k : load_step) : load_state :=
  match k with
  | LoadNext st' => st'
  | LoadCell idx c => with_ls st (put_loaded_cell (ld_ls st) idx c)
  end.

Fixpoint parse_uint_aux (fuel : nat) (s : PrimString.string) (len i : int)
    (acc : Z) (any : bool) : option (Z * int) :=
  match fuel with
  | O => if any then Some (acc, i) else None
  | S fuel' =>
    if PrimInt63.ltb i len then
      let c := PrimString.get s i in
      if is_digit c then
        let d := digit_value c in
        parse_uint_aux fuel' s len (PrimInt63.add i 1)
          (Z.add (Z.mul acc 10) d) true
      else
        if any then Some (acc, i) else None
    else
      if any then Some (acc, i) else None
  end.

(* An unsigned integer at [i] followed by [stop_char]; returns the value
   and the index after the stop character. *)
Definition parse_uint_field (txt : PrimString.string) (len i : int)
    (stop_char : int) (fuel : nat) : option (Z * int) :=
  match parse_uint_aux fuel txt len i 0%Z false with
  | None => None
  | Some (v, k) =>
    if PrimInt63.leb len k then None
    else if PrimInt63.eqb (char_to_int (PrimString.get txt k)) stop_char
    then Some (v, PrimInt63.add k 1)
    else None
  end.

(* An integer with an optional leading '-'. *)
Definition parse_sint_aux (fuel : nat) (txt : PrimString.string)
    (len i : int) : option (Z * int) :=
  if andb (PrimInt63.ltb i len)
          (PrimInt63.eqb (char_to_int (PrimString.get txt i)) 45)
  then
    match parse_uint_aux fuel txt len (PrimInt63.add i 1) 0%Z false with
    | Some (v, k) => Some (Z.opp v, k)
    | None => None
    end
  else parse_uint_aux fuel txt len i 0%Z false.

Definition parse_sint_field (txt : PrimString.string) (len i : int)
    (stop_char : int) (fuel : nat) : option (Z * int) :=
  match parse_sint_aux fuel txt len i with
  | None => None
  | Some (v, k) =>
    if PrimInt63.leb len k then None
    else if PrimInt63.eqb (char_to_int (PrimString.get txt k)) stop_char
    then Some (v, PrimInt63.add k 1)
    else None
  end.

(* The NumberFormat token at [start]: "I", "D<digits>", "C", "P" or
   "T". *)
Definition parse_nf_token (txt : PrimString.string) (len start : int)
    (fuel : nat) : option NumberFormat :=
  if PrimInt63.leb len start then None
  else
    let c := char_to_int (PrimString.get txt start) in
    if PrimInt63.eqb c 73 then Some NFInteger
    else if PrimInt63.eqb c 67 then Some NFCurrency
    else if PrimInt63.eqb c 80 then Some NFPercent
    else if PrimInt63.eqb c 84 then Some NFDate
    else if PrimInt63.eqb c 68 then
      match parse_uint_aux fuel txt len (PrimInt63.add start 1) 0%Z false with
      | None => None
      | Some (digits, _) => Some (NFDecimal digits)
      end
    else None.

Theorem nf_token_round_trip_integer :
  parse_nf_token (save_nf_token NFInteger) 1 0 4%nat = Some NFInteger.
Proof. vm_compute. reflexivity. Qed.

Theorem nf_token_round_trip_currency :
  parse_nf_token (save_nf_token NFCurrency) 1 0 4%nat = Some NFCurrency.
Proof. vm_compute. reflexivity. Qed.

Theorem nf_token_round_trip_percent :
  parse_nf_token (save_nf_token NFPercent) 1 0 4%nat = Some NFPercent.
Proof. vm_compute. reflexivity. Qed.

Theorem nf_token_round_trip_date :
  parse_nf_token (save_nf_token NFDate) 1 0 4%nat = Some NFDate.
Proof. vm_compute. reflexivity. Qed.

Theorem nf_token_parse_decimal :
  parse_nf_token "D2" 2 0 8%nat = Some (NFDecimal 2%Z).
Proof. vm_compute. reflexivity. Qed.

Definition in_grid (col_z row_z : Z) : bool :=
  andb (andb (Z.leb 0 col_z) (Z.ltb col_z 260))
       (andb (Z.leb 0 row_z) (Z.ltb row_z 200)).

Definition ref_of_z (col_z row_z : Z) : CellRef :=
  mkRef (Uint63.of_Z col_z) (Uint63.of_Z row_z).

(* [ls] with the document's metadata tables replaced. *)
Definition with_tables (ls : loop_state) (fm : FormatMap) (cs : list Chart)
    (ms : MergeList) (vm : ValidationMap) (ws : list (int * Z))
  : loop_state :=
  restore ls
    {| ue_sheet := ls_sheet ls;
       ue_edit_buf := ls_edit_buf ls;
       ue_parse_errs := ls_parse_errs ls;
       ue_formats := fm;
       ue_charts := cs;
       ue_merges := ms;
       ue_validation := vm;
       ue_col_widths := ws;
       ue_named_ranges := ls_named_ranges ls;
       ue_comments := ls_comments ls;
       ue_cond := ls_cond ls;
       ue_desc := "" |}
    (ls_undo ls) (ls_redo ls).

(* [ls] with the comment threads replaced, outside the undo history. *)
Definition set_comments (ls : loop_state) (cm : CommentMap) : loop_state :=
  restore ls (doc_comments ls cm) (ls_undo ls) (ls_redo ls).

Definition with_seed (ls : loop_state) (seed : Z) : loop_state :=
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
     ls_seed := seed;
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

(* [txt] as the pending input of cell [r]. *)
Definition put_overlay (ls : loop_state) (r : CellRef) (txt : PrimString.string)
  : loop_state :=
  restore ls
    (doc_cells ls (ls_sheet ls) (put_edit (ls_edit_buf ls) r txt)
       (add_ref (ls_parse_errs ls) r))
    (ls_undo ls) (ls_redo ls).

(* The locked field of an F= line, after the comma that follows the
   number format at [p]: locked unless it reads 0, and locked when a
   line from before the field has none. *)
Definition format_locked_field (ln : PrimString.string) (len p : int)
    (fuel : nat) : bool :=
  match find_byte fuel ln len p 44 with
  | Some k =>
    negb (andb (PrimInt63.ltb (PrimInt63.add k 1) len)
               (PrimInt63.eqb (char_to_int (PrimString.get ln (PrimInt63.add k 1))) 48))
  | None => true
  end.

(* F=col,row,bold,color,border,align,nf[,locked] *)
Definition load_format_line (ls : loop_state) (ln : PrimString.string)
  : loop_state :=
  let len := PrimString.length ln in
  let fuel := S (nat_of_int len) in
  match parse_uint_field ln len 2 44 fuel with
  | None => ls
  | Some (col_z, p1) =>
  match parse_uint_field ln len p1 44 fuel with
  | None => ls
  | Some (row_z, p2) =>
  match parse_uint_field ln len p2 44 fuel with
  | None => ls
  | Some (bold_z, p3) =>
  match parse_uint_field ln len p3 44 fuel with
  | None => ls
  | Some (color_z, p4) =>
  match parse_uint_field ln len p4 44 fuel with
  | None => ls
  | Some (border_z, p5) =>
  match parse_uint_field ln len p5 44 fuel with
  | None => ls
  | Some (align_z, p6) =>
  match parse_nf_token ln len p6 fuel with
  | None => ls
  | Some nf =>
    if negb (in_grid col_z row_z) then ls
    else
      let align :=
        if Z.eqb align_z 0%Z then AlignLeft
        else if Z.eqb align_z 1%Z then AlignCenter
        else AlignRight in
      let f := mkFormat (negb (Z.eqb bold_z 0%Z)) color_z
                        (negb (Z.eqb border_z 0%Z)) align nf
                        (format_locked_field ln len p6 fuel) in
      with_tables ls (put_format (ls_formats ls) (ref_of_z col_z row_z) f)
        (ls_charts ls) (ls_merges ls) (ls_validation ls) (ls_col_widths ls)
  end end end end end end end.

(* Four coordinates "a,b,c,d" from [start]: two cell references. *)
Definition parse_two_refs (ln : PrimString.string) (len start : int)
    (fuel : nat) : option (CellRef * CellRef) :=
  match parse_uint_field ln len start 44 fuel with
  | None => None
  | Some (tlc, p1) =>
  match parse_uint_field ln len p1 44 fuel with
  | None => None
  | Some (tlr, p2) =>
  match parse_uint_field ln len p2 44 fuel with
  | None => None
  | Some (brc, p3) =>
  match parse_uint_aux fuel ln len p3 0%Z false with
  | None => None
  | Some (brr, _) =>
    if andb (in_grid tlc tlr) (in_grid brc brr)
    then Some (ref_of_z tlc tlr, ref_of_z brc brr)
    else None
  end end end end.

(* M=tl_col,tl_row,br_col,br_row *)
Definition load_merge_line (ls : loop_state) (ln : PrimString.string)
  : loop_state :=
  let len := PrimString.length ln in
  match parse_two_refs ln len 2 (S (nat_of_int len)) with
  | None => ls
  | Some (tl, br) =>
    with_tables ls (ls_formats ls) (ls_charts ls)
      (add_merge (ls_merges ls) tl br) (ls_validation ls) (ls_col_widths ls)
  end.

Definition parse_chart_kind (b : int) : ChartKind :=
  if PrimInt63.eqb b 66 then ChartBar
  else if PrimInt63.eqb b 80 then ChartPie
  else if PrimInt63.eqb b 83 then ChartScatter
  else if PrimInt63.eqb b 65 then ChartArea
  else if PrimInt63.eqb b 72 then ChartHistogram
  else ChartLine.

(* C=kind,tl_col,tl_row,br_col,br_row *)
Definition load_chart_line (ls : loop_state) (ln : PrimString.string)
  : loop_state :=
  let len := PrimString.length ln in
  if PrimInt63.leb len 4 then ls
  else
    let kind := parse_chart_kind (char_to_int (PrimString.get ln 2)) in
    match parse_two_refs ln len 4 (S (nat_of_int len)) with
    | None => ls
    | Some (tl, br) =>
      with_tables ls (ls_formats ls)
        (mkChart kind tl br "" "" "" :: ls_charts ls)
        (ls_merges ls) (ls_validation ls) (ls_col_widths ls)
    end.

(* The charts with the newest one's title (when [which] is 0), x-axis
   label (1) or y-axis label (2) set to [t]. *)
Definition set_newest_chart_text (cs : list Chart) (which : nat)
    (t : PrimString.string) : list Chart :=
  match cs with
  | nil => nil
  | c :: rest =>
    mkChart (chart_kind c) (chart_tl c) (chart_br c)
      (if Nat.eqb which 0 then t else chart_title c)
      (if Nat.eqb which 1 then t else chart_xlabel c)
      (if Nat.eqb which 2 then t else chart_ylabel c) :: rest
  end.

(* K=col,row,time,author<TAB>text: a comment added at the end of the
   cell's thread.  The loader has unescaped the line already. *)
Definition load_comment_line (ls : loop_state) (ln : PrimString.string)
  : loop_state :=
  let len := PrimString.length ln in
  let fuel := S (nat_of_int len) in
  match parse_uint_field ln len 2 44 fuel with
  | None => ls
  | Some (col, p1) =>
  match parse_uint_field ln len p1 44 fuel with
  | None => ls
  | Some (row, p2) =>
  match parse_uint_field ln len p2 44 fuel with
  | None => ls
  | Some (tm, p3) =>
    match find_byte fuel ln len p3 9 with
    | None => ls
    | Some t =>
      if in_grid col row then
        let au := PrimString.sub ln p3 (PrimInt63.sub t p3) in
        let tx := PrimString.sub ln (PrimInt63.add t 1)
                    (PrimInt63.sub len (PrimInt63.add t 1)) in
        set_comments ls (add_comment (ls_comments ls) (ref_of_z col row) (au, tm, tx))
      else ls
    end
  end end end.

(* [ls] with the conditional formatting rules replaced, outside the
   undo history. *)
Definition set_conds (ls : loop_state) (cs : list CondRule) : loop_state :=
  restore ls (doc_cond ls cs) (ls_undo ls) (ls_redo ls).

(* Q=sheet,tl_col,tl_row,br_col,br_row,op,color,fill,bold,value: a rule
   added after the rules loaded before it.  The loader has unescaped
   the line already. *)
Definition load_cond_line (ls : loop_state) (ln : PrimString.string)
  : loop_state :=
  let len := PrimString.length ln in
  let fuel := S (nat_of_int len) in
  match parse_uint_field ln len 2 44 fuel with
  | None => ls
  | Some (sh, p1) =>
  match parse_uint_field ln len p1 44 fuel with
  | None => ls
  | Some (tlc, p2) =>
  match parse_uint_field ln len p2 44 fuel with
  | None => ls
  | Some (tlr, p3) =>
  match parse_uint_field ln len p3 44 fuel with
  | None => ls
  | Some (brc, p4) =>
  match parse_uint_field ln len p4 44 fuel with
  | None => ls
  | Some (brr, p5) =>
  match parse_uint_field ln len p5 44 fuel with
  | None => ls
  | Some (op, p6) =>
  match parse_uint_field ln len p6 44 fuel with
  | None => ls
  | Some (color, p7) =>
  match parse_uint_field ln len p7 44 fuel with
  | None => ls
  | Some (fill, p8) =>
  match parse_uint_field ln len p8 44 fuel with
  | None => ls
  | Some (bold, p9) =>
    if andb (Z.ltb sh 16) (andb (in_grid tlc tlr) (in_grid brc brr)) then
      set_conds ls
        (ls_cond ls ++
         [mkCondRule (Uint63.of_Z sh) (ref_of_z tlc tlr) (ref_of_z brc brr)
            (cond_op_of_z op) (PrimString.sub ln p9 (PrimInt63.sub len p9))
            color fill (negb (Z.eqb bold 0%Z))])
    else ls
  end end end end end end end end end.

(* T=title, U=x-axis label, Y=y-axis label of the chart loaded last.
   The loader has unescaped the line already. *)
Definition load_chart_text_line (ls : loop_state) (ln : PrimString.string)
    (which : nat) : loop_state :=
  let t := PrimString.sub ln 2 (PrimInt63.sub (PrimString.length ln) 2) in
  with_tables ls (ls_formats ls) (set_newest_chart_text (ls_charts ls) which t)
    (ls_merges ls) (ls_validation ls) (ls_col_widths ls).

(* R=<seed> *)
Definition load_seed_line (ls : loop_state) (ln : PrimString.string)
  : loop_state :=
  let len := PrimString.length ln in
  match parse_uint_aux (S (nat_of_int len)) ln len 2 0%Z false with
  | None => ls
  | Some (seed, _) => with_seed ls seed
  end.

(* W=<col>,<width> *)
Definition load_width_line (ls : loop_state) (ln : PrimString.string)
  : loop_state :=
  let len := PrimString.length ln in
  let fuel := S (nat_of_int len) in
  match parse_uint_field ln len 2 44 fuel with
  | None => ls
  | Some (col_z, p1) =>
    match parse_uint_aux fuel ln len p1 0%Z false with
    | None => ls
    | Some (w, _) =>
      if andb (Z.leb 0%Z col_z) (Z.ltb col_z 260%Z) then
        with_tables ls (ls_formats ls) (ls_charts ls) (ls_merges ls)
          (ls_validation ls)
          (put_col_width (ls_col_widths ls) (Uint63.of_Z col_z)
             (clamp_col_width w))
      else ls
    end
  end.

(* Z=<cols>,<rows> *)
Definition load_freeze_line (ls : loop_state) (ln : PrimString.string)
  : loop_state :=
  let len := PrimString.length ln in
  let fuel := S (nat_of_int len) in
  match parse_uint_field ln len 2 44 fuel with
  | None => ls
  | Some (fc, p1) =>
    match parse_uint_aux fuel ln len p1 0%Z false with
    | None => ls
    | Some (fr, _) =>
      if in_grid fc fr then set_freeze ls (Uint63.of_Z fc, Uint63.of_Z fr)
      else ls
    end
  end.

(* D=<col>,<row>,B,<lo>,<hi> or D=<col>,<row>,O,<a|b|c> *)
Definition load_validation_line (ls : loop_state) (ln : PrimString.string)
  : loop_state :=
  let len := PrimString.length ln in
  let fuel := S (nat_of_int len) in
  match parse_uint_field ln len 2 44 fuel with
  | None => ls
  | Some (col_z, p1) =>
  match parse_uint_field ln len p1 44 fuel with
  | None => ls
  | Some (row_z, p2) =>
    let p3 := PrimInt63.add p2 1 in
    let p4 := PrimInt63.add p2 2 in
    if negb (andb (in_grid col_z row_z)
                  (andb (PrimInt63.ltb p3 len)
                        (PrimInt63.eqb (char_to_int (PrimString.get ln p3)) 44)))
    then ls
    else
      let r := ref_of_z col_z row_z in
      let kind := char_to_int (PrimString.get ln p2) in
      let rule :=
        if PrimInt63.eqb kind 66 then
          match parse_sint_field ln len p4 44 fuel with
          | None => None
          | Some (lo, p5) =>
            match parse_sint_aux fuel ln len p5 with
            | Some (hi, _) =>
              if Z.leb lo hi then Some (VRIntBetween lo hi) else None
            | None => None
            end
          end
        else if PrimInt63.eqb kind 79 then
          match trim_all (split_bar (PrimString.sub ln p4 (PrimInt63.sub len p4))) with
          | nil => None
          | xs => Some (VROneOf xs)
          end
        else None in
      match rule with
      | Some vr =>
        with_tables ls (ls_formats ls) (ls_charts ls) (ls_merges ls)
          (put_validation (ls_validation ls) r vr) (ls_col_widths ls)
      | None => ls
      end
  end end.

(* "col,row,text" from [start]: the reference and the text. *)
Definition parse_cell_text (ln : PrimString.string) (start : int)
  : option (CellRef * PrimString.string) :=
  let len := PrimString.length ln in
  let fuel := S (nat_of_int len) in
  match parse_uint_field ln len start 44 fuel with
  | None => None
  | Some (col_z, p1) =>
    match parse_uint_field ln len p1 44 fuel with
    | None => None
    | Some (row_z, p2) =>
      if in_grid col_z row_z
      then Some (ref_of_z col_z row_z, PrimString.sub ln p2 (PrimInt63.sub len p2))
      else None
    end
  end.

(* X=col,row,text *)
Definition load_overlay_line (ls : loop_state) (ln : PrimString.string)
  : loop_state :=
  match parse_cell_text ln 2 with
  | Some (r, txt) => put_overlay ls r txt
  | None => ls
  end.

(* S=<idx> *)
Definition load_switch_line (ls : loop_state) (ln : PrimString.string)
  : loop_state :=
  let len := PrimString.length ln in
  match parse_uint_aux (S (nat_of_int len)) ln len 2 0%Z false with
  | Some (idx, _) =>
    if andb (Z.leb 0 idx) (Z.ltb idx 16) then switch_to_sheet ls (Uint63.of_Z idx)
    else ls
  | None => ls
  end.

(* N=<name> *)
Definition load_name_line (ls : loop_state) (ln : PrimString.string)
  : loop_state :=
  do_rename_sheet ls (PrimString.sub ln 2 (PrimInt63.sub (PrimString.length ln) 2)).

(* P=<idx>: sheet idx is protected. *)
Definition load_protect_line (ls : loop_state) (ln : PrimString.string)
  : loop_state :=
  let len := PrimString.length ln in
  match parse_uint_aux (S (nat_of_int len)) ln len 2 0%Z false with
  | Some (idx, _) =>
    let k := Uint63.of_Z idx in
    if andb (Z.ltb idx 16) (negb (mem_int (ls_protected ls) k))
    then with_protected ls (k :: ls_protected ls)
    else ls
  | None => ls
  end.

(* A directive line other than V=, by its first character. *)
Definition load_directive (ls : loop_state) (c : int) (ln : PrimString.string)
  : loop_state :=
  if PrimInt63.eqb c 83 then load_switch_line ls ln
  else if PrimInt63.eqb c 78 then load_name_line ls ln
  else if PrimInt63.eqb c 70 then load_format_line ls ln
  else if PrimInt63.eqb c 77 then load_merge_line ls ln
  else if PrimInt63.eqb c 67 then load_chart_line ls ln
  else if PrimInt63.eqb c 82 then load_seed_line ls ln
  else if PrimInt63.eqb c 87 then load_width_line ls ln
  else if PrimInt63.eqb c 90 then load_freeze_line ls ln
  else if PrimInt63.eqb c 68 then load_validation_line ls ln
  else if PrimInt63.eqb c 88 then load_overlay_line ls ln
  else if PrimInt63.eqb c 84 then load_chart_text_line ls ln 0
  else if PrimInt63.eqb c 85 then load_chart_text_line ls ln 1
  else if PrimInt63.eqb c 89 then load_chart_text_line ls ln 2
  else if PrimInt63.eqb c 75 then load_comment_line ls ln
  else if PrimInt63.eqb c 80 then load_protect_line ls ln
  else if PrimInt63.eqb c 81 then load_cond_line ls ln
  else ls.

(* A cell line "col,row,text".  Text that makes a cell is written to
   the current sheet; text that does not becomes its pending input.
   Validation rules do not apply, since they govern typing. *)
Definition load_cell_line (st : load_state) (ln : PrimString.string)
  : load_step :=
  match parse_cell_text ln 0 with
  | None => LoadNext st
  | Some (r, txt) =>
    match cell_of_text (ls_seed (ld_ls st)) r txt with
    | Some c => LoadCell (cell_index r) c
    | None => LoadNext (with_ls st (put_overlay (ld_ls st) r txt))
    end
  end.

(* V=<n> *)
Definition load_version_line (st : load_state) (ln : PrimString.string)
  : load_state :=
  let len := PrimString.length ln in
  match parse_uint_aux (S (nat_of_int len)) ln len 2 0%Z false with
  | Some (v, _) => mkLoad v (Z.ltb save_format_version v) (ld_ls st)
  | None => st
  end.

(* One line of a save file, without its line feed.  A carriage return
   left by CRLF line ends is dropped.  Comment lines start with '#';
   E= lines of earlier versions held formula-bar text and are
   skipped. *)
Definition load_line (st : load_state) (raw : PrimString.string) : load_step :=
  let rlen := PrimString.length raw in
  let raw' :=
    if andb (PrimInt63.ltb 0 rlen)
            (PrimInt63.eqb (char_to_int (PrimString.get raw (PrimInt63.sub rlen 1))) 13)
    then PrimString.sub raw 0 (PrimInt63.sub rlen 1) else raw in
  let ln := if Z.leb 4%Z (ld_version st) then unescape_line raw' else raw' in
  let len := PrimString.length ln in
  if PrimInt63.eqb len 0 then LoadNext st
  else if is_digit (PrimString.get ln 0) then load_cell_line st ln
  else if negb (andb (PrimInt63.ltb 1 len)
                     (PrimInt63.eqb (char_to_int (PrimString.get ln 1)) 61))
  then LoadNext st
  else
    let c := char_to_int (PrimString.get ln 0) in
    if PrimInt63.eqb c 86 then LoadNext (load_version_line st ln)
    else LoadNext (with_ls st (load_directive (ld_ls st) c ln)).

Fixpoint find_eol_aux (txt : PrimString.string) (len i : int) (fuel : nat)
  : int :=
  match fuel with
  | O => i
  | S fuel' =>
    if PrimInt63.ltb i len then
      if PrimInt63.eqb (char_to_int (PrimString.get txt i)) 10
      then i else find_eol_aux txt len (PrimInt63.add i 1) fuel'
    else i
  end.

Fixpoint load_run_aux (st : load_state) (txt : PrimString.string)
    (len i : int) (fuel : nat) : load_state :=
  match fuel with
  | O => st
  | S fuel' =>
    if orb (ld_stop st) (PrimInt63.leb len i) then st
    else
      let eol := find_eol_aux txt len i (S (nat_of_int len)) in
      let line := PrimString.sub txt i (PrimInt63.sub eol i) in
      load_run_aux (apply_load_step st (load_line st line)) txt len
        (PrimInt63.add eol 1) fuel'
  end.

(* Every line of [txt] through [load_line], stopping at a version line
   newer than [save_format_version].  The extraction runs the lines in
   a loop that writes cells into the sheet in place. *)
Definition load_run (st : load_state) (txt : PrimString.string) : load_state :=
  let len := PrimString.length txt in
  load_run_aux st txt len 0 (S (nat_of_int len)).

Crane Extract Inlined Constant load_run =>
  "::load_helpers::run_lines(%a0, %a1, [](const auto& _st, const std::string& _line) { return ::SaveLoad::load_line(_st, _line); })"
  From "load_helpers.h".

(* The workbook a save file describes, as document [path].  Loading
   starts from an empty workbook with the view settings of [ls], so
   every sheet, name, cell and table comes from the file.  It opens on
   the sheet the file lists last, unmodified and with no undo
   history. *)
Definition load_text (ls : loop_state) (content path : PrimString.string)
  : loop_state :=
  let fresh :=
    {| ls_sheet := new_sheet;
       ls_selected := None;
       ls_fbar_text := "";
       ls_edit_buf := nil;
       ls_parse_errs := nil;
       ls_undo := nil;
       ls_redo := nil;
       ls_formats := nil;
       ls_other_sheets := nil;
       ls_active := 0;
       ls_charts := nil;
       ls_merges := nil;
       ls_sheet_names := default_sheet_names;
       ls_show_formulas := ls_show_formulas ls;
       ls_zoom := ls_zoom ls;
       ls_auto_recalc := ls_auto_recalc ls;
       ls_seed := default_seed;
       ls_validation := nil;
       ls_col_widths := nil;
       ls_freeze := (0, 0);
       ls_named_ranges := nil;
       ls_comments := nil;
       ls_filters := nil;
       ls_sel_extent := None;
       ls_dirty := false;
       ls_path := path;
       ls_protected := nil;
       ls_cond := nil;
       ls_notice := "";
       ls_rev := ls_rev ls |} in
  let l := ld_ls (load_run (mkLoad 1%Z false fresh) content) in
  {| ls_sheet := ls_sheet l;
     ls_selected := None;
     ls_fbar_text := "";
     ls_edit_buf := ls_edit_buf l;
     ls_parse_errs := ls_parse_errs l;
     ls_undo := nil;
     ls_redo := nil;
     ls_formats := ls_formats l;
     ls_other_sheets := ls_other_sheets l;
     ls_active := ls_active l;
     ls_charts := ls_charts l;
     ls_merges := ls_merges l;
     ls_sheet_names := ls_sheet_names l;
     ls_show_formulas := ls_show_formulas l;
     ls_zoom := ls_zoom l;
     ls_auto_recalc := ls_auto_recalc l;
     ls_seed := ls_seed l;
     ls_validation := ls_validation l;
     ls_col_widths := ls_col_widths l;
     ls_freeze := ls_freeze l;
     ls_named_ranges := ls_named_ranges l;
     ls_comments := ls_comments l;
     ls_filters := ls_filters l;
     ls_sel_extent := None;
     ls_dirty := false;
     ls_path := path;
     ls_protected := ls_protected l;
     ls_cond := ls_cond l;
     ls_notice := "";
     ls_rev := Z.add (ls_rev ls) 1 |}.

Theorem load_text_is_clean : forall ls content path,
  ls_dirty (load_text ls content path) = false
  /\ ls_undo (load_text ls content path) = nil
  /\ ls_redo (load_text ls content path) = nil
  /\ ls_path (load_text ls content path) = path.
Proof. intros. unfold load_text. simpl. repeat split. Qed.

(* ----- Document files ---------------------------------------------- *)

(* The autosave snapshot of document [path]. *)
Definition autosave_of (path : PrimString.string) : PrimString.string :=
  PrimString.cat path ".autosave".

(* When the document's autosave is newer than the document itself (a
   crash or kill landed between saves), arm the recovery prompt. *)
Definition startup_check (ls : loop_state) : itree imguiE loop_state :=
  rec <- file_newer (autosave_of (ls_path ls)) (ls_path ls) ;;
  (if rec then modal_open "Recover autosave?" else Ret tt) ;;
  Ret ls.

(* Read document [path] into the workbook.  The document must be
   readable and not open in another instance; otherwise a prompt says
   so and the workbook stays as it is. *)
Definition do_load_from (ls : loop_state) (path : PrimString.string)
  : itree imguiE loop_state :=
  res <- file_read path ;;
  let '(content, ok) := res in
  if negb ok then modal_open "Could not open" ;; Ret ls
  else
    locked <- file_lock path ;;
    if negb locked then modal_open "File in use" ;; Ret ls
    else
      (if str_eqb path (ls_path ls) then Ret tt
       else file_unlock (ls_path ls)) ;;
      recent_record path ;;
      startup_check (load_text ls content path).

(* Open document [path]; with unsaved changes the "Open file" prompt
   asks first and the path waits until it is answered. *)
Definition request_open (ls : loop_state) (path : PrimString.string)
  : itree imguiE loop_state :=
  if ls_dirty ls then
    pending_open_set path ;;
    modal_open "Open file" ;;
    Ret ls
  else do_load_from ls path.

Definition do_load (ls : loop_state) : itree imguiE loop_state :=
  request_open ls (ls_path ls).

(* Write the workbook to [path], which becomes the document.  The
   workbook stays dirty, and a prompt reports it, when the file is open
   in another instance or the write fails. *)
Definition do_save_to (ls : loop_state) (path : PrimString.string)
  : itree imguiE loop_state :=
  locked <- file_lock path ;;
  if negb locked then modal_open "File in use" ;; Ret ls
  else
    ok <- file_save_atomic path (build_save_string ls) ;;
    if ok then
      (if str_eqb path (ls_path ls) then Ret tt
       else file_unlock (ls_path ls)) ;;
      recent_record path ;;
      file_delete (autosave_of (ls_path ls)) ;;
      Ret (set_dirty (set_path ls path) false)
    else
      (if str_eqb path (ls_path ls) then Ret tt else file_unlock path) ;;
      modal_open "Save failed" ;;
      Ret ls.

Definition do_save (ls : loop_state) : itree imguiE loop_state :=
  do_save_to ls (ls_path ls).

(* Save under the path typed in the formula bar, or the current
   document when the bar is blank. *)
Definition do_save_as (ls : loop_state) : itree imguiE loop_state :=
  let path :=
    if all_whitespace (ls_fbar_text ls) then ls_path ls
    else ls_fbar_text ls in
  do_save_to ls path.

(* Every 30 seconds a dirty workbook is written to its autosave file.
   The workbook stays dirty: only a save to the document counts. *)
Definition do_autosave (ls : loop_state) : itree imguiE loop_state :=
  due <- autosave_due ;;
  (if andb due (ls_dirty ls)
   then _ <- file_save_atomic (autosave_of (ls_path ls)) (build_save_string ls) ;;
        Ret tt
   else Ret tt) ;;
  Ret ls.

(* Load the autosave in place of the document it belongs to; the
   result differs from the file on disk, so it is dirty. *)
Definition do_recover_autosave (ls : loop_state) : itree imguiE loop_state :=
  res <- file_read (autosave_of (ls_path ls)) ;;
  let '(content, ok) := res in
  if ok then Ret (set_dirty (load_text ls content (ls_path ls)) true)
  else Ret ls.

(* ----- Export / import ----------------------------------------------- *)

Definition csv_path : PrimString.string := "rocqsheet.csv".
Definition html_path : PrimString.string := "rocqsheet.html".

(* Export the active sheet as CSV to the path typed in the formula bar,
   or "rocqsheet.csv" when it is blank. *)
Definition do_export_csv (ls : loop_state) : itree imguiE loop_state :=
  let path :=
    if all_whitespace (ls_fbar_text ls) then csv_path
    else ls_fbar_text ls in
  ok <- file_save_atomic path (to_csv (ls_sheet ls)) ;;
  (if ok then Ret tt else modal_open "Save failed") ;;
  Ret ls.

(* Import a CSV file into the active sheet at the selected cell (A1
   when nothing is selected), as one undoable edit.  Same path
   convention as the export. *)
Definition do_import_csv (ls : loop_state) : itree imguiE loop_state :=
  let path :=
    if all_whitespace (ls_fbar_text ls) then csv_path
    else ls_fbar_text ls in
  res <- file_read path ;;
  let '(content, ok) := res in
  if ok then
    let anchor :=
      match ls_selected ls with
      | Some r => r
      | None => mkRef 0 0
      end in
    Ret (commit_doc ls "import csv"
           (doc_cells ls (csv_import content (ls_sheet ls) anchor)
              (ls_edit_buf ls) (ls_parse_errs ls)))
  else modal_open "Could not open" ;; Ret ls.

(* Export the active sheet as HTML; same path convention. *)
Definition do_export_html (ls : loop_state) : itree imguiE loop_state :=
  let path :=
    if all_whitespace (ls_fbar_text ls) then html_path
    else ls_fbar_text ls in
  ok <- file_save_atomic path (to_html ls) ;;
  (if ok then Ret tt else modal_open "Save failed") ;;
  Ret ls.

(* Apply the Find / Replace prompt's pair.  Both fields must be
   integer literals; otherwise nothing changes. *)
Definition do_replace_pair (ls : loop_state)
    (ftxt ttxt : PrimString.string) : loop_state :=
  match parse_int_literal ftxt, parse_int_literal ttxt with
  | Some f, Some t => do_replace ls f t
  | _, _ => ls
  end.

(* ----- Prompts ----------------------------------------------------- *)

(* Open a call of function [name] at the formula bar's cursor, and hand
   the formula bar the keyboard with its cursor inside the call. *)
Definition do_insert_function (ls : loop_state) (name : PrimString.string)
  : itree imguiE loop_state :=
  pos <- fbar_cursor (ls_fbar_text ls) ;;
  let '(txt, after) := insert_call (ls_fbar_text ls) pos name in
  fbar_focus after ;;
  Ret (update_fbar ls txt).

(* Goal Seek from the dialog's texts, its outcome shown in a notice. *)
Definition run_goal_seek (ls : loop_state)
    (set_txt to_txt by_txt : PrimString.string) : itree imguiE loop_state :=
  let r := do_goal_seek ls set_txt to_txt by_txt in
  modal_open_with "Goal Seek result" (snd r) ;;
  Ret (fst r).

(* A chart from the New Chart dialog's answers; a range that names no
   range leaves the workbook alone and says so in a notice. *)
Definition run_add_chart (ls : loop_state) (range : PrimString.string)
    (kind : Z) (title xlabel ylabel : PrimString.string)
  : itree imguiE loop_state :=
  match do_add_chart ls range (chart_kind_of_z kind) title xlabel ylabel with
  | Some l => Ret l
  | None =>
    modal_open_with "New Chart result"
      "Give the range as two cells around a colon, such as A1:D1, or as one cell." ;;
    Ret ls
  end.

(* A comment from the Comment dialog, signed with the user's name and
   the time, added to the active cell's thread. *)
Definition run_add_comment (ls : loop_state) (text : PrimString.string)
  : itree imguiE loop_state :=
  author <- user_name ;;
  t <- time_now ;;
  Ret (do_add_comment ls author t text).

(* The active cell's thread as the Comment dialog shows it. *)
Definition active_thread_text (ls : loop_state) : PrimString.string :=
  match ls_selected ls with
  | Some r => thread_text (thread_of (ls_comments ls) r)
  | None => ""
  end.

(* What the Conditional Formatting dialog asked for: on action 1 the
   rule its fields describe added, on action 2 + k the active sheet's
   rule k deleted. *)
Definition apply_cond_action (ls : loop_state) (act : Z)
    (f : PrimString.string * (Z * (PrimString.string * (Z * (Z * bool)))))
  : loop_state :=
  let '(range, f1) := f in
  let '(op, f2) := f1 in
  let '(value, f3) := f2 in
  let '(color, f4) := f3 in
  let '(fill, bold) := f4 in
  if Z.eqb act 1%Z then do_add_cond ls range op value color fill bold
  else if Z.ltb 1%Z act then do_delete_cond ls (Z.to_nat (Z.sub act 2%Z))
  else ls.

(* The notice a refused action left, opened once, and the notice
   window itself. *)
Definition show_notice (n : PrimString.string) : itree imguiE unit :=
  (if PrimInt63.eqb (PrimString.length n) 0 then Ret tt
   else modal_open_with "Notice" n) ;;
  modal_notice "Notice".

Definition clear_notice (ls : loop_state) : loop_state := with_notice ls "".

(* Per-frame modal pump.  Renders every registered modal; the active
   one (armed through [modal_open]) draws and reports the user's
   answer on its commit frame. *)
Definition render_modals (ls_in : loop_state) : itree imguiE loop_state :=
  show_notice (ls_notice ls_in) ;;
  let ls := clear_notice ls_in in
  res <- modal_find_replace ;;
  let '(done, ft) := res in
  let '(ftxt, ttxt) := ft in
  (* Monadic bind rather than a bare [let .. := if ..]: loop_state
     has no default constructor, so a declare-then-assign extraction
     does not compile. *)
  ls0 <- (if done then Ret (do_replace_pair ls ftxt ttxt) else Ret ls) ;;
  rn <- modal_text_prompt "Rename Sheet" "New name" ;;
  let '(rdone, rname) := rn in
  ls0b <- (if rdone then Ret (do_rename_sheet ls0 rname) else Ret ls0) ;;
  vr <- modal_text_prompt "Validation Rule" "lo..hi or a|b|c (empty clears)" ;;
  let '(vdone, vtxt) := vr in
  ls0c <- (if vdone then Ret (do_set_validation ls0b vtxt) else Ret ls0b) ;;
  cw <- modal_text_prompt "Column Width" "Width in px (20-600)" ;;
  let '(wdone, wtxt) := cw in
  ls0d <- (if wdone then Ret (do_set_col_width ls0c wtxt) else Ret ls0c) ;;
  fp <- function_picker catalogue ;;
  let '(fdone, fname) := fp in
  ls0e <- (if fdone then do_insert_function ls0d fname else Ret ls0d) ;;
  gs <- modal_goal_seek ;;
  let '(gdone, gtxt) := gs in
  let '(gset, grest) := gtxt in
  let '(gto, gby) := grest in
  ls0f <- (if gdone then run_goal_seek ls0e gset gto gby else Ret ls0e) ;;
  modal_notice "Goal Seek result" ;;
  nc <- modal_chart_wizard ;;
  let '(cdone, c1) := nc in
  let '(crange, c2) := c1 in
  let '(ckind, c3) := c2 in
  let '(ctitle, c4) := c3 in
  let '(cx, cy) := c4 in
  ls0g <- (if cdone then run_add_chart ls0f crange ckind ctitle cx cy
           else Ret ls0f) ;;
  modal_notice "New Chart result" ;;
  modal_notice "Open link" ;;
  cm <- modal_comment (active_thread_text ls0g) ;;
  let '(cmdone, cmtext) := cm in
  ls0h0 <- (if cmdone then run_add_comment ls0g cmtext else Ret ls0g) ;;
  ce <- cond_editor (rules_text (rules_of_sheet (ls_cond ls0h0) (ls_active ls0h0))) ;;
  let '(cact, cfields) := ce in
  let ls0h := apply_cond_action ls0h0 cact cfields in
  (* Crash recovery: OK loads the autosave, Cancel retires it. *)
  rec <- modal_confirm "Recover autosave?"
           "An autosave newer than the last save exists. Load it?" ;;
  ls1 <- (if Z.eqb rec 1%Z then do_recover_autosave ls0h else Ret ls0h) ;;
  (if Z.eqb rec 2%Z then file_delete (autosave_of (ls_path ls1)) else Ret tt) ;;
  (* Opening another file over unsaved changes.  Save-and-open opens
     only when the save went through; discard-and-open retires the
     autosave of the changes being discarded. *)
  op <- modal_confirm3 "Open file"
          "Save your changes before opening another file?"
          "Save and open" "Discard and open" "Cancel" ;;
  ls1b <- (if Z.eqb op 1%Z
           then l <- do_save ls1 ;;
                (if ls_dirty l then Ret l
                 else p <- pending_open_get ;; do_load_from l p)
           else if Z.eqb op 2%Z
           then file_delete (autosave_of (ls_path ls1)) ;;
                p <- pending_open_get ;;
                do_load_from ls1 p
           else Ret ls1) ;;
  (* Information prompts; either button dismisses them. *)
  _ <- modal_confirm "File in use"
         "That file is open in another Rocqsheet window." ;;
  _ <- modal_confirm "Could not open" "The file could not be read." ;;
  _ <- modal_confirm "Save failed" "The file could not be written." ;;
  (* Save-before-exit.  Save-and-close closes only when the save went
     through; discard-and-close retires the autosave and closes;
     keep-editing does nothing. *)
  ans <- modal_confirm3 "Unsaved changes"
           "Save your changes before closing?"
           "Save and close" "Discard and close" "Keep editing" ;;
  (if Z.eqb ans 1%Z
   then l <- do_save ls1b ;;
        (if ls_dirty l then Ret tt else set_should_close true) ;;
        Ret l
   else if Z.eqb ans 2%Z
   then file_delete (autosave_of (ls_path ls1b)) ;;
        set_should_close true ;;
        Ret (set_dirty ls1b false)
   else Ret ls1b).

