(* Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License. *)
(* Edits of the selected range: clearing it, filling down or right
   from its first row or column, sorting its rows by the active cell's
   column, painting the active cell's format over it, and bold on or
   off across it.  Each is one undoable edit. *)

From Corelib Require Import PrimString PrimInt63 PrimFloat.
From Stdlib Require Import List BinInt.
From Stdlib.Numbers.Cyclic.Int63 Require Import Uint63.
From Crane Require Extraction.
From Crane Require Import Mapping.NatIntStd Mapping.ZInt.
From Rocqsheet Require Import Rocqsheet.
From Rocqsheet Require Import Formatting.
From Rocqsheet Require Import Shift.
From Rocqsheet Require Import State.
From Rocqsheet Require Import Edit.
Import ListNotations.
Import Rocqsheet.

Open Scope int63_scope.
Local Open Scope pstring_scope.

(* ----- A rectangle of cells ----------------------------------------- *)

Fixpoint map_rect_cols (f : CellRef -> Cell) (row c hc : int) (fuel : nat)
    (acc : Sheet) : Sheet :=
  match fuel with
  | O => acc
  | S fuel' =>
    if PrimInt63.ltb hc c then acc
    else
      let r := mkRef c row in
      map_rect_cols f row (PrimInt63.add c 1) hc fuel' (set_cell acc r (f r))
  end.

Fixpoint map_rect_rows (f : CellRef -> Cell) (lc hc row hr : int)
    (fuel : nat) (acc : Sheet) : Sheet :=
  match fuel with
  | O => acc
  | S fuel' =>
    if PrimInt63.ltb hr row then acc
    else
      map_rect_rows f lc hc (PrimInt63.add row 1) hr fuel'
        (map_rect_cols f row lc hc 300 acc)
  end.

(* [s] with each cell [r] of the rectangle [tl:br] replaced by [f r].
   The extraction runs the same walk as a loop over one copy of the
   sheet. *)
Definition sheet_map_rect (s : Sheet) (tl br : CellRef)
    (f : CellRef -> Cell) : Sheet :=
  map_rect_rows f (cell_col_of tl) (cell_col_of br)
    (cell_row_of tl) (cell_row_of br) 300 s.

Crane Extract Inlined Constant sheet_map_rect =>
  "::sheet_helpers::map_rect(%a0, %a1, %a2, ::Rocqsheet::NUM_COLS, %a3)"
  From "sheet_helpers.h".

(* The entries of a cell-keyed table outside the rectangle [tl:br]. *)
Fixpoint drop_keyed_in_rect {A : Type} (tl br : CellRef)
    (xs : list (CellRef * A)) : list (CellRef * A) :=
  match xs with
  | nil => nil
  | (r, v) :: rest =>
    if rect_contains tl br r then drop_keyed_in_rect tl br rest
    else (r, v) :: drop_keyed_in_rect tl br rest
  end.

Fixpoint drop_refs_in_rect (tl br : CellRef) (xs : list CellRef)
    : list CellRef :=
  match xs with
  | nil => nil
  | r :: rest =>
    if rect_contains tl br r then drop_refs_in_rect tl br rest
    else r :: drop_refs_in_rect tl br rest
  end.

(* ----- Clear ------------------------------------------------------- *)

(* Delete: every cell of the selection emptied, with its pending
   input. *)
Definition do_clear_selection (ls : loop_state) : loop_state :=
  match selection_rect ls with
  | None => ls
  | Some (tl, br) =>
    commit_doc ls "clear cells"
      (doc_cells ls (sheet_map_rect (ls_sheet ls) tl br (fun _ => CEmpty))
         (drop_keyed_in_rect tl br (ls_edit_buf ls))
         (drop_refs_in_rect tl br (ls_parse_errs ls)))
  end.

(* ----- Fill -------------------------------------------------------- *)

(* A cell copied [dc] columns and [dr] rows away: a formula's
   references move with it. *)
Definition offset_cell (dc dr : int) (c : Cell) : Cell :=
  match c with
  | CForm e => CForm (offset_refs dc dr e)
  | _ => c
  end.

(* Fill Down: each cell below the selection's first row becomes a copy
   of the first row's cell in its column. *)
Definition do_fill_down (ls : loop_state) : loop_state :=
  match selection_rect ls with
  | None => ls
  | Some (tl, br) =>
    let r0 := cell_row_of tl in
    if PrimInt63.leb (cell_row_of br) r0 then ls
    else
      let s := ls_sheet ls in
      let tgt := mkRef (cell_col_of tl) (PrimInt63.add r0 1) in
      commit_doc ls "fill down"
        (doc_cells ls
           (sheet_map_rect s tgt br
              (fun r => offset_cell 0 (PrimInt63.sub (cell_row_of r) r0)
                          (get_cell s (mkRef (cell_col_of r) r0))))
           (drop_keyed_in_rect tgt br (ls_edit_buf ls))
           (drop_refs_in_rect tgt br (ls_parse_errs ls)))
  end.

(* Fill Right: each cell right of the selection's first column becomes
   a copy of the first column's cell in its row. *)
Definition do_fill_right (ls : loop_state) : loop_state :=
  match selection_rect ls with
  | None => ls
  | Some (tl, br) =>
    let c0 := cell_col_of tl in
    if PrimInt63.leb (cell_col_of br) c0 then ls
    else
      let s := ls_sheet ls in
      let tgt := mkRef (PrimInt63.add c0 1) (cell_row_of tl) in
      commit_doc ls "fill right"
        (doc_cells ls
           (sheet_map_rect s tgt br
              (fun r => offset_cell (PrimInt63.sub (cell_col_of r) c0) 0
                          (get_cell s (mkRef c0 (cell_row_of r)))))
           (drop_keyed_in_rect tgt br (ls_edit_buf ls))
           (drop_refs_in_rect tgt br (ls_parse_errs ls)))
  end.

(* ----- Sort -------------------------------------------------------- *)

(* What a row sorts by: its key cell's value. *)
Inductive sort_key : Type :=
  | SKNum : PrimFloat.float -> sort_key
  | SKText : PrimString.string -> sort_key
  | SKBool : bool -> sort_key
  | SKErr : sort_key
  | SKEmpty : sort_key.

Definition value_key (v : EvalResult) : sort_key :=
  match v with
  | EVal z => SKNum (float_of_z z)
  | EFVal f => SKNum f
  | EValS t => SKText (str_lower t)
  | EValB b => SKBool b
  | EErr => SKErr
  | EFuel => SKErr
  end.

Definition cell_key (s : Sheet) (r : CellRef) : sort_key :=
  match get_cell s r with
  | CEmpty => SKEmpty
  | CLit z => SKNum (float_of_z z)
  | CFloat f => SKNum f
  | CStr t => SKText (str_lower t)
  | CBool b => SKBool b
  | CDate d => SKNum (float_of_z d)
  | CForm _ => value_key (eval_cell DEFAULT_FUEL s r)
  end.

Definition key_rank (k : sort_key) : Z :=
  match k with
  | SKNum _ => 0%Z
  | SKText _ => 1%Z
  | SKBool _ => 2%Z
  | SKErr => 3%Z
  | SKEmpty => 4%Z
  end.

(* Ascending order: numbers by value, then text case-insensitively,
   then FALSE before TRUE, then errors. *)
Definition key_lt (a b : sort_key) : bool :=
  match a, b with
  | SKNum x, SKNum y => PrimFloat.ltb x y
  | SKText x, SKText y =>
    match PrimString.compare x y with Lt => true | _ => false end
  | SKBool x, SKBool y => andb (negb x) y
  | _, _ => Z.ltb (key_rank a) (key_rank b)
  end.

(* Whether a row with key [a] goes before one with key [b]; empty keys
   go last in both directions. *)
Definition sort_before (desc : bool) (a b : sort_key) : bool :=
  match a, b with
  | SKEmpty, _ => false
  | _, SKEmpty => true
  | _, _ => if desc then key_lt b a else key_lt a b
  end.

(* Insertion of [x] before the first row it does not follow, so rows
   with equal keys keep their order. *)
Fixpoint insert_row (desc : bool) (x : sort_key * int)
    (xs : list (sort_key * int)) : list (sort_key * int) :=
  match xs with
  | nil => [x]
  | y :: ys =>
    if sort_before desc (fst y) (fst x) then y :: insert_row desc x ys
    else x :: y :: ys
  end.

Fixpoint sort_rows (desc : bool) (xs : list (sort_key * int))
    : list (sort_key * int) :=
  match xs with
  | nil => nil
  | x :: rest => insert_row desc x (sort_rows desc rest)
  end.

Fixpoint row_keys (s : Sheet) (kc row hr : int) (fuel : nat)
    : list (sort_key * int) :=
  match fuel with
  | O => nil
  | S fuel' =>
    if PrimInt63.ltb hr row then nil
    else (cell_key s (mkRef kc row), row)
           :: row_keys s kc (PrimInt63.add row 1) hr fuel'
  end.

(* [acc] with entry [i] the source row of the [i]-th sorted row. *)
Fixpoint src_rows (xs : list (sort_key * int)) (i : int)
    (acc : PrimArray.array int) : PrimArray.array int :=
  match xs with
  | nil => acc
  | (_, sr) :: rest =>
    src_rows rest (PrimInt63.add i 1) (PrimArray.set acc i sr)
  end.

(* [acc] with entry [sr - r0] the row that source row [sr] moves to,
   the sorted rows landing from row [t] on. *)
Fixpoint dst_rows (xs : list (sort_key * int)) (t r0 : int)
    (acc : PrimArray.array int) : PrimArray.array int :=
  match xs with
  | nil => acc
  | (_, sr) :: rest =>
    dst_rows rest (PrimInt63.add t 1) r0
      (PrimArray.set acc (PrimInt63.sub sr r0) t)
  end.

(* Where the sort moves the cell [r]: inside the rectangle [tl:br] its
   row's destination, outside it nowhere. *)
Definition sort_move (tl br : CellRef) (r0 : int)
    (dst : PrimArray.array int) (r : CellRef) : CellRef :=
  if rect_contains tl br r
  then mkRef (cell_col_of r) (PrimArray.get dst (PrimInt63.sub (cell_row_of r) r0))
  else r.

Fixpoint remap_keyed {A : Type} (g : CellRef -> CellRef)
    (xs : list (CellRef * A)) : list (CellRef * A) :=
  match xs with
  | nil => nil
  | (r, v) :: rest => (g r, v) :: remap_keyed g rest
  end.

Fixpoint remap_refs (g : CellRef -> CellRef) (xs : list CellRef)
    : list CellRef :=
  match xs with
  | nil => nil
  | r :: rest => g r :: remap_refs g rest
  end.

(* Sort the selection's rows by the active cell's column, ascending,
   or descending with [desc].  Rows with equal keys keep their order.
   A formula moves with its row, its references moving as on a copy;
   pending input, formats and validation rules move with their
   cells. *)
Definition do_sort (desc : bool) (ls : loop_state) : loop_state :=
  match ls_selected ls, selection_rect ls with
  | Some a, Some (tl, br) =>
    let r0 := cell_row_of tl in
    let hr := cell_row_of br in
    if PrimInt63.leb hr r0 then ls
    else
      let s := ls_sheet ls in
      let sorted := sort_rows desc (row_keys s (cell_col_of a) r0 hr 300) in
      let n := PrimInt63.add (PrimInt63.sub hr r0) 1 in
      let src := src_rows sorted 0 (PrimArray.make n r0) in
      let dst := dst_rows sorted r0 r0 (PrimArray.make n r0) in
      let move := sort_move tl br r0 dst in
      commit_doc ls (if desc then "sort descending" else "sort ascending")
        {| ue_sheet :=
             sheet_map_rect s tl br
               (fun r =>
                  let sr := PrimArray.get src (PrimInt63.sub (cell_row_of r) r0) in
                  offset_cell 0 (PrimInt63.sub (cell_row_of r) sr)
                    (get_cell s (mkRef (cell_col_of r) sr)));
           ue_edit_buf := remap_keyed move (ls_edit_buf ls);
           ue_parse_errs := remap_refs move (ls_parse_errs ls);
           ue_formats := remap_keyed move (ls_formats ls);
           ue_charts := ls_charts ls;
           ue_merges := ls_merges ls;
           ue_validation := remap_keyed move (ls_validation ls);
           ue_col_widths := ls_col_widths ls;
           ue_named_ranges := ls_named_ranges ls;
           ue_desc := "" |}
  | _, _ => ls
  end.

(* ----- Formats ------------------------------------------------------ *)

Fixpoint rect_formats_cols (g : CellRef -> CellFormat) (row c hc : int)
    (fuel : nat) (acc : FormatMap) : FormatMap :=
  match fuel with
  | O => acc
  | S fuel' =>
    if PrimInt63.ltb hc c then acc
    else
      let r := mkRef c row in
      let f := g r in
      rect_formats_cols g row (PrimInt63.add c 1) hc fuel'
        (if format_is_default f then acc else (r, f) :: acc)
  end.

Fixpoint rect_formats_rows (g : CellRef -> CellFormat) (lc hc row hr : int)
    (fuel : nat) (acc : FormatMap) : FormatMap :=
  match fuel with
  | O => acc
  | S fuel' =>
    if PrimInt63.ltb hr row then acc
    else
      rect_formats_rows g lc hc (PrimInt63.add row 1) hr fuel'
        (rect_formats_cols g row lc hc 300 acc)
  end.

(* [fm] with the format of each cell [r] of the rectangle [tl:br] set
   to [g r]; a default format leaves no entry. *)
Definition set_rect_formats (tl br : CellRef) (g : CellRef -> CellFormat)
    (fm : FormatMap) : FormatMap :=
  rect_formats_rows g (cell_col_of tl) (cell_col_of br)
    (cell_row_of tl) (cell_row_of br) 300 (drop_keyed_in_rect tl br fm).

(* Paint Format: the active cell's format onto every selected cell. *)
Definition do_paint_format (ls : loop_state) : loop_state :=
  match ls_selected ls, selection_rect ls with
  | Some a, Some (tl, br) =>
    let f := lookup_format (ls_formats ls) a in
    commit_doc ls "paint format"
      (doc_formats ls (set_rect_formats tl br (fun _ => f) (ls_formats ls)))
  | _, _ => ls
  end.

(* Ctrl+B: bold across the selection, on unless the active cell is
   already bold. *)
Definition do_toggle_bold (ls : loop_state) : loop_state :=
  match ls_selected ls, selection_rect ls with
  | Some a, Some (tl, br) =>
    let fm := ls_formats ls in
    let b := negb (fmt_bold (lookup_format fm a)) in
    commit_doc ls (if b then "bold" else "not bold")
      (doc_formats ls
         (set_rect_formats tl br (fun r => with_bold (lookup_format fm r) b) fm))
  | _, _ => ls
  end.

(* ----- Checks -------------------------------------------------------- *)

(* An empty sheet with 3, 1, 2 in A1:A3 and =A<n>*10 beside each. *)
Definition times_ten (row : int) : Cell :=
  CForm (EMul (ERef (mkRef 0 row)) (EInt 10%Z)).

Definition range_test_state : loop_state :=
  let ls := switch_to_sheet initial_loop_state 2 in
  let s := set_cell new_sheet (mkRef 0 0) (CLit 3%Z) in
  let s := set_cell s (mkRef 0 1) (CLit 1%Z) in
  let s := set_cell s (mkRef 0 2) (CLit 2%Z) in
  let s := set_cell s (mkRef 1 0) (times_ten 0) in
  let s := set_cell s (mkRef 1 1) (times_ten 1) in
  let s := set_cell s (mkRef 1 2) (times_ten 2) in
  commit_doc ls "test" (doc_cells ls s nil nil).

Theorem fill_down_moves_references_smoke :
  let ls := do_fill_down (extend_selection
              (select_cell range_test_state (mkRef 1 0)) (mkRef 1 3)) in
  get_cell (ls_sheet ls) (mkRef 1 3)
  = CForm (EMul (ERef (mkRef 0 3)) (EInt 10%Z)).
Proof. vm_compute. reflexivity. Qed.

Theorem sort_ascending_moves_rows_smoke :
  let ls := do_sort false (extend_selection
              (select_cell range_test_state (mkRef 0 0)) (mkRef 1 2)) in
  (get_cell (ls_sheet ls) (mkRef 0 0), get_cell (ls_sheet ls) (mkRef 0 2),
   eval_cell DEFAULT_FUEL (ls_sheet ls) (mkRef 1 0))
  = (CLit 1%Z, CLit 3%Z, EVal 10%Z).
Proof. vm_compute. reflexivity. Qed.

Theorem clear_selection_empties_range_smoke :
  let ls := do_clear_selection (extend_selection
              (select_cell range_test_state (mkRef 0 0)) (mkRef 1 1)) in
  (get_cell (ls_sheet ls) (mkRef 1 1), get_cell (ls_sheet ls) (mkRef 0 2))
  = (CEmpty, CLit 2%Z).
Proof. vm_compute. reflexivity. Qed.
