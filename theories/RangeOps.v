(* Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License. *)
(* Edits of the selected range: clearing it, filling down or right
   from its first row or column, sorting its rows by the active cell's
   column, painting the active cell's format over it, bold on or off
   across it, and copy, cut and paste of it as tab-separated text.
   Each edit is one undoable step. *)

From Corelib Require Import PrimString PrimInt63 PrimFloat.
From Stdlib Require Import List BinInt.
From Stdlib.Numbers.Cyclic.Int63 Require Import Uint63.
From Crane Require Extraction.
From Crane Require Import Mapping.NatIntStd Mapping.ZInt.
From Crane Require Import Monads.ITree.
From Rocqsheet Require Import Rocqsheet.
From Rocqsheet Require Import ImGuiE.
From Rocqsheet Require Import Formatting.
From Rocqsheet Require Import NumberFormat.
From Rocqsheet Require Import Shift.
From Rocqsheet Require Import State.
From Rocqsheet Require Import Csv.
From Rocqsheet Require Import Edit.
Import ListNotations.
Import Rocqsheet.

Open Scope itree_scope.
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

(* ----- Drag-fill ----------------------------------------------------- *)
(* Dragging the fill handle at the selection's bottom-right corner to a
   cell below, above, right or left of the selection fills the rows or
   columns out to it.  Each column (for a fill up or down) or row (for
   a fill left or right) continues the selection's cells in it: a
   series of two or more integers with a constant step goes on with
   that step, and anything else repeats, a formula's references moving
   as a copy moves them. *)

(* The [count] cells of line [line] from place [start]: down column
   [line] when [down], else along row [line]. *)
Fixpoint line_cells (s : Sheet) (down : bool) (line start : int) (count : nat)
  : list Cell :=
  match count with
  | O => nil
  | S count' =>
    get_cell s (if down then mkRef line start else mkRef start line)
      :: line_cells s down line (PrimInt63.add start 1) count'
  end.

(* Whether [cs] holds integers alone, each exceeding the one before by
   [d]. *)
Fixpoint steps_by (cs : list Cell) (d : Z) : bool :=
  match cs with
  | CLit a :: rest =>
    match rest with
    | nil => true
    | CLit b :: _ => andb (Z.eqb (Z.sub b a) d) (steps_by rest d)
    | _ => false
    end
  | _ => false
  end.

(* The step of the series [cs] makes: two or more integers, each the
   one before plus the same step. *)
Definition series_step (cs : list Cell) : option Z :=
  match cs with
  | CLit a :: rest =>
    match rest with
    | CLit b :: _ => if steps_by cs (Z.sub b a) then Some (Z.sub b a) else None
    | _ => None
    end
  | _ => None
  end.

(* The cell a fill puts at [r], for a selection of [k] cells along each
   line starting at [tl]. *)
Definition fill_at (s : Sheet) (tl : CellRef) (k : nat) (down : bool)
    (r : CellRef) : Cell :=
  let line := if down then cell_col_of r else cell_row_of r in
  let start := if down then cell_row_of tl else cell_col_of tl in
  let pos := if down then cell_row_of r else cell_col_of r in
  let pat := line_cells s down line start k in
  let p := Z.sub (Uint63.to_Z pos) (Uint63.to_Z start) in
  match series_step pat, pat with
  | Some d, CLit a :: _ => CLit (Z.add a (Z.mul p d))
  | _, _ =>
    let i := Z.modulo p (Z.of_nat k) in
    let shift := Uint63.of_Z (Z.sub p i) in
    offset_cell (if down then 0 else shift) (if down then shift else 0)
      (nth (Z.to_nat i) pat CEmpty)
  end.

(* Fill the rectangle [ftl:fbr] from the selection [tl] of [k] cells a
   line, as one undo step, and select the selection and the fill. *)
Definition fill_into (ls : loop_state) (tl : CellRef) (k : nat) (down : bool)
    (ftl fbr utl ubr : CellRef) : loop_state :=
  let s := ls_sheet ls in
  select_rect
    (commit_doc ls "autofill"
       (doc_cells ls (sheet_map_rect s ftl fbr (fill_at s tl k down))
          (drop_keyed_in_rect ftl fbr (ls_edit_buf ls))
          (drop_refs_in_rect ftl fbr (ls_parse_errs ls))))
    utl ubr.

Definition span_nat (a b : int) : nat :=
  S (Z.to_nat (Uint63.to_Z (PrimInt63.sub b a))).

(* Drag-fill from the selection to the cell [t] the fill handle was
   dropped on: the rows below or above it, or else the columns right or
   left of it, out to [t].  A drop inside the selection fills
   nothing. *)
Definition do_autofill (ls : loop_state) (t : CellRef) : loop_state :=
  match selection_rect ls with
  | None => ls
  | Some (tl, br) =>
    let lc := cell_col_of tl in let hc := cell_col_of br in
    let lr := cell_row_of tl in let hr := cell_row_of br in
    let tc := cell_col_of t in let tr := cell_row_of t in
    if PrimInt63.ltb hr tr then
      fill_into ls tl (span_nat lr hr) true
        (mkRef lc (PrimInt63.add hr 1)) (mkRef hc tr) tl (mkRef hc tr)
    else if PrimInt63.ltb tr lr then
      fill_into ls tl (span_nat lr hr) true
        (mkRef lc tr) (mkRef hc (PrimInt63.sub lr 1)) (mkRef lc tr) br
    else if PrimInt63.ltb hc tc then
      fill_into ls tl (span_nat lc hc) false
        (mkRef (PrimInt63.add hc 1) lr) (mkRef tc hr) tl (mkRef tc hr)
    else if PrimInt63.ltb tc lc then
      fill_into ls tl (span_nat lc hc) false
        (mkRef tc lr) (mkRef (PrimInt63.sub lc 1) hr) (mkRef tc lr) br
    else ls
  end.

(* The fill handle's drop, when a fill drag ended this frame. *)
Definition render_fill_drop (ls : loop_state) : itree imguiE loop_state :=
  d <- fill_drop ;;
  let '(dropped, at_) := d in
  let '(c, r) := at_ in
  Ret (if dropped then do_autofill ls (mkRef c r) else ls).

Definition fill_test_state : loop_state :=
  let s := set_cell new_sheet (mkRef 0 2) (CLit 5%Z) in
  let s := set_cell s (mkRef 0 3) (CLit 7%Z) in
  let s := set_cell s (mkRef 1 2) (CStr "x") in
  let s := set_cell s (mkRef 1 3) (CStr "y") in
  let s := set_cell s (mkRef 2 2) (CForm (EAdd (ERef (mkRef 0 2)) (EInt 1%Z))) in
  let ls := commit_doc initial_loop_state "test" (doc_cells initial_loop_state s nil nil) in
  extend_selection (select_cell ls (mkRef 0 2)) (mkRef 2 3).

(* Down to row 6: the series 5, 7 goes on, x, y repeats, and the
   formula's reference moves two rows a repeat. *)
Theorem autofill_down_smoke :
  let ls := do_autofill fill_test_state (mkRef 0 5) in
  map (fun r => get_cell (ls_sheet ls) r)
      [mkRef 0 4; mkRef 0 5; mkRef 1 4; mkRef 1 5; mkRef 2 4]
  = [CLit 9%Z; CLit 11%Z; CStr "x"; CStr "y";
     CForm (EAdd (ERef (mkRef 0 4)) (EInt 1%Z))].
Proof. vm_compute. reflexivity. Qed.

(* Up to row 1: the series runs back to 1, 3. *)
Theorem autofill_up_smoke :
  let ls := do_autofill fill_test_state (mkRef 0 0) in
  (get_cell (ls_sheet ls) (mkRef 0 0), get_cell (ls_sheet ls) (mkRef 0 1))
  = (CLit 1%Z, CLit 3%Z).
Proof. vm_compute. reflexivity. Qed.

(* A drop inside the selection fills nothing. *)
Theorem autofill_inside_smoke :
  ls_undo (do_autofill fill_test_state (mkRef 1 3)) = ls_undo fill_test_state.
Proof. vm_compute. reflexivity. Qed.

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
  | CHyperlink t _ => SKText (str_lower t)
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
      commit_meta ls (if desc then "sort descending" else "sort ascending")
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
           ue_comments := remap_keyed move (ls_comments ls);
           ue_cond := ls_cond ls;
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
    commit_meta ls "paint format"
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
    commit_meta ls (if b then "bold" else "not bold")
      (doc_formats ls
         (set_rect_formats tl br (fun r => with_bold (lookup_format fm r) b) fm))
  | _, _ => ls
  end.

(* Lock or unlock every selected cell, as one undo step.  Unlocked
   cells take new contents while the sheet is protected. *)
Definition do_set_locked (l : bool) (ls : loop_state) : loop_state :=
  match selection_rect ls with
  | Some (tl, br) =>
    let fm := ls_formats ls in
    commit_meta ls (if l then "lock cells" else "unlock cells")
      (doc_formats ls
         (set_rect_formats tl br (fun r => with_locked (lookup_format fm r) l) fm))
  | None => ls
  end.

(* ----- Format Cells --------------------------------------------------- *)
(* The Format Cells dialog takes a format as numbers: the alignment
   0 left, 1 centre, 2 right; the number format's kind 0 general, 1
   decimal (with its digits), 2 currency, 3 percent, 4 date. *)

Definition align_of_z (z : Z) : Align :=
  if Z.eqb z 1%Z then AlignCenter else if Z.eqb z 2%Z then AlignRight else AlignLeft.

Definition number_kind (n : NumberFormat) : Z :=
  match n with
  | NFInteger => 0%Z
  | NFDecimal _ => 1%Z
  | NFCurrency => 2%Z
  | NFPercent => 3%Z
  | NFDate => 4%Z
  end.

Definition number_digits (n : NumberFormat) : Z :=
  match n with NFDecimal d => d | _ => 2%Z end.

(* The number format of kind [k], with [d] digits, from 0 to 10, for a
   decimal one. *)
Definition number_format_of (k d : Z) : NumberFormat :=
  if Z.eqb k 1%Z then NFDecimal (Z.max 0 (Z.min 10 d))
  else if Z.eqb k 2%Z then NFCurrency
  else if Z.eqb k 3%Z then NFPercent
  else if Z.eqb k 4%Z then NFDate
  else NFInteger.

(* Every selected cell takes the format the dialog gives, as one undo
   step, and stays locked or unlocked as it was. *)
Definition do_format_cells (ls : loop_state) (bold : bool) (color : Z)
    (border : bool) (align kind digits : Z) : loop_state :=
  match selection_rect ls with
  | Some (tl, br) =>
    let fm := ls_formats ls in
    commit_meta ls "format cells"
      (doc_formats ls
         (set_rect_formats tl br
            (fun r => mkFormat bold color border (align_of_z align)
                        (number_format_of kind digits)
                        (fmt_locked (lookup_format fm r)))
            fm))
  | None => ls
  end.

(* Open the Format Cells dialog holding the active cell's format. *)
Definition open_format_cells (ls : loop_state) : itree imguiE unit :=
  match ls_selected ls with
  | Some r =>
    let f := lookup_format (ls_formats ls) r in
    format_cells_open (fmt_bold f) (fmt_color_rgb f) (fmt_border f)
      (align_to_z (fmt_align f)) (number_kind (fmt_number f))
      (number_digits (fmt_number f))
  | None => Ret tt
  end.

(* [ls] with [r] selected, unless [r] is in the selection already. *)
Definition select_unless_in (ls : loop_state) (r : CellRef) : loop_state :=
  if in_selection ls r then ls else select_cell ls r.

(* A right-click on a cell: outside the selection it selects the cell;
   either way it opens the Format Cells dialog. *)
Definition render_cell_context (ls : loop_state) : itree imguiE loop_state :=
  cc <- cell_context ;;
  let '(clicked, at_) := cc in
  let '(c, r) := at_ in
  if clicked then
    let ls' := select_unless_in ls (mkRef c r) in
    open_format_cells ls' ;;
    Ret ls'
  else Ret ls.

(* The Format Cells dialog's answer applied to the selection. *)
Definition render_format_cells (ls : loop_state) : itree imguiE loop_state :=
  r <- format_cells ;;
  let '(done, f) := r in
  let '(bold, f1) := f in
  let '(color, f2) := f1 in
  let '(border, f3) := f2 in
  let '(align, f4) := f3 in
  let '(kind, digits) := f4 in
  Ret (if done then do_format_cells ls bold color border align kind digits else ls).

Theorem number_format_round_trip_smoke :
  map (fun n => number_format_of (number_kind n) (number_digits n))
      [NFInteger; NFDecimal 3%Z; NFCurrency; NFPercent; NFDate]
  = [NFInteger; NFDecimal 3%Z; NFCurrency; NFPercent; NFDate].
Proof. vm_compute. reflexivity. Qed.

(* ----- Copy and paste ------------------------------------------------ *)

Definition tab_str : PrimString.string := PrimString.make 1 9.

(* A field of tab-separated text: quoted, with its quotes doubled, when
   it holds a tab or a line break or starts with a quote. *)
Definition tsv_field (t : PrimString.string) : PrimString.string :=
  if orb (orb (Z.ltb 0%Z (str_find tab_str t))
              (Z.ltb 0%Z (str_find newline_str t)))
         (orb (Z.ltb 0%Z (str_find cr_str t))
              (Z.eqb (str_find dquote_str t) 1%Z))
  then str_literal t else t.

(* Columns [c] to [hc] of row [r], tab-separated; [lc] is the first. *)
Fixpoint tsv_row (ls : loop_state) (r lc c hc : int) (fuel : nat)
    (acc : PrimString.string) : PrimString.string :=
  match fuel with
  | O => acc
  | S fuel' =>
    if PrimInt63.ltb hc c then acc
    else
      let f := tsv_field (fbar_for_cell (ls_edit_buf ls) (ls_sheet ls)
                                        (mkRef c r)) in
      tsv_row ls r lc (PrimInt63.add c 1) hc fuel'
        (if PrimInt63.eqb c lc then f
         else PrimString.cat acc (PrimString.cat tab_str f))
  end.

(* Rows [r] to [hr], each ending in a line break. *)
Fixpoint tsv_rows (ls : loop_state) (lc hc r hr : int) (fuel : nat)
    (acc : PrimString.string) : PrimString.string :=
  match fuel with
  | O => acc
  | S fuel' =>
    if PrimInt63.ltb hr r then acc
    else
      tsv_rows ls lc hc (PrimInt63.add r 1) hr fuel'
        (PrimString.cat acc
           (PrimString.cat (tsv_row ls r lc lc hc 300 "") newline_str))
  end.

(* The clipboard text of the rectangle [tl:br]: one cell's source, or
   the sources of a range as tab-separated rows. *)
Definition copy_text (ls : loop_state) (tl br : CellRef) : PrimString.string :=
  if cellref_eqb tl br
  then tsv_field (fbar_for_cell (ls_edit_buf ls) (ls_sheet ls) tl)
  else tsv_rows ls (cell_col_of tl) (cell_col_of br)
         (cell_row_of tl) (cell_row_of br) 300 "".

(* Whether clipboard text is a block of cells rather than one value:
   it holds a tab, or a line break before its last character. *)
Definition is_block (t : PrimString.string) : bool :=
  orb (Z.ltb 0%Z (str_find tab_str t))
      (Z.ltb 0%Z (str_find newline_str
                    (PrimString.sub t 0
                       (PrimInt63.sub (PrimString.length t) 1)))).

(* The write a pasted field makes at a grid cell: the cell its text
   makes, with a formula moved [dc] columns and [dr] rows when [moved],
   or the text itself when it is a formula that does not parse. *)
Definition paste_field_out (seed : Z) (moved : bool) (dc dr : int)
    (field : PrimString.string) (col row : int) : option (int * Cell) :=
  if orb (PrimInt63.leb NUM_COLS col) (PrimInt63.leb NUM_ROWS row) then None
  else
    let r := mkRef col row in
    Some (cell_index r,
          match cell_of_text seed r field with
          | Some c => if moved then offset_cell dc dr c else c
          | None => CStr field
          end).

(* The write of the last field of pasted text, unless the text ended in
   a line break and the field is the empty start of the next line.  A
   function of its own, so the extraction initializes the pasted sheet
   from a call: a [let]-bound [if] is declared before it is assigned,
   and a sheet has no default constructor. *)
Definition final_out
    (conv : PrimString.string -> int -> int -> option (int * Cell))
    (line_end : bool) (final : csv_cursor) (ac ar : int)
  : option (int * Cell) :=
  if line_end then None
  else conv (cc_field final) (PrimInt63.add ac (cc_col final))
            (PrimInt63.add ar (cc_row final)).

(* Tab-separated text pasted with its first field at [a], as one edit.
   With [moved], the text is the app's own copy from the cell [dc]
   columns and [dr] rows before [a], and its formulas move as a copy's
   do.  Pending input under the pasted cells is dropped, and the pasted
   rectangle becomes the selection. *)
Definition paste_block (ls : loop_state) (a : CellRef)
    (txt : PrimString.string) (moved : bool) (dc dr : int) : loop_state :=
  let conv := paste_field_out (ls_seed ls) moved dc dr in
  let '(s1, final) := delimited_run 9 conv txt (ls_sheet ls) a in
  let ac := cell_col_of a in
  let ar := cell_row_of a in
  let line_end := andb (PrimInt63.eqb (cc_col final) 0)
                       (PrimInt63.eqb (PrimString.length (cc_field final)) 0) in
  let rows := if line_end then cc_row final
              else PrimInt63.add (cc_row final) 1 in
  if PrimInt63.eqb rows 0 then ls
  else
    let s2 := apply_out s1 (final_out conv line_end final ac ar) in
    let last_c := int_max (cc_maxc final) (cc_col final) in
    let br := mkRef (int_min (PrimInt63.sub NUM_COLS 1) (PrimInt63.add ac last_c))
                    (int_min (PrimInt63.sub NUM_ROWS 1)
                             (PrimInt63.add ar (PrimInt63.sub rows 1))) in
    extend_selection
      (commit_doc ls "paste"
         (doc_cells ls s2 (drop_keyed_in_rect a br (ls_edit_buf ls))
            (drop_refs_in_rect a br (ls_parse_errs ls))))
      br.

(* The formula-bar text for one pasted value: a formula from the app's
   own copy moved [dc] columns and [dr] rows, any other text as it
   is. *)
Definition moved_text (seed : Z) (a : CellRef) (t : PrimString.string)
    (dc dr : int) : PrimString.string :=
  match cell_of_text seed a t with
  | Some (CForm e) => show_cell (CForm (offset_refs dc dr e))
  | _ => t
  end.

(* Ctrl+C: the selection's text on the clipboard, remembered with the
   selection's top-left cell so that pasting it moves its formulas. *)
Definition do_copy (ls : loop_state) : itree imguiE unit :=
  match selection_rect ls with
  | None => Ret tt
  | Some (tl, br) =>
    let t := copy_text ls tl br in
    clipboard_set t ;;
    clip_origin_set t (cell_col_of tl) (cell_row_of tl)
  end.

(* Ctrl+V: a block of cells is written from the active cell on; one
   value goes in the formula bar, and Enter commits it. *)
Definition do_paste (ls : loop_state) : itree imguiE loop_state :=
  t <- clipboard_get ;;
  o <- clip_origin t ;;
  let '(moved, (oc, orow)) := o in
  match ls_selected ls with
  | None => Ret ls
  | Some a =>
    let dc := PrimInt63.sub (cell_col_of a) oc in
    let dr := PrimInt63.sub (cell_row_of a) orow in
    if is_block t then Ret (paste_block ls a t moved dc dr)
    else Ret (update_fbar ls (if moved then moved_text (ls_seed ls) a t dc dr
                              else t))
  end.

(* Ctrl+X: copy, then clear the selection. *)
Definition do_cut (ls : loop_state) : itree imguiE loop_state :=
  do_copy ls ;;
  Ret (do_clear_selection ls).

Theorem tsv_field_quotes_tab :
  tsv_field (PrimString.cat "a" (PrimString.cat tab_str "b"))
  = PrimString.cat dquote_str
      (PrimString.cat (PrimString.cat "a" (PrimString.cat tab_str "b"))
                      dquote_str).
Proof. vm_compute. reflexivity. Qed.

Theorem is_block_smoke :
  (is_block (PrimString.cat "1" (PrimString.cat tab_str "2")),
   is_block "42", is_block (PrimString.cat "42" newline_str))
  = (true, false, false).
Proof. vm_compute. reflexivity. Qed.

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
