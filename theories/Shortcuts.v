(* Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License. *)
(* Cursor movement and keyboard-shortcut dispatch. *)

From Corelib Require Import PrimString PrimInt63.
From Stdlib Require Import List BinInt.
From Stdlib.Numbers.Cyclic.Int63 Require Import Uint63.
From Crane Require Extraction.
From Crane Require Import Mapping.NatIntStd Mapping.ZInt.
From Crane Require Import Monads.ITree.
From Rocqsheet Require Import Rocqsheet.
From Rocqsheet Require Import ImGuiE.
From Rocqsheet Require Import State.
From Rocqsheet Require Import Edit.
From Rocqsheet Require Import SaveLoad.
From Rocqsheet Require Import Render.
From Rocqsheet Require Import RangeOps.
Import ListNotations.
Import Rocqsheet.

Open Scope itree_scope.
Open Scope int63_scope.
Local Open Scope pstring_scope.

(* [v + d] held inside [0, n - 1]. *)
Definition clamp_step (v : int) (d : Z) (n : int) : int :=
  let x := Z.add (Uint63.to_Z v) d in
  if Z.ltb x 0%Z then 0
  else if Z.leb (Uint63.to_Z n) x then PrimInt63.sub n 1
  else Uint63.of_Z x.

(* The cell [dc] columns and [dr] rows from [r], held inside the
   grid. *)
Definition step_ref (r : CellRef) (dc dr : Z) : CellRef :=
  mkRef (clamp_step (cell_col_of r) dc NUM_COLS)
        (clamp_step (cell_row_of r) dr NUM_ROWS).

Definition move_selection (dc dr : Z) (ls : loop_state) : loop_state :=
  match ls_selected ls with
  | None => ls
  | Some r => select_cell ls (step_ref r dc dr)
  end.

Definition do_left  (ls : loop_state) : loop_state :=
  move_selection (-1)%Z 0%Z ls.
Definition do_right (ls : loop_state) : loop_state :=
  move_selection 1%Z 0%Z ls.
Definition do_up    (ls : loop_state) : loop_state :=
  move_selection 0%Z (-1)%Z ls.
Definition do_down  (ls : loop_state) : loop_state :=
  move_selection 0%Z 1%Z ls.

(* PageUp / PageDown move 25 rows at a time. *)
Definition do_page_up (ls : loop_state) : loop_state :=
  move_selection 0%Z (-25)%Z ls.
Definition do_page_down (ls : loop_state) : loop_state :=
  move_selection 0%Z 25%Z ls.

Theorem do_up_stops_at_top_row :
  ls_selected (do_up (select_cell initial_loop_state (mkRef 3 0)))
  = Some (mkRef 3 0).
Proof. vm_compute. reflexivity. Qed.

Theorem do_left_stops_at_first_column :
  ls_selected (do_left (select_cell initial_loop_state (mkRef 0 7)))
  = Some (mkRef 0 7).
Proof. vm_compute. reflexivity. Qed.

Theorem do_page_down_stops_at_last_row :
  ls_selected (do_page_down (select_cell initial_loop_state (mkRef 2 190)))
  = Some (mkRef 2 199).
Proof. vm_compute. reflexivity. Qed.

(* The far corner of the selection: the extent when a range is
   selected, the active cell otherwise. *)
Definition sel_far_corner (ls : loop_state) : option CellRef :=
  match ls_sel_extent ls with
  | Some e => Some e
  | None => ls_selected ls
  end.

(* Shift+arrow: the far corner moves [dc] columns and [dr] rows and
   the active cell stays. *)
Definition extend_by (dc dr : Z) (ls : loop_state) : loop_state :=
  match sel_far_corner ls with
  | None => ls
  | Some e => extend_selection ls (step_ref e dc dr)
  end.

Theorem extend_by_keeps_active_cell :
  let ls := extend_by 1%Z 2%Z
              (extend_by 1%Z 0%Z (select_cell initial_loop_state (mkRef 4 4))) in
  (ls_selected ls, selection_rect ls)
  = (Some (mkRef 4 4), Some (mkRef 4 4, mkRef 6 6)).
Proof. vm_compute. reflexivity. Qed.

(* Home moves to column 0 of the current row. *)
Definition do_home (ls : loop_state) : loop_state :=
  match ls_selected ls with
  | None => ls
  | Some r => select_cell ls (mkRef 0 (cell_row_of r))
  end.

(* End moves to the last non-empty column of the current row.  Falls
   back to column 0 when the entire row is empty. *)
Fixpoint last_nonempty_in_row
    (s : Sheet) (row col : int) (fuel : nat) (best : int) : int :=
  match fuel with
  | O => best
  | S fuel' =>
    if PrimInt63.leb (int_of_nat num_cols_nat) col then best
    else
      let cell := get_cell s (mkRef col row) in
      let best' :=
        match cell with
        | CEmpty => best
        | _ => col
        end in
      last_nonempty_in_row s row (PrimInt63.add col 1) fuel' best'
  end.

Definition do_end (ls : loop_state) : loop_state :=
  match ls_selected ls with
  | None => ls
  | Some r =>
    let row := cell_row_of r in
    let last := last_nonempty_in_row (ls_sheet ls) row 0 270 0 in
    select_cell ls (mkRef last row)
  end.

(* Shift+Home: the far corner moves to column A of its row. *)
Definition extend_home (ls : loop_state) : loop_state :=
  match sel_far_corner ls with
  | None => ls
  | Some e => extend_selection ls (mkRef 0 (cell_row_of e))
  end.

(* Shift+End: the far corner moves to the last filled column of its
   row. *)
Definition extend_end (ls : loop_state) : loop_state :=
  match sel_far_corner ls with
  | None => ls
  | Some e =>
    let row := cell_row_of e in
    extend_selection ls
      (mkRef (last_nonempty_in_row (ls_sheet ls) row 0 270 0) row)
  end.

(* Ctrl+arrow jumps to the next non-empty cell in the direction,
   stopping at the grid edge.  Empty cells are stepped over. *)
Fixpoint scan_until_nonempty
    (s : Sheet) (col row dc dr : int) (fuel : nat) : int * int :=
  match fuel with
  | O => (col, row)
  | S fuel' =>
    let nc := PrimInt63.add col dc in
    let nr := PrimInt63.add row dr in
    if PrimInt63.ltb nc 0 then (col, row)
    else if PrimInt63.leb (int_of_nat num_cols_nat) nc then (col, row)
    else if PrimInt63.ltb nr 0 then (col, row)
    else if PrimInt63.leb (int_of_nat num_rows_nat) nr then (col, row)
    else
      match get_cell s (mkRef nc nr) with
      | CEmpty => scan_until_nonempty s nc nr dc dr fuel'
      | _ => (nc, nr)
      end
  end.

Definition do_ctrl_arrow (dc dr : int) (ls : loop_state) : loop_state :=
  match ls_selected ls with
  | None => ls
  | Some r =>
    let '(nc, nr) :=
      scan_until_nonempty (ls_sheet ls) (cell_col_of r) (cell_row_of r)
                          dc dr 300 in
    select_cell ls (mkRef nc nr)
  end.

Definition do_ctrl_up    : loop_state -> loop_state :=
  do_ctrl_arrow 0 (PrimInt63.sub 0 1).
Definition do_ctrl_down  : loop_state -> loop_state := do_ctrl_arrow 0 1.
Definition do_ctrl_left  : loop_state -> loop_state :=
  do_ctrl_arrow (PrimInt63.sub 0 1) 0.
Definition do_ctrl_right : loop_state -> loop_state := do_ctrl_arrow 1 0.

(* [ls] with the view settings replaced.  They are not saved, so the
   workbook does not become dirty. *)
Definition set_view (ls : loop_state) (show : bool) (zoom : Z) (auto : bool)
  : loop_state :=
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
     ls_show_formulas := show;
     ls_zoom := zoom;
     ls_auto_recalc := auto;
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

(* Toggle Show Formulas render mode. *)
Definition do_toggle_show_formulas (ls : loop_state) : loop_state :=
  set_view ls (negb (ls_show_formulas ls)) (ls_zoom ls) (ls_auto_recalc ls).

(* Toggle Auto-Recalc. *)
Definition do_toggle_auto_recalc (ls : loop_state) : loop_state :=
  set_view ls (ls_show_formulas ls) (ls_zoom ls) (negb (ls_auto_recalc ls)).

(* Zoom helpers.  Clamp to [50, 300] in steps of 10. *)
Definition zoom_min : Z := 50%Z.
Definition zoom_max : Z := 300%Z.
Definition zoom_step : Z := 10%Z.

Definition clamp_zoom (z : Z) : Z :=
  if Z.ltb z zoom_min then zoom_min
  else if Z.ltb zoom_max z then zoom_max
  else z.

Definition do_zoom_in (ls : loop_state) : loop_state :=
  set_view ls (ls_show_formulas ls)
    (clamp_zoom (Z.add (ls_zoom ls) zoom_step)) (ls_auto_recalc ls).

Definition do_zoom_out (ls : loop_state) : loop_state :=
  set_view ls (ls_show_formulas ls)
    (clamp_zoom (Z.sub (ls_zoom ls) zoom_step)) (ls_auto_recalc ls).

Definition do_zoom_reset (ls : loop_state) : loop_state :=
  set_view ls (ls_show_formulas ls) 100%Z (ls_auto_recalc ls).

(* Keyboard shortcuts.  While a text field or a prompt has the
   keyboard ([want_text_input]), keys that act on the grid (arrows,
   Home / End / PageUp / PageDown, Tab, Delete, the clipboard and undo
   keys, and the row and column edits) are left to it; the file, view
   and prompt shortcuts work either way. *)
Definition handle_shortcuts (ls : loop_state) : itree imguiE loop_state :=
  typing <- want_text_input ;;
  let grid := negb typing in
  z <- ctrl_key_pressed "z" ;;
  let ls1 := cond_apply (andb grid z) do_undo ls in
  y <- ctrl_key_pressed "y" ;;
  let ls2 := cond_apply (andb grid y) do_redo ls1 in
  n <- ctrl_key_pressed "n" ;;
  let ls3 := cond_apply (andb grid n) do_clear ls2 in
  up <- key_pressed "Up" ;;
  let ls4 := cond_apply (andb grid up) do_up ls3 in
  dn <- key_pressed "Down" ;;
  let ls5 := cond_apply (andb grid dn) do_down ls4 in
  lf <- key_pressed "Left" ;;
  let ls6 := cond_apply (andb grid lf) do_left ls5 in
  rt <- key_pressed "Right" ;;
  let ls7 := cond_apply (andb grid rt) do_right ls6 in
  i <- ctrl_key_pressed "i" ;;
  let ls8 := cond_apply (andb grid i) do_insert_row ls7 in
  d <- ctrl_key_pressed "d" ;;
  let ls9 := cond_apply (andb grid d) do_delete_row ls8 in
  t <- ctrl_key_pressed "t" ;;
  let ls10 := cond_apply (andb grid t) do_swap_with_next_row ls9 in
  m <- ctrl_key_pressed "m" ;;
  let ls11 := cond_apply (andb grid m) do_merge_right ls10 in
  (* Ctrl+H opens the Find / Replace prompt; the per-frame modal pump
     applies the committed pair. *)
  h <- ctrl_key_pressed "h" ;;
  (if h then modal_open "Find / Replace" else Ret tt) ;;
  (* Shift+F3 opens the Insert Function dialog, from the grid or while
     typing in the formula bar. *)
  f3 <- shift_key_pressed "F3" ;;
  (if f3 then modal_open "Insert Function" else Ret tt) ;;
  (* Ctrl+1 opens the Format Cells dialog on the selection. *)
  one <- ctrl_key_pressed "1" ;;
  (if one then open_format_cells ls else Ret tt) ;;
  (* Shift+F2 opens the Comment dialog on the active cell. *)
  f2 <- shift_key_pressed "F2" ;;
  (if andb f2 (match ls_selected ls with Some _ => true | None => false end)
   then modal_open "Comment" else Ret tt) ;;
  p <- ctrl_key_pressed "p" ;;
  ls13 <- (if p then do_pdf_export ls11 else Ret ls11) ;;
  shift_s <- ctrl_shift_key_pressed "s" ;;
  ls14 <- (if shift_s then do_save_as ls13 else Ret ls13) ;;
  pu <- key_pressed "PageUp" ;;
  let ls15 := cond_apply (andb grid pu) do_page_up ls14 in
  pd <- key_pressed "PageDown" ;;
  let ls16 := cond_apply (andb grid pd) do_page_down ls15 in
  hk <- key_pressed "Home" ;;
  let ls17 := cond_apply (andb grid hk) do_home ls16 in
  ek <- key_pressed "End" ;;
  let ls18 := cond_apply (andb grid ek) do_end ls17 in
  (* Ctrl+arrow jumps to the next non-empty cell. *)
  cu <- ctrl_arrow_pressed "Up" ;;
  let ls19 := cond_apply (andb grid cu) do_ctrl_up ls18 in
  cd <- ctrl_arrow_pressed "Down" ;;
  let ls20 := cond_apply (andb grid cd) do_ctrl_down ls19 in
  cl <- ctrl_arrow_pressed "Left" ;;
  let ls21 := cond_apply (andb grid cl) do_ctrl_left ls20 in
  cr <- ctrl_arrow_pressed "Right" ;;
  let ls22 := cond_apply (andb grid cr) do_ctrl_right ls21 in
  (* Delete clears the selected cells; Ctrl+X copies then clears. *)
  del <- key_pressed "Delete" ;;
  let ls23 := cond_apply (andb grid del) do_clear_selection ls22 in
  x <- ctrl_key_pressed "x" ;;
  ls24 <- (if andb grid x then do_cut ls23 else Ret ls23) ;;
  (* Ctrl+C copies the selection; Ctrl+V pastes a block of cells from
     the active cell on, or puts one value in the formula bar. *)
  c <- ctrl_key_pressed "c" ;;
  (if andb grid c then do_copy ls24 else Ret tt) ;;
  v <- ctrl_key_pressed "v" ;;
  ls24v <- (if andb grid v then do_paste ls24 else Ret ls24) ;;
  (* Ctrl+S saves the document; Ctrl+O opens it again from disk. *)
  s <- ctrl_key_pressed "s" ;;
  ls24s <- (if s then do_save ls24v else Ret ls24v) ;;
  o <- ctrl_key_pressed "o" ;;
  ls24o <- (if o then do_load ls24s else Ret ls24s) ;;
  (* Ctrl+` toggles Show Formulas mode. *)
  tilde <- ctrl_key_pressed "`" ;;
  let ls25 := cond_apply tilde do_toggle_show_formulas ls24o in
  (* Ctrl+= zoom in, Ctrl+- zoom out, Ctrl+0 reset. *)
  zin <- ctrl_key_pressed "=" ;;
  let ls26 := cond_apply zin do_zoom_in ls25 in
  zout <- ctrl_key_pressed "-" ;;
  let ls27 := cond_apply zout do_zoom_out ls26 in
  zres <- ctrl_key_pressed "0" ;;
  let ls28 := cond_apply zres do_zoom_reset ls27 in
  (* Tab on the grid selects the cell to the right; in a text field it
     belongs to the field. *)
  tab <- key_pressed "Tab" ;;
  let ls29 := cond_apply (andb grid tab) advance_after_tab ls28 in
  (* Ctrl+Shift+I inserts a column, Ctrl+Shift+D deletes one. *)
  ins_col <- ctrl_shift_key_pressed "i" ;;
  let ls30 := cond_apply (andb grid ins_col) do_insert_col ls29 in
  del_col <- ctrl_shift_key_pressed "d" ;;
  let ls31 := cond_apply (andb grid del_col) do_delete_col ls30 in
  (* Shift with an arrow, PageUp / PageDown, Home or End moves the far
     corner of the selection; Shift+Tab selects the cell to the
     left. *)
  su <- shift_key_pressed "Up" ;;
  let ls32 := cond_apply (andb grid su) (extend_by 0%Z (-1)%Z) ls31 in
  sd <- shift_key_pressed "Down" ;;
  let ls33 := cond_apply (andb grid sd) (extend_by 0%Z 1%Z) ls32 in
  sl <- shift_key_pressed "Left" ;;
  let ls34 := cond_apply (andb grid sl) (extend_by (-1)%Z 0%Z) ls33 in
  sr <- shift_key_pressed "Right" ;;
  let ls35 := cond_apply (andb grid sr) (extend_by 1%Z 0%Z) ls34 in
  spu <- shift_key_pressed "PageUp" ;;
  let ls36 := cond_apply (andb grid spu) (extend_by 0%Z (-25)%Z) ls35 in
  spd <- shift_key_pressed "PageDown" ;;
  let ls37 := cond_apply (andb grid spd) (extend_by 0%Z 25%Z) ls36 in
  sh <- shift_key_pressed "Home" ;;
  let ls38 := cond_apply (andb grid sh) extend_home ls37 in
  se <- shift_key_pressed "End" ;;
  let ls39 := cond_apply (andb grid se) extend_end ls38 in
  stab <- shift_key_pressed "Tab" ;;
  let ls40 := cond_apply (andb grid stab) do_left ls39 in
  (* Ctrl+Space selects the active cell's column, Shift+Space its row,
     Ctrl+Shift+Space the whole grid. *)
  csp <- ctrl_key_pressed " " ;;
  let ls41 := cond_apply (andb grid csp) select_column ls40 in
  ssp <- shift_key_pressed "Space" ;;
  let ls42 := cond_apply (andb grid ssp) select_row ls41 in
  cssp <- ctrl_shift_key_pressed " " ;;
  let ls43 := cond_apply (andb grid cssp) select_all ls42 in
  (* Ctrl+B turns bold on or off across the selection. *)
  bold <- ctrl_key_pressed "b" ;;
  let ls44 := cond_apply (andb grid bold) do_toggle_bold ls43 in
  Ret ls44.
