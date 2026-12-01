(* Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License. *)
(* Rocqsheet runtime entry point: per-frame procedure, the cofix
   driver loop, the [Crane Extraction] declaration, and the loop-state
   correctness theorems.  All editing operators / save-load / render
   functions live in the focused submodules ([State], [Edit],
   [SaveLoad], [Render], [Menus], [Shortcuts]); this file only
   stitches them into [process_frame] / [run_app] and runs the
   correspondence proofs. *)

From Corelib Require Import PrimString PrimInt63.
From Stdlib Require Import List BinInt Lia.
From Stdlib.Numbers.Cyclic.Int63 Require Import Uint63.
From Crane Require Extraction.
From Crane Require Import Mapping.NatIntStd Mapping.ZInt.
From Crane Require Import Monads.ITree.
From Rocqsheet Require Import Rocqsheet.
From Rocqsheet Require Import ImGuiE.
From Rocqsheet Require Import Parser.
From Rocqsheet Require Import FindReplace.
From Rocqsheet Require Import State.
From Rocqsheet Require Import Edit.
From Rocqsheet Require Import SaveLoad.
From Rocqsheet Require Import Render.
From Rocqsheet Require Import Menus.
From Rocqsheet Require Import Shortcuts.
From Rocqsheet Require Import RangeOps.
Import ListNotations.
Import Rocqsheet.

Open Scope itree_scope.
Open Scope int63_scope.
Local Open Scope pstring_scope.

(* ----- Per-frame procedure -------------------------------- *)

Definition process_frame (ls : loop_state) : itree imguiE (bool * loop_state) :=
  glfw_poll_events ;;
  closing <- glfw_should_close ;;
  (* A clean workbook closes immediately; a dirty one cancels
     the close and opens the save-confirm modal, whose pump handles
     each exit path. *)
  if andb closing (negb (ls_dirty ls)) then Ret (true, ls)
  else
    (if closing
     then set_should_close false ;; modal_open "Unsaved changes"
     else Ret tt) ;;
    imgui_new_frame ;;
    imgui_full_viewport ;;
    imgui_next_window_menu_bar ;;
    imgui_begin_window "Rocqsheet" ;;
    ls1 <- render_menu_bar ls ;;
    ls2 <- render_formula_bar ls1 ;;
    imgui_separator ;;
    ls3 <- render_tab_bar ls2 ;;
    ls4a <- render_grid ls3 ;;
    ls4b0 <- render_fill_drop ls4a ;;
    ls4c0 <- render_cell_context ls4b0 ;;
    ls4 <- render_filter_popup ls4c0 ;;
    render_cell_tip ls4 ;;
    (* Selection summary + sheet aggregate at bottom. *)
    imgui_separator ;;
    render_status_bar ls4 ;;
    (* Per-frame modal pump, inside the main window so
       the popup ID scope is stable. *)
    ls4m <- render_modals ls4 ;;
    ls4b <- render_format_cells ls4m ;;
    imgui_end_window ;;
    (* Pin Charts to a bottom strip on first launch so it doesn't
       cover rows 1-22 of the grid; subsequent frames respect any
       drag/resize the user does. *)
    imgui_next_window_initial_pos_size 10%Z 600%Z 1260%Z 190%Z ;;
    imgui_begin_window "Charts" ;;
    render_charts ls4b ;;
    imgui_end_window ;;
    render_print_preview ls4b ;;
    ls5 <- handle_shortcuts ls4b ;;
    (* 30-second autosave of a dirty workbook. *)
    ls6 <- do_autosave ls5 ;;
    imgui_render_frame ;;
    Ret (false, ls6).

(* ----- Top-level loop ----------------------------------- *)

Axiom c_int : Type.
Axiom c_zero : c_int.
Crane Extract Inlined Constant c_int => "int".
Crane Extract Inlined Constant c_zero => "0".

CoFixpoint run_app (ls : loop_state) : itree imguiE c_int :=
  res <- process_frame ls ;;
  let '(quit, ls') := res in
  if quit then Ret c_zero
  else Tau (run_app ls').

(* Arm the recovery prompt when the document's autosave is newer than
   the document, then run the frame loop.  The binary performs the same
   two steps from C++: it calls [startup_check] and then drives
   [process_frame] from its own loop, since the extracted [run_app]
   grows the stack every frame.  The step into the loop is a [Tau]: a
   continuation that is [run_app] alone extracts as a call of [run_app]
   with no arguments. *)
Definition rocqsheet_run : itree imguiE c_int :=
  ls <- startup_check initial_loop_state ;;
  Tau (run_app ls).

Crane Extraction "rocqsheet" rocqsheet_run smoke eval_cell
  parse_formula parse_int_literal replace_int_in_expr
  Shift.insert_row Shift.delete_row Shift.insert_col Shift.delete_col
  Sorting.swap_rows
  (* Functions reached only from the C++ loops that replace a Coq
     recursion are extraction roots, or the emitter prunes them: the
     status-bar step, the CSV scanner step, the grid-edit cell and
     reference maps, and the save-file line step. *)
  Render.agg_cell_step Render.empty_agg
  Csv.csv_step Csv.csv_import
  Shift.ge_cell_at Shift.adjust_refs
  SaveLoad.load_line State.index_kept
  (* The binary's entry points around [process_frame]. *)
  SaveLoad.load_text SaveLoad.startup_check SaveLoad.request_open
  Render.status_bar_text Csv.to_csv.

(* --- Loop-state correctness ------------------------------------- *)

Inductive pure_edit_step : loop_state -> loop_state -> Prop :=
  | PESelect : forall ls r, pure_edit_step ls (select_cell ls r)
  | PEFbar : forall ls s', pure_edit_step ls (update_fbar ls s')
  | PECommit : forall ls, pure_edit_step ls (do_commit ls)
  | PEUndo : forall ls, pure_edit_step ls (do_undo ls)
  | PERedo : forall ls, pure_edit_step ls (do_redo ls)
  | PEClear : forall ls, pure_edit_step ls (do_clear ls)
  | PELeft : forall ls, pure_edit_step ls (do_left ls)
  | PERight : forall ls, pure_edit_step ls (do_right ls)
  | PEUp : forall ls, pure_edit_step ls (do_up ls)
  | PEDown : forall ls, pure_edit_step ls (do_down ls).

Theorem do_clear_state :
  forall ls,
    sheet_protected ls = false ->
    ls_sheet (do_clear ls) = new_sheet
    /\ ls_edit_buf (do_clear ls) = nil
    /\ ls_parse_errs (do_clear ls) = nil
    /\ ls_dirty (do_clear ls) = true.
Proof.
  intros ls Hp. unfold do_clear, commit_doc. rewrite Hp.
  unfold record_doc, restore, doc_cells. cbn.
  repeat split.
Qed.

Theorem select_cell_preserves_fields :
  forall ls r,
    ls_sheet (select_cell ls r) = ls_sheet ls
    /\ ls_edit_buf (select_cell ls r) = ls_edit_buf ls
    /\ ls_parse_errs (select_cell ls r) = ls_parse_errs ls
    /\ ls_undo (select_cell ls r) = ls_undo ls
    /\ ls_redo (select_cell ls r) = ls_redo ls.
Proof. intros. unfold select_cell. simpl. repeat split. Qed.

Theorem update_fbar_preserves_fields :
  forall ls s',
    ls_sheet (update_fbar ls s') = ls_sheet ls
    /\ ls_selected (update_fbar ls s') = ls_selected ls
    /\ ls_edit_buf (update_fbar ls s') = ls_edit_buf ls.
Proof. intros. unfold update_fbar. simpl. repeat split. Qed.

Theorem do_undo_then_redo_recovers_document :
  forall ls u rest,
    ls_undo ls = u :: rest ->
    let ls' := do_redo (do_undo ls) in
    ls_sheet ls' = ls_sheet ls
    /\ ls_edit_buf ls' = ls_edit_buf ls
    /\ ls_formats ls' = ls_formats ls
    /\ ls_merges ls' = ls_merges ls
    /\ ls_validation ls' = ls_validation ls.
Proof.
  intros ls u rest Hu. cbv zeta.
  unfold do_undo. rewrite Hu. unfold do_redo, restore. cbn.
  repeat split.
Qed.

(* Undo gives back the document the latest snapshot recorded. *)
Theorem do_undo_restores_snapshot :
  forall ls u rest,
    ls_undo ls = u :: rest ->
    ls_sheet (do_undo ls) = ue_sheet u
    /\ ls_merges (do_undo ls) = ue_merges u
    /\ ls_undo (do_undo ls) = rest.
Proof.
  intros ls u rest Hu. unfold do_undo. rewrite Hu. unfold restore. cbn.
  repeat split.
Qed.

Theorem do_right_unselected_noop : forall ls,
  ls_selected ls = None -> do_right ls = ls.
Proof.
  intros ls Hns. unfold do_right, move_selection.
  rewrite Hns. reflexivity.
Qed.

Theorem cell_col_of_lt_NUM_COLS : forall r,
  PrimInt63.ltb (cell_col_of r) NUM_COLS = true.
Proof.
  intros r. unfold cell_col_of.
  apply ltb_spec.
  rewrite mod_spec.
  pose proof (to_Z_bounded (cell_index r)).
  pose proof (to_Z_bounded NUM_COLS).
  assert (HE : to_Z NUM_COLS = 260%Z) by reflexivity.
  apply Z.mod_pos_bound. lia.
Qed.

Theorem move_selection_col_in_bounds :
  forall dc dr ls r',
    ls_selected (move_selection dc dr ls) = Some r' ->
    PrimInt63.ltb (cell_col_of r') NUM_COLS = true.
Proof.
  intros dc dr ls r' Hsel. apply cell_col_of_lt_NUM_COLS.
Qed.

Definition well_formed_loop_state (ls : loop_state) : Prop :=
  PrimArray.length (ls_sheet ls) = GRID_SIZE.

Lemma put_lit_preserves_wf :
  forall s c r v,
    PrimArray.length s = GRID_SIZE ->
    PrimArray.length (put_lit s c r v) = GRID_SIZE.
Proof.
  intros. unfold put_lit. rewrite length_set_cell. assumption.
Qed.

Lemma put_form_preserves_wf :
  forall s c r e,
    PrimArray.length s = GRID_SIZE ->
    PrimArray.length (put_form s c r e) = GRID_SIZE.
Proof.
  intros. unfold put_form. rewrite length_set_cell. assumption.
Qed.

Theorem cell_row_of_concrete_smoke :
  cell_row_of (mkRef 5%uint63 7%uint63) = 7%uint63.
Proof. vm_compute. reflexivity. Qed.

Theorem cell_col_of_concrete_smoke :
  cell_col_of (mkRef 5%uint63 7%uint63) = 5%uint63.
Proof. vm_compute. reflexivity. Qed.
