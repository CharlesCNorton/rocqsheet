(* Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License. *)
(* File / Edit menu wiring + menu-bar dispatcher. *)

From Corelib Require Import PrimString PrimInt63.
From Stdlib Require Import List BinInt.
From Crane Require Extraction.
From Crane Require Import Mapping.NatIntStd Mapping.ZInt.
From Crane Require Import Monads.ITree.
From Rocqsheet Require Import Rocqsheet.
From Rocqsheet Require Import ImGuiE.
From Rocqsheet Require Import State.
From Rocqsheet Require Import Edit.
From Rocqsheet Require Import SaveLoad.
From Rocqsheet Require Import Render.
From Rocqsheet Require Import Shortcuts.
From Rocqsheet Require Import RangeOps.
From Rocqsheet Require Import Comments.
Import ListNotations.
Import Rocqsheet.

Open Scope itree_scope.
Local Open Scope pstring_scope.

(* Walk the recent-paths list and render one menu item per entry,
   opening it on click (after the unsaved-changes prompt when the
   workbook is dirty). *)
Fixpoint recent_menu_items
    (ls : loop_state) (xs : list PrimString.string)
  : itree imguiE loop_state :=
  match xs with
  | nil => Ret ls
  | p :: rest =>
    clicked <- imgui_menu_item p true ;;
    ls' <- (if clicked then request_open ls p else Ret ls) ;;
    recent_menu_items ls' rest
  end.

Definition file_menu (ls : loop_state) : itree imguiE loop_state :=
  new_clicked <- imgui_menu_item "New" true ;;
  let ls0 := cond_apply new_clicked do_clear ls in
  save_clicked <- imgui_menu_item "Save (Ctrl+S)" true ;;
  ls1 <- (if save_clicked then do_save ls0 else Ret ls0) ;;
  save_as_clicked <- imgui_menu_item "Save As (formula bar = path)" true ;;
  ls1a <- (if save_as_clicked then do_save_as ls1 else Ret ls1) ;;
  (* Open reads the document from disk again. *)
  load_clicked <- imgui_menu_item "Open (Ctrl+O)" true ;;
  ls2 <- (if load_clicked then do_load ls1a else Ret ls1a) ;;
  (* Open Recent submenu. *)
  recent_open <- imgui_begin_menu "Open Recent" ;;
  ls2a <- (if recent_open then
             paths <- recent_list ;;
             ls' <- recent_menu_items ls2 paths ;;
             imgui_end_menu ;;
             Ret ls'
           else Ret ls2) ;;
  (* CSV import at the selected anchor. *)
  import_csv_clicked <- imgui_menu_item
    "Import CSV (formula bar = path)" true ;;
  ls2b <- (if import_csv_clicked then do_import_csv ls2a else Ret ls2a) ;;
  pdf_clicked <- imgui_menu_item "Export to PDF" true ;;
  ls3 <- (if pdf_clicked then do_pdf_export ls2b else Ret ls2b) ;;
  pv_clicked <- imgui_menu_item "Print Preview" true ;;
  (if pv_clicked then preview_set_open true else Ret tt) ;;
  csv_clicked <- imgui_menu_item "Export to CSV (formula bar = path)" true ;;
  ls4 <- (if csv_clicked then do_export_csv ls3 else Ret ls3) ;;
  html_clicked <- imgui_menu_item "Export to HTML (formula bar = path)" true ;;
  ls5 <- (if html_clicked then do_export_html ls4 else Ret ls4) ;;
  Ret ls5.

Definition edit_menu (ls : loop_state) : itree imguiE loop_state :=
  let undo_label :=
    if Nat.eqb (length (ls_undo ls)) 0 then "Undo"%pstring
    else PrimString.cat "Undo: "%pstring (next_undo_desc ls) in
  u_clicked <- imgui_menu_item undo_label
                 (negb (Nat.eqb (length (ls_undo ls)) 0)) ;;
  let ls_u := cond_apply u_clicked do_undo ls in
  let redo_label :=
    if Nat.eqb (length (ls_redo ls_u)) 0 then "Redo"%pstring
    else PrimString.cat "Redo: "%pstring (next_redo_desc ls_u) in
  r_clicked <- imgui_menu_item redo_label
                 (negb (Nat.eqb (length (ls_redo ls_u)) 0)) ;;
  let ls_r := cond_apply r_clicked do_redo ls_u in
  let has_sel :=
    match ls_selected ls_r with Some _ => true | _ => false end in
  c_clicked <- imgui_menu_item "Copy (Ctrl+C)" has_sel ;;
  _ <- (if c_clicked then do_copy ls_r else Ret tt) ;;
  v_clicked <- imgui_menu_item "Paste (Ctrl+V)" has_sel ;;
  ls_p <- (if v_clicked then do_paste ls_r else Ret ls_r) ;;
  ins_clicked <- imgui_menu_item "Insert Row" has_sel ;;
  let ls_i := cond_apply ins_clicked do_insert_row ls_p in
  del_clicked <- imgui_menu_item "Delete Row" has_sel ;;
  let ls_d := cond_apply del_clicked do_delete_row ls_i in
  ins_col_clicked <- imgui_menu_item "Insert Column" has_sel ;;
  let ls_ic := cond_apply ins_col_clicked do_insert_col ls_d in
  del_col_clicked <- imgui_menu_item "Delete Column" has_sel ;;
  let ls_dc := cond_apply del_col_clicked do_delete_col ls_ic in
  swp_clicked <- imgui_menu_item "Swap With Row Below" has_sel ;;
  let ls_s := cond_apply swp_clicked do_swap_with_next_row ls_dc in
  mrg_clicked <- imgui_menu_item "Merge Cell Right" has_sel ;;
  let ls_m0 := cond_apply mrg_clicked do_merge_right ls_s in
  (* Edits of the whole selection. *)
  clr_clicked <- imgui_menu_item "Clear Cells (Delete)" has_sel ;;
  let ls_m1 := cond_apply clr_clicked do_clear_selection ls_m0 in
  fd_clicked <- imgui_menu_item "Fill Down" has_sel ;;
  let ls_m2 := cond_apply fd_clicked do_fill_down ls_m1 in
  fr_clicked <- imgui_menu_item "Fill Right" has_sel ;;
  let ls_m3 := cond_apply fr_clicked do_fill_right ls_m2 in
  ff_clicked <- imgui_menu_item "Format Cells... (Ctrl+1)" has_sel ;;
  (if ff_clicked then open_format_cells ls_m3 else Ret tt) ;;
  (* The active sheet's conditional formatting rules, a new rule's
     range starting as the selection. *)
  cf_clicked <- imgui_menu_item "Conditional Formatting..." true ;;
  (if cf_clicked
   then modal_open_with "Conditional Formatting"
          (match selection_rect ls_m3 with
           | Some (tl, br) => range_label tl br
           | None => ""
           end)
   else Ret tt) ;;
  pf_clicked <- imgui_menu_item "Paint Format From Active Cell" has_sel ;;
  let ls_m4 := cond_apply pf_clicked do_paint_format ls_m3 in
  b_clicked <- imgui_menu_item "Bold (Ctrl+B)" has_sel ;;
  let ls_m := cond_apply b_clicked do_toggle_bold ls_m4 in
  (* The menu entry opens the Find / Replace modal; the
     per-frame modal pump applies the committed pair. *)
  rep_clicked <- imgui_menu_item "Find / Replace... (Ctrl+H)" true ;;
  (if rep_clicked then modal_open "Find / Replace" else Ret tt) ;;
  fn_clicked <- imgui_menu_item "Insert Function... (Shift+F3)" true ;;
  (if fn_clicked then modal_open "Insert Function" else Ret tt) ;;
  (* Comments on the active cell. *)
  cm_clicked <- imgui_menu_item "Comment... (Shift+F2)" has_sel ;;
  (if cm_clicked then modal_open "Comment" else Ret tt) ;;
  let commented :=
    match ls_selected ls_m with
    | Some r => has_comments (ls_comments ls_m) r
    | None => false
    end in
  dc_clicked <- imgui_menu_item "Delete Comments" commented ;;
  let ls_m' := cond_apply dc_clicked do_delete_comments ls_m in
  (* Sheet rename through the same modal framework, the prompt holding
     the sheet's name. *)
  ren_clicked <- imgui_menu_item "Rename Active Sheet..." true ;;
  (if ren_clicked
   then modal_open_with "Rename Sheet" (sheet_name_at ls_m (ls_active ls_m))
   else Ret tt) ;;
  (* New RAND / RANDBETWEEN commits draw from a wall-clock-derived
     seed after this; existing cells keep their baked draws. *)
  rs_clicked <- imgui_menu_item "Reseed Randomness" true ;;
  let ls_rs := cond_apply rs_clicked do_reseed ls_m' in
  Ret ls_rs.

(* Data menu: per-cell validation rules, sorting and Goal Seek. *)
Definition data_menu (ls : loop_state) : itree imguiE loop_state :=
  let has_sel :=
    match ls_selected ls with Some _ => true | _ => false end in
  set_clicked <- imgui_menu_item "Set Validation Rule..." has_sel ;;
  (if set_clicked then modal_open "Validation Rule" else Ret tt) ;;
  clr_clicked <- imgui_menu_item "Clear Validation Rule" has_sel ;;
  let ls1 := cond_apply clr_clicked do_clear_validation ls in
  (* Sort the selected rows by the active cell's column. *)
  asc_clicked <- imgui_menu_item "Sort Ascending" has_sel ;;
  let ls2 := cond_apply asc_clicked (do_sort false) ls1 in
  desc_clicked <- imgui_menu_item "Sort Descending" has_sel ;;
  let ls3 := cond_apply desc_clicked (do_sort true) ls2 in
  (* Goal Seek, the cell to set starting as the active cell. *)
  gs_clicked <- imgui_menu_item "Goal Seek..." true ;;
  (if gs_clicked
   then modal_open_with "Goal Seek"
          (match ls_selected ls3 with
           | Some r => cell_label r
           | None => ""
           end)
   else Ret tt) ;;
  (* New Chart, the range starting as the selection. *)
  ch_clicked <- imgui_menu_item "New Chart..." true ;;
  (if ch_clicked
   then modal_open_with "New Chart"
          (match selection_rect ls3 with
           | Some (tl, br) => range_label tl br
           | None => ""
           end)
   else Ret tt) ;;
  (* Sheet protection: the selection locked or unlocked while the sheet
     is unprotected, and the active sheet protected or not. *)
  imgui_separator ;;
  let prot := sheet_protected ls3 in
  lk_clicked <- imgui_menu_item "Lock Cells" (andb has_sel (negb prot)) ;;
  let ls4 := cond_apply lk_clicked (do_set_locked true) ls3 in
  ul_clicked <- imgui_menu_item "Unlock Cells" (andb has_sel (negb prot)) ;;
  let ls5 := cond_apply ul_clicked (do_set_locked false) ls4 in
  pr_clicked <- imgui_menu_item
                  (if prot then "Unprotect Sheet" else "Protect Sheet") true ;;
  Ret (cond_apply pr_clicked do_toggle_protect ls5).

(* One entry of a preference menu: ticked when [cur], the value in
   effect, is [v]; choosing it sets the preference [key] to [v]. *)
Definition pref_item (key : PrimString.string) (cur v : Z)
    (name : PrimString.string) (enabled : bool) : itree imguiE unit :=
  clicked <- imgui_menu_item
               (PrimString.cat (if Z.eqb cur v then "[x] " else "[ ] ") name)
               enabled ;;
  if clicked then pref_set key v else Ret tt.

(* The text sizes Larger Text and Smaller Text step through, in pixels
   at 100% scale, ascending; 13 px is the default. *)
Definition text_steps : list Z := [10; 12; 13; 15; 18; 22; 26; 32]%Z.
Definition default_text_px : Z := 13%Z.

(* The first step above [px], or [px] when no step is. *)
Fixpoint step_up (steps : list Z) (px : Z) : Z :=
  match steps with
  | nil => px
  | s :: rest => if Z.ltb px s then s else step_up rest px
  end.

(* The last step of the ascending [steps] below [px], or [best] when no
   step is. *)
Fixpoint step_down_from (steps : list Z) (px best : Z) : Z :=
  match steps with
  | nil => best
  | s :: rest => if Z.ltb s px then step_down_from rest px s else best
  end.

Definition step_down (steps : list Z) (px : Z) : Z :=
  step_down_from steps px px.

Lemma step_up_default : step_up text_steps 13 = 15%Z.
Proof. reflexivity. Qed.
Lemma step_up_between : step_up text_steps 14 = 15%Z.
Proof. reflexivity. Qed.
Lemma step_up_largest : step_up text_steps 32 = 32%Z.
Proof. reflexivity. Qed.
Lemma step_down_default : step_down text_steps 13 = 12%Z.
Proof. reflexivity. Qed.
Lemma step_down_between : step_down text_steps 14 = 13%Z.
Proof. reflexivity. Qed.
Lemma step_down_smallest : step_down text_steps 10 = 10%Z.
Proof. reflexivity. Qed.

(* The Text Size menu: the text size, the UI scale, and accessibility
   mode, which raises the two to at least 18 px and 125% and holds
   them while it is on. *)
Definition text_size_menu (ls : loop_state) : itree imguiE loop_state :=
  acc <- pref_get "accessible" ;;
  let free := negb (Z.eqb acc 1%Z) in
  px <- pref_get "text_px" ;;
  _ <- imgui_menu_item
         (PrimString.cat "Text Size: "
            (PrimString.cat (string_of_z px) " px")) false ;;
  let up := step_up text_steps px in
  up_clicked <- imgui_menu_item "Larger Text" (andb free (Z.ltb px up)) ;;
  (if up_clicked then pref_set "font_px" up else Ret tt) ;;
  let down := step_down text_steps px in
  down_clicked <- imgui_menu_item "Smaller Text" (andb free (Z.ltb down px)) ;;
  (if down_clicked then pref_set "font_px" down else Ret tt) ;;
  dflt_clicked <- imgui_menu_item "Default Text Size"
                    (andb free (negb (Z.eqb px default_text_px))) ;;
  (if dflt_clicked then pref_set "font_px" default_text_px else Ret tt) ;;
  imgui_separator ;;
  sc <- pref_get "scale_pct" ;;
  pref_item "ui_scale" sc 100%Z "UI Scale 100%" free ;;
  pref_item "ui_scale" sc 125%Z "UI Scale 125%" free ;;
  pref_item "ui_scale" sc 150%Z "UI Scale 150%" free ;;
  pref_item "ui_scale" sc 200%Z "UI Scale 200%" free ;;
  imgui_separator ;;
  acc_clicked <- imgui_menu_item
                   (if free then "[ ] Accessibility Mode"
                    else "[x] Accessibility Mode") true ;;
  (if acc_clicked then pref_set "accessible" (if free then 1%Z else 0%Z)
   else Ret tt) ;;
  Ret ls.

(* View menu: Show Formulas + Auto-Recalc toggles, Zoom controls,
   freeze panes, column width, the colour theme and the text size. *)
Definition view_menu (ls : loop_state) : itree imguiE loop_state :=
  let sf_label :=
    if ls_show_formulas ls
    then "[x] Show Formulas (Ctrl+`)"%pstring
    else "[ ] Show Formulas (Ctrl+`)"%pstring in
  sf_clicked <- imgui_menu_item sf_label true ;;
  let ls1 := cond_apply sf_clicked do_toggle_show_formulas ls in
  let ar_label :=
    if ls_auto_recalc ls1
    then "[x] Auto-Recalc"%pstring
    else "[ ] Auto-Recalc"%pstring in
  ar_clicked <- imgui_menu_item ar_label true ;;
  let ls2 := cond_apply ar_clicked do_toggle_auto_recalc ls1 in
  let z_label :=
    PrimString.cat "Zoom: "%pstring
      (PrimString.cat (string_of_z (ls_zoom ls2)) "%"%pstring) in
  _ <- imgui_menu_item z_label false ;;
  zi_clicked <- imgui_menu_item "Zoom In  (Ctrl+=)"%pstring true ;;
  let ls3 := cond_apply zi_clicked do_zoom_in ls2 in
  zo_clicked <- imgui_menu_item "Zoom Out (Ctrl+-)"%pstring true ;;
  let ls4 := cond_apply zo_clicked do_zoom_out ls3 in
  zr_clicked <- imgui_menu_item "Reset Zoom (Ctrl+0)"%pstring true ;;
  let ls5 := cond_apply zr_clicked do_zoom_reset ls4 in
  let has_sel :=
    match ls_selected ls5 with Some _ => true | _ => false end in
  frz_clicked <- imgui_menu_item "Freeze Panes At Selection" has_sel ;;
  let ls6 := cond_apply frz_clicked do_freeze_at_selection ls5 in
  unf_clicked <- imgui_menu_item "Unfreeze Panes" true ;;
  let ls7 := cond_apply unf_clicked do_unfreeze ls6 in
  cw_clicked <- imgui_menu_item "Set Column Width..." has_sel ;;
  (if cw_clicked then modal_open "Column Width" else Ret tt) ;;
  (* The colour theme and the text size are the user's preferences,
     kept outside the workbook. *)
  theme_open <- imgui_begin_menu "Theme" ;;
  (if theme_open then
     cur <- pref_get "theme" ;;
     pref_item "theme" cur 0%Z "Light" true ;;
     pref_item "theme" cur 1%Z "Dark" true ;;
     pref_item "theme" cur 2%Z "High Contrast Light" true ;;
     pref_item "theme" cur 3%Z "High Contrast Dark" true ;;
     imgui_end_menu
   else Ret tt) ;;
  text_open <- imgui_begin_menu "Text Size" ;;
  if text_open then
    ls8 <- text_size_menu ls7 ;; imgui_end_menu ;; Ret ls8
  else Ret ls7.

Definition render_menu_bar (ls : loop_state) : itree imguiE loop_state :=
  open <- imgui_begin_menu_bar ;;
  if open then
    file_open <- imgui_begin_menu "File" ;;
    ls1 <- (if file_open then
              ls' <- file_menu ls ;; imgui_end_menu ;; Ret ls'
            else Ret ls) ;;
    edit_open <- imgui_begin_menu "Edit" ;;
    ls2 <- (if edit_open then
              ls_e <- edit_menu ls1 ;; imgui_end_menu ;; Ret ls_e
            else Ret ls1) ;;
    data_open <- imgui_begin_menu "Data" ;;
    ls2d <- (if data_open then
               ls_d <- data_menu ls2 ;; imgui_end_menu ;; Ret ls_d
             else Ret ls2) ;;
    view_open <- imgui_begin_menu "View" ;;
    ls3 <- (if view_open then
              ls_v <- view_menu ls2d ;; imgui_end_menu ;; Ret ls_v
            else Ret ls2d) ;;
    imgui_end_menu_bar ;;
    Ret ls3
  else Ret ls.
