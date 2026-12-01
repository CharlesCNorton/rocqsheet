(* Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License. *)
(* Per-frame render functions: cell grid, formula bar, tab bar,
   inline charts, status bar, and the PDF export. *)

From Corelib Require Import PrimString PrimInt63.
From Stdlib Require Import List BinInt.
From Stdlib.Numbers.Cyclic.Int63 Require Import Uint63.
From Crane Require Extraction.
From Crane Require Import Mapping.NatIntStd Mapping.ZInt.
From Crane Require Import Monads.ITree.
From Rocqsheet Require Import Rocqsheet.
From Rocqsheet Require Import ImGuiE.
From Rocqsheet Require Import Formatting.
From Rocqsheet Require Import Merges.
From Rocqsheet Require Import Charts.
From Rocqsheet Require Import State.
From Rocqsheet Require Import Edit.
From Rocqsheet Require Import Csv.
From Rocqsheet Require Import Functions.
From Rocqsheet Require Import ErrorWhy.
From Rocqsheet Require Import Comments.
From Rocqsheet Require Import Filter.
From Rocqsheet Require Import Conditional.
Import ListNotations.
Import Rocqsheet.

Open Scope itree_scope.
Open Scope int63_scope.
Local Open Scope pstring_scope.

(* Whether [r] is the selection's bottom-right cell, which carries the
   fill handle. *)
Definition is_fill_corner (ls : loop_state) (r : CellRef) : bool :=
  match selection_rect ls with
  | Some (_, br) => cellref_eqb r br
  | None => false
  end.

(* The text colour of a cell with format [f] that links to [url]: the
   format's colour, or for a link whose format gives none, link blue
   (0x3366CC). *)
Definition cell_rgb (url : PrimString.string) (f : CellFormat) : Z :=
  if andb (negb (PrimInt63.eqb (PrimString.length url) 0))
          (Z.eqb (fmt_color_rgb f) 0%Z)
  then 3368652%Z else fmt_color_rgb f.

(* A link cell's underline.  On the frame the cell is Ctrl+clicked its
   URL goes to the system's opener, and a notice says when no opener
   could be started. *)
Definition follow_link (url : PrimString.string) : itree imguiE unit :=
  hit <- cell_link ;;
  if hit then
    opened <- open_url url ;;
    if opened then Ret tt
    else modal_open_with "Open link" "No program to open the link was found."
  else Ret tt.

Definition render_one_cell
    (ls : loop_state) (c r : nat) : itree imguiE loop_state :=
  let ref := ref_at c r in
  let '(disp_raw, is_err) :=
    cell_display (ls_sheet ls) (ls_merges ls) (ls_parse_errs ls)
                 (ls_formats ls) ref in
  let url := cell_url (ls_sheet ls) (ls_merges ls) (ls_parse_errs ls) ref in
  (* When Show Formulas mode is on, replace each cell's
     evaluated value with its source text (the `=A1+B1` etc.).  We
     keep the parse-error tag so [#PARSE] still surfaces visibly. *)
  let disp :=
    if ls_show_formulas ls then
      let resolved := resolve (ls_merges ls) ref in
      let raw := show_cell (get_cell (ls_sheet ls) resolved) in
      if mem_ref (ls_parse_errs ls) ref then disp_raw else raw
    else disp_raw in
  let selected := in_selection ls ref in
  let fmt := lookup_format (ls_formats ls) ref in
  let st := cell_style_at ls ref disp_raw (cell_rgb url fmt) (fmt_bold fmt) in
  (if Z.eqb (st_fill st) 0%Z then Ret tt else cell_fill (st_fill st)) ;;
  ev <- imgui_selectable_cell_fmt (int_of_nat c) (int_of_nat r)
                                   selected is_err disp
                                   (st_bold st) (st_color st)
                                   (fmt_border fmt)
                                   (align_to_z (fmt_align fmt)) ;;
  (if PrimInt63.eqb (PrimString.length url) 0 then Ret tt
   else follow_link url) ;;
  (if has_comments (ls_comments ls) ref then comment_mark else Ret tt) ;;
  (if is_fill_corner ls ref then fill_handle else Ret tt) ;;
  match ev with
  | CellNone => Ret ls
  | CellExtended => Ret (extend_selection ls ref)
  | _ => Ret (select_cell ls ref)
  end.

Fixpoint render_cells_in_row
    (ls : loop_state) (r : nat) (c : nat) (count : nat)
  : itree imguiE loop_state :=
  match count with
  | O => Ret ls
  | S count' =>
    imgui_table_set_column_index (int_of_nat (S c)) ;;
    ls' <- render_one_cell ls c r ;;
    render_cells_in_row ls' r (S c) count'
  end.

(* The rows [rows] of the grid, in order, each with its row number. *)
Fixpoint render_row_list
    (ls : loop_state) (rows : list nat) (num_cols : nat)
  : itree imguiE loop_state :=
  match rows with
  | nil => Ret ls
  | r :: rest =>
    imgui_table_next_row ;;
    imgui_table_set_column_index 0 ;;
    imgui_text (string_of_nat (S r)) ;;
    ls' <- render_cells_in_row ls r 0 num_cols ;;
    render_row_list ls' rest num_cols
  end.

(* The rows the clipper asks for, out of the shown rows [vis]. *)
Fixpoint clipper_loop
    (fuel : nat) (ls : loop_state) (num_cols : nat) (vis : list nat)
  : itree imguiE loop_state :=
  match fuel with
  | O => Ret ls
  | S fuel' =>
    cont <- imgui_clipper_step ;;
    if cont then
      start_i <- imgui_clipper_get_start ;;
      end_i <- imgui_clipper_get_end ;;
      let count := nat_of_int (PrimInt63.sub end_i start_i) in
      let s_idx := nat_of_int start_i in
      ls' <- render_row_list ls (firstn count (skipn s_idx vis)) num_cols ;;
      clipper_loop fuel' ls' num_cols vis
    else
      Ret ls
  end.

(* ----- Column filters ----------------------------------------------- *)

(* What cell (c, r) shows. *)
Definition shown_at (ls : loop_state) (c : int) (r : nat) : PrimString.string :=
  fst (cell_display (ls_sheet ls) (ls_merges ls) (ls_parse_errs ls)
                    (ls_formats ls) (mkRef c (int_of_nat r))).

(* Whether row [r] passes every filter of [fs]. *)
Fixpoint row_passes (ls : loop_state) (fs : ColumnFilters) (r : nat) : bool :=
  match fs with
  | nil => true
  | (c, h) :: rest =>
    if mem_text (shown_at ls c r) h then false else row_passes ls rest r
  end.

(* The rows from [r] on, [count] of them, that pass the filters [fs]. *)
Fixpoint passing_rows (ls : loop_state) (fs : ColumnFilters) (r count : nat)
  : list nat :=
  match count with
  | O => nil
  | S count' =>
    if row_passes ls fs r then r :: passing_rows ls fs (S r) count'
    else passing_rows ls fs (S r) count'
  end.

(* The rows the grid shows: with no filters every one, else those that
   pass them all. *)
Definition visible_rows (ls : loop_state) (count : nat) : list nat :=
  passing_rows ls (ls_filters ls) 0 count.

(* The distinct texts column [c] shows down to the last used row, in
   ascending order. *)
Fixpoint column_texts (ls : loop_state) (c : int) (r count : nat)
    (acc : list PrimString.string) : list PrimString.string :=
  match count with
  | O => acc
  | S count' =>
    column_texts ls c (S r) count' (insert_text (shown_at ls c r) acc)
  end.

Definition column_values (ls : loop_state) (c : int) : list PrimString.string :=
  let '(rows, _) := used_extent (ls_sheet ls) in
  column_texts ls c 0 (nat_of_int rows) nil.

(* The header row: each column's letter with its filter button. *)
Fixpoint header_cells (ls : loop_state) (c count : nat) : itree imguiE unit :=
  match count with
  | O => Ret tt
  | S count' =>
    imgui_table_set_column_index (int_of_nat (S c)) ;;
    table_header_filter (col_label_nat c) (int_of_nat c)
      (filtered (ls_filters ls) (int_of_nat c)) ;;
    header_cells ls (S c) count'
  end.

(* The filter popup of the column whose button was pressed: its
   distinct texts, ticked unless the filter hides them; Apply makes
   the unticked ones the filter, Clear removes it. *)
Definition render_filter_popup (ls : loop_state) : itree imguiE loop_state :=
  fc <- filter_column ;;
  let '(open_, c) := fc in
  if open_ then
    r <- filter_popup (join_texts (column_values ls c))
                      (join_texts (hidden_of (ls_filters ls) c)) ;;
    let '(applied, hid) := r in
    Ret (if applied then set_filters ls (set_filter (ls_filters ls) c (split_texts hid))
         else ls)
  else Ret ls.

(* Scale a column's base width by ls_zoom%, clamped so the grid
   stays usable even at extreme zoom levels and width overrides. *)
Definition zoomed_col_width_of (base zoom_pct : Z) : Z :=
  let raw := Z.div (Z.mul base zoom_pct) 100%Z in
  if Z.ltb raw 20%Z then 20%Z
  else if Z.ltb 600%Z raw then 600%Z
  else raw.

(* Columns without an ls_col_widths override use 80px at 100%. *)
Definition default_col_width : Z := 80%Z.

(* The width at 100% zoom of a column shown [px] pixels wide at zoom
   [zoom_pct]%, to the nearest pixel. *)
Definition unzoomed_width (px zoom_pct : Z) : Z :=
  Z.div (Z.add (Z.mul px 100%Z) (Z.div zoom_pct 2%Z)) zoom_pct.

(* Column [c] dragged to [px] pixels wide at the current zoom takes the
   width that is at 100% zoom, clamped to [20, 600], as one undo step;
   a drag that leaves the column's width as it was changes nothing. *)
Definition do_drag_col_width (ls : loop_state) (c : int) (px : Z)
  : loop_state :=
  let w := clamp_col_width (unzoomed_width px (ls_zoom ls)) in
  let cur :=
    match lookup_col_width (ls_col_widths ls) c with
    | Some w0 => w0
    | None => default_col_width
    end in
  if Z.eqb w cur then ls
  else commit_meta ls "set column width"
         (doc_widths ls (put_col_width (ls_col_widths ls) c w)).

(* The workbook after the grid's frame: the column drag it reports,
   when [resized], applied. *)
Definition apply_col_drag (ls : loop_state) (resized : bool) (c : int)
    (px : Z) : loop_state :=
  if resized then do_drag_col_width ls c px else ls.

Lemma unzoomed_width_smoke :
  unzoomed_width 150 150 = 100%Z /\ unzoomed_width 81 200 = 41%Z.
Proof. vm_compute. split; reflexivity. Qed.

Theorem drag_col_width_smoke :
  let ls := do_drag_col_width initial_loop_state 2 120 in
  lookup_col_width (ls_col_widths ls) 2 = Some 120%Z /\
  ls_dirty ls = true /\ length (ls_undo ls) = 1%nat.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem drag_col_width_unchanged_smoke :
  ls_col_widths (do_drag_col_width initial_loop_state 2 80)
  = ls_col_widths initial_loop_state.
Proof. vm_compute. reflexivity. Qed.

Fixpoint setup_columns_w
    (ws : list (int * Z)) (zoom : Z) (c : nat) (count : nat)
  : itree imguiE unit :=
  match count with
  | O => Ret tt
  | S count' =>
    let base :=
      match lookup_col_width ws (int_of_nat c) with
      | Some w => w
      | None => default_col_width
      end in
    imgui_table_setup_column (col_label_nat c)
      (Uint63.of_Z (zoomed_col_width_of base zoom)) ;;
    setup_columns_w ws zoom (S c) count'
  end.

Definition setup_columns (ls : loop_state) (count : nat) : itree imguiE unit :=
  setup_columns_w (ls_col_widths ls) (ls_zoom ls) 0 count.

Definition num_cols_nat : nat := 260.
Definition num_rows_nat : nat := 200.

(* The workbook after the tab bar's frame: sheet [new_idx] active, then
   the sheet a drag moved, when [moved], from [from] to [to]. *)
Definition apply_tab_bar (ls : loop_state) (new_idx : int) (moved : bool)
    (from to : int) : loop_state :=
  if moved then do_move_sheet (switch_to_sheet ls new_idx) from to
  else switch_to_sheet ls new_idx.

(* The sheet tabs: a click on a tab makes its sheet active, a drag of a
   tab moves its sheet to where the tab is dropped, and a right-click
   makes the tab's sheet active and opens the Rename Sheet prompt
   holding the sheet's name. *)
Definition render_tab_bar (ls : loop_state) : itree imguiE loop_state :=
  r <- imgui_tab_bar_select "sheets" (ls_sheet_names ls) (ls_active ls) ;;
  let '(sel, mv) := r in
  let '(new_idx, ctx) := sel in
  let '(ctx_clicked, ctx_idx) := ctx in
  let '(moved, places) := mv in
  let '(from, to) := places in
  let ls1 := apply_tab_bar ls new_idx moved from to in
  if ctx_clicked then
    let k := if moved then move_index from to ctx_idx else ctx_idx in
    modal_open_with "Rename Sheet" (sheet_name_at ls1 k) ;;
    Ret (switch_to_sheet ls1 k)
  else Ret ls1.

Definition cell_value_z (s : Sheet) (r : CellRef) : option Z :=
  match get_cell s r with
  | CLit n => Some n
  | CForm e =>
    match eval_expr DEFAULT_FUEL (mark_visited empty_visited r) s e with
    | EVal n => Some n
    | _ => None
    end
  | _ => None
  end.

Fixpoint chart_row_values
    (s : Sheet) (row : nat) (col : nat) (count : nat) (acc : list Z) : list Z :=
  match count with
  | O => acc
  | S count' =>
    let r := ref_at col row in
    let acc' :=
      match cell_value_z s r with
      | Some n => acc ++ [n]
      | None => acc
      end in
    chart_row_values s row (S col) count' acc'
  end.

Fixpoint chart_range_values
    (s : Sheet) (row : nat) (count : nat)
    (col_start col_count : nat) (acc : list Z) : list Z :=
  match count with
  | O => acc
  | S count' =>
    let acc' := chart_row_values s row col_start col_count acc in
    chart_range_values s (S row) count' col_start col_count acc'
  end.

Definition chart_values (s : Sheet) (c : Chart) : list Z :=
  let cs := nat_of_int (cell_col_of (chart_tl c)) in
  let ce := nat_of_int (cell_col_of (chart_br c)) in
  let rs := nat_of_int (cell_row_of (chart_tl c)) in
  let re := nat_of_int (cell_row_of (chart_br c)) in
  if andb (Nat.leb cs ce) (Nat.leb rs re)
  then chart_range_values s rs (S (re - rs)) cs (S (ce - cs)) []
  else [].

Definition chart_kind_to_z (k : ChartKind) : Z :=
  match k with
  | ChartLine      => 0%Z
  | ChartBar       => 1%Z
  | ChartPie       => 2%Z
  | ChartScatter   => 3%Z
  | ChartArea      => 4%Z
  | ChartHistogram => 5%Z
  end.

Definition chart_default_title (k : ChartKind) : PrimString.string :=
  match k with
  | ChartLine      => "Line"
  | ChartBar       => "Bar"
  | ChartPie       => "Pie"
  | ChartScatter   => "Scatter"
  | ChartArea      => "Area"
  | ChartHistogram => "Histogram"
  end.

(* A chart's title, or its kind's name when it has none. *)
Definition chart_shown_title (c : Chart) : PrimString.string :=
  if PrimInt63.eqb (PrimString.length (chart_title c)) 0
  then chart_default_title (chart_kind c)
  else chart_title c.

Fixpoint render_charts_aux
    (s : Sheet) (cs : list Chart) : itree imguiE unit :=
  match cs with
  | nil => Ret tt
  | c :: rest =>
    let vs := chart_values s c in
    imgui_chart_render (chart_kind_to_z (chart_kind c)) vs
      (chart_shown_title c) (chart_xlabel c) (chart_ylabel c) ;;
    render_charts_aux s rest
  end.

Definition render_charts (ls : loop_state) : itree imguiE unit :=
  render_charts_aux (ls_sheet ls) (ls_charts ls).

Definition render_grid (ls : loop_state) : itree imguiE loop_state :=
  ok <- imgui_begin_table "grid" (int_of_nat (S num_cols_nat)) ;;
  if ok then
    (* The built-in row-number column and header row are always
       frozen; user freeze panes pin that many more on top. *)
    imgui_table_setup_freeze
      (PrimInt63.add 1 (fst (ls_freeze ls)))
      (PrimInt63.add 1 (snd (ls_freeze ls))) ;;
    imgui_table_setup_column "" 32 ;;
    setup_columns ls num_cols_nat ;;
    table_headers_begin ;;
    header_cells ls 0 num_cols_nat ;;
    let vis := visible_rows ls num_rows_nat in
    imgui_clipper_begin (int_of_nat (List.length vis)) ;;
    ls' <- clipper_loop 8 ls num_cols_nat vis ;;
    imgui_clipper_end ;;
    rz <- imgui_table_column_resized ;;
    imgui_end_table ;;
    let '(resized, cw) := rz in
    let '(c, px) := cw in
    Ret (apply_col_drag ls' resized c px)
  else
    Ret ls.

(* ----- Error tooltips --------------------------------------------- *)

Definition reason_text (rsn : err_reason) : PrimString.string :=
  match rsn with
  | RTooDeep => "an error nested too deeply to trace"
  | RDeleted => "a reference to a deleted cell (#REF!)"
  | RCycle r => PrimString.cat "a circular reference back to " (cell_label r)
  | RDivZero e => PrimString.cat "division by zero in " (show_expr e)
  | RNotFound e => PrimString.cat "no match in " (show_expr e)
  | ROutside e => PrimString.cat "an argument outside its range in " (show_expr e)
  | RTooFew e => PrimString.cat "too few numbers in " (show_expr e)
  | RNoDraw => "a RAND without a drawn value; enter the formula again"
  | RNoSolution e => PrimString.cat "no rate found for " (show_expr e)
  | RWrongType e => PrimString.cat "a value of the wrong type in " (show_expr e)
  end.

Fixpoint path_text (p : list CellRef) : PrimString.string :=
  match p with
  | nil => ""
  | r :: rest =>
    PrimString.cat "via " (PrimString.cat (cell_label r)
                            (PrimString.cat ", " (path_text rest)))
  end.

Definition explain (t : list CellRef * err_reason) : PrimString.string :=
  PrimString.cat "#ERR: "
    (PrimString.cat (path_text (fst t)) (reason_text (snd t))).

(* Why cell [r] shows #PARSE, #ERR or #FUEL, or nothing for a cell
   showing a value. *)
Definition cell_problem (ls : loop_state) (r : CellRef) : PrimString.string :=
  if mem_ref (ls_parse_errs ls) r then
    "#PARSE: the input did not commit, as a formula that does not parse or text the validation rule refuses; the cell keeps its previous content"
  else
    let rr := resolve (ls_merges ls) r in
    match get_cell (ls_sheet ls) rr with
    | CForm e =>
      match eval_expr DEFAULT_FUEL (mark_visited empty_visited rr)
              (ls_sheet ls) e with
      | EErr => explain (why_cell (ls_sheet ls) rr e)
      | EFuel =>
        "#FUEL: the evaluation ran out of steps; the formulas it reads nest or chain too deeply"
      | _ => ""
      end
    | _ => ""
    end.

(* A link cell's URL and how to open it; nothing for other cells. *)
Definition link_tip (ls : loop_state) (r : CellRef) : PrimString.string :=
  let u := cell_url (ls_sheet ls) (ls_merges ls) (ls_parse_errs ls) r in
  if PrimInt63.eqb (PrimString.length u) 0 then ""
  else PrimString.cat u (PrimString.cat newline_str "Ctrl+click to open").

(* Two parts of a tooltip, with a blank line between them when both
   have text. *)
Definition join_tip (a b : PrimString.string) : PrimString.string :=
  if PrimInt63.eqb (PrimString.length a) 0 then b
  else if PrimInt63.eqb (PrimString.length b) 0 then a
  else PrimString.cat a (PrimString.cat newline_str (PrimString.cat newline_str b)).

(* What the tooltip over cell [r] says: why it shows #PARSE, #ERR or
   #FUEL, then a link's URL, then its comments; nothing for a cell
   showing a value with no link and no comments. *)
Definition cell_tip (ls : loop_state) (r : CellRef) : PrimString.string :=
  join_tip (cell_problem ls r)
    (join_tip (link_tip ls r) (thread_text (thread_of (ls_comments ls) r))).

(* The tooltip over the grid cell under the mouse, when that cell
   shows #PARSE, #ERR or #FUEL, links somewhere or has comments. *)
Definition render_cell_tip (ls : loop_state) : itree imguiE unit :=
  h <- hovered_cell ;;
  let '(over, at_) := h in
  let '(c, r) := at_ in
  let tip := if over then cell_tip ls (mkRef c r) else "" in
  if PrimInt63.eqb (PrimString.length tip) 0 then Ret tt
  else imgui_tooltip tip.

(* After Enter commits, advance the selection one row down so the
   user can stream a column of values without reaching for the
   arrow keys.  Clamped at the last row. *)
Definition advance_after_enter (ls : loop_state) : loop_state :=
  match ls_selected ls with
  | None => ls
  | Some r =>
    let r1 := PrimInt63.add (cell_row_of r) 1 in
    let new_r :=
      if PrimInt63.leb (int_of_nat num_rows_nat) r1
      then PrimInt63.sub (int_of_nat num_rows_nat) 1
      else r1 in
    select_cell ls (mkRef (cell_col_of r) new_r)
  end.

(* Advance the selection one column right, clamped at the last column;
   Tab on the grid. *)
Definition advance_after_tab (ls : loop_state) : loop_state :=
  match ls_selected ls with
  | None => ls
  | Some r =>
    let c1 := PrimInt63.add (cell_col_of r) 1 in
    let new_c :=
      if PrimInt63.leb (int_of_nat num_cols_nat) c1
      then PrimInt63.sub (int_of_nat num_cols_nat) 1
      else c1 in
    select_cell ls (mkRef new_c (cell_row_of r))
  end.

(* Count '(' and ')' in the formula-bar text.  The byte-
   exact scan is fine because '(' and ')' are single-byte ASCII even
   under any multi-byte encoding we'd care about. *)
Fixpoint parens_balance_aux (s : PrimString.string) (i : int)
                            (len : int) (fuel : nat) (oc : Z * Z) : Z * Z :=
  let '(o, c) := oc in
  match fuel with
  | O => (o, c)
  | S fuel' =>
    if PrimInt63.leb len i then (o, c)
    else
      let b := PrimString.get s i in
      let oc' :=
        if PrimInt63.eqb b 40%uint63 then (Z.add o 1%Z, c)
        else if PrimInt63.eqb b 41%uint63 then (o, Z.add c 1%Z)
        else (o, c) in
      parens_balance_aux s (PrimInt63.add i 1) len fuel' oc'
  end.

Definition parens_balance (s : PrimString.string) : Z * Z :=
  parens_balance_aux s 0 (PrimString.length s) 4096 (0%Z, 0%Z).

(* Scan the formula-bar text and compute (open, close)
   parenthesis counts.  Equal counts + nonzero ≡ balanced; anything
   else surfaces a small indicator next to the input. *)
Definition parens_indicator (txt : PrimString.string) : PrimString.string :=
  let p := parens_balance txt in
  let opens := fst p in
  let closes := snd p in
  if Z.eqb opens closes then
    if Z.eqb opens 0%Z then ""%pstring
    else "()"%pstring
  else if Z.ltb closes opens then "(...?"%pstring
  else "?)..."%pstring.

Definition render_formula_bar (ls : loop_state) : itree imguiE loop_state :=
  let label :=
    match ls_selected ls with
    | None => ""
    | Some r => cell_label r
    end in
  fbar_ref_label label ;;
  imgui_same_line ;;
  word <- fbar_word ;;
  res <- fbar_input (ls_fbar_text ls) (completions word) ;;
  let '(new_text, enter) := res in
  imgui_same_line ;;
  imgui_text (parens_indicator new_text) ;;
  let ls1 := update_fbar ls new_text in
  Ret (if enter then advance_after_enter (do_commit ls1) else ls1).

(* ----- Status bar ------------------------------------------ *)
(* An aggregate over the active sheet: sum, count, avg, min, max and
   non-empty count, shown at the bottom of the main window after the
   selected cell's label and value.  The aggregate evaluates every
   formula of the sheet, so it is computed once per revision of the
   sheet ([ls_rev]) and cached. *)

Record sheet_agg : Type := mkAgg {
  ag_count    : nat;
  ag_nonempty : nat;
  ag_sum      : Z;
  ag_min      : Z;
  ag_max      : Z;
  ag_has_any  : bool
}.

Definition empty_agg : sheet_agg :=
  mkAgg 0 0 0%Z 0%Z 0%Z false.

Definition merge_z (a : sheet_agg) (v : Z) : sheet_agg :=
  if ag_has_any a then
    mkAgg (S (ag_count a))
          (S (ag_nonempty a))
          (Z.add (ag_sum a) v)
          (if Z.ltb v (ag_min a) then v else ag_min a)
          (if Z.ltb (ag_max a) v then v else ag_max a)
          true
  else
    mkAgg 1 1 v v v true.

Definition merge_nonempty (a : sheet_agg) : sheet_agg :=
  mkAgg (ag_count a) (S (ag_nonempty a)) (ag_sum a)
        (ag_min a) (ag_max a) (ag_has_any a).

(* One cell's contribution to the status-bar aggregate. *)
Definition agg_cell_step (s : Sheet) (acc : sheet_agg) (idx : int)
  : sheet_agg :=
  match PrimArray.get s idx with
  | CEmpty   => acc
  | CLit n   => merge_z acc n
  | CDate d  => merge_z acc d
  | CFloat _ => merge_nonempty acc
  | CStr _   => merge_nonempty acc
  | CHyperlink _ _ => merge_nonempty acc
  | CBool _  => merge_nonempty acc
  | CForm e =>
    let r := mkRef (PrimInt63.mod idx NUM_COLS) (PrimInt63.div idx NUM_COLS) in
    match eval_expr DEFAULT_FUEL (mark_visited empty_visited r) s e with
    | EVal v => merge_z acc v
    | EFVal _ | EValS _ | EValB _ => merge_nonempty acc
    | _ => acc
    end
  end.

Fixpoint walk_sheet_aux (s : Sheet) (idx : int) (fuel : nat)
                       (acc : sheet_agg) : sheet_agg :=
  match fuel with
  | O => acc
  | S fuel' =>
    if PrimInt63.leb GRID_SIZE idx then acc
    else
      walk_sheet_aux s (PrimInt63.add idx 1) fuel'
        (agg_cell_step s acc idx)
  end.

Definition sheet_aggregate (s : Sheet) : sheet_agg :=
  walk_sheet_aux s 0 60000 empty_agg.

(* The extracted recursive walk overflows the stack (one C++ frame
   per grid cell, every frame); the override below keeps the Coq
   Fixpoint as the executable spec and runs the same per-cell step
   through an iterative C++ loop, mirroring the
   find_replace_helpers::replace_in_sheet_impl pattern. *)
Crane Extract Inlined Constant sheet_aggregate =>
  "::status_helpers::aggregate_impl(::Rocqsheet::GRID_SIZE, Render::empty_agg, [&](sheet_agg _acc, int64_t _idx) { return Render::agg_cell_step(%a0, std::move(_acc), _idx); })"
  From "status_helpers.h".

Definition agg_avg (a : sheet_agg) : Z :=
  if Nat.eqb (ag_count a) 0 then 0%Z
  else Z.div (ag_sum a) (Z.of_nat (ag_count a)).

Definition aggregate_text (s : Sheet) : PrimString.string :=
  let a := sheet_aggregate s in
  if ag_has_any a then
    PrimString.cat "Sum: "%pstring (
    PrimString.cat (string_of_z (ag_sum a)) (
    PrimString.cat " | Avg: "%pstring (
    PrimString.cat (string_of_z (agg_avg a)) (
    PrimString.cat " | Count: "%pstring (
    PrimString.cat (string_of_z (Z.of_nat (ag_count a))) (
    PrimString.cat " | Non-empty: "%pstring (
    PrimString.cat (string_of_z (Z.of_nat (ag_nonempty a))) (
    PrimString.cat " | Min: "%pstring (
    PrimString.cat (string_of_z (ag_min a)) (
    PrimString.cat " | Max: "%pstring (
    string_of_z (ag_max a))))))))))))
  else
    "Sheet is empty"%pstring.

(* The number of cells of the rectangle [tl:br]. *)
Definition rect_cell_count (tl br : CellRef) : Z :=
  Z.mul (Z.add (Uint63.to_Z (PrimInt63.sub (cell_col_of br) (cell_col_of tl))) 1)
        (Z.add (Uint63.to_Z (PrimInt63.sub (cell_row_of br) (cell_row_of tl))) 1).

(* Before the aggregate: the selected cell's label and display text,
   or the selected range and its cell count. *)
Definition selection_text (ls : loop_state) : PrimString.string :=
  match ls_selected ls, selection_rect ls with
  | Some r, Some (tl, br) =>
    if cellref_eqb tl br then
      let '(disp, _) :=
        cell_display (ls_sheet ls) (ls_merges ls) (ls_parse_errs ls)
                     (ls_formats ls) r in
      PrimString.cat "Sel: "%pstring (
      PrimString.cat (cell_label r) (
      PrimString.cat " = "%pstring (
      PrimString.cat disp "    "%pstring)))
    else
      PrimString.cat "Sel: "%pstring (
      PrimString.cat (cell_label tl) (
      PrimString.cat ":"%pstring (
      PrimString.cat (cell_label br) (
      PrimString.cat " ("%pstring (
      PrimString.cat (string_of_z (rect_cell_count tl br))
                     " cells)    "%pstring)))))
  | _, _ => ""
  end.

(* The status bar's mark of a protected sheet, then the selection. *)
Definition status_lead (ls : loop_state) : PrimString.string :=
  PrimString.cat (if sheet_protected ls then "Protected    " else "")
    (selection_text ls).

Definition status_bar_text (ls : loop_state) : PrimString.string :=
  PrimString.cat (status_lead ls) (aggregate_text (ls_sheet ls)).

(* [status_bar_text], with the aggregate taken from the cache when it
   holds the current revision.  Each branch draws the text itself: the
   extraction drops the value of a bound [if] whose branches end in
   [Ret]. *)
Definition render_status_bar (ls : loop_state) : itree imguiE unit :=
  hit <- status_lookup (ls_rev ls) ;;
  let '(found, cached) := hit in
  if found then imgui_text (PrimString.cat (status_lead ls) cached)
  else
    let t := aggregate_text (ls_sheet ls) in
    status_store (ls_rev ls) t ;;
    imgui_text (PrimString.cat (status_lead ls) t).

(* ----- PDF export and print preview ------------------------- *)
(* The used rectangle of the active sheet on pages of the chosen
   paper, as many 64-point columns and 16-point rows as fit inside
   half-inch margins: eight columns by 45 rows on US Letter, 8 by 48
   on A4 and 8 by 58 on US Legal.  The pages run down each band of
   columns and then on to the next band.  Each cell shows the text the
   grid shows. *)

Definition pdf_margin : Z := 36%Z.
Definition pdf_cell_w : Z := 64%Z.
Definition pdf_cell_h : Z := 16%Z.

(* The width and height in points of paper [p]: 0 US Letter, 1 A4,
   2 US Legal. *)
Definition paper_size (p : Z) : Z * Z :=
  if Z.eqb p 1 then (595%Z, 842%Z)
  else if Z.eqb p 2 then (612%Z, 1008%Z)
  else (612%Z, 792%Z).

Definition fits (len unit : Z) : nat :=
  Z.to_nat (Z.div (Z.sub len (Z.mul 2 pdf_margin)) unit).

Lemma pages_per_paper :
  map (fun p => (fits (fst (paper_size p)) pdf_cell_w,
                 fits (snd (paper_size p)) pdf_cell_h)) [0; 1; 2]%Z
  = [(8, 45); (8, 48); (8, 58)]%nat.
Proof. vm_compute. reflexivity. Qed.

Definition pdf_text_of_cell (ls : loop_state) (r : CellRef) : PrimString.string :=
  fst (cell_display (ls_sheet ls) (ls_merges ls) (ls_parse_errs ls)
                    (ls_formats ls) r).

(* Row [r] of the page whose top-left cell is (c0, r0), on paper [ph]
   points high: [count] cells from column [c]. *)
Fixpoint pdf_page_row (ls : loop_state) (ph : Z) (c0 r0 c count r : nat)
    (acc : list (Z * Z * PrimString.string))
  : list (Z * Z * PrimString.string) :=
  match count with
  | O => acc
  | S count' =>
    let txt := pdf_text_of_cell ls (cref c r) in
    let acc' :=
      if PrimInt63.eqb (PrimString.length txt) 0 then acc
      else
        let x := Z.add pdf_margin (Z.mul (Z.of_nat (c - c0)) pdf_cell_w) in
        let y := Z.sub (Z.sub ph pdf_margin)
                       (Z.mul (Z.add (Z.of_nat (r - r0)) 1) pdf_cell_h) in
        (x, y, txt) :: acc in
    pdf_page_row ls ph c0 r0 (S c) count' r acc'
  end.

Fixpoint pdf_page_rows (ls : loop_state) (ph : Z) (c0 r0 cols r count : nat)
    (acc : list (Z * Z * PrimString.string))
  : list (Z * Z * PrimString.string) :=
  match count with
  | O => acc
  | S count' =>
    pdf_page_rows ls ph c0 r0 cols (S r) count'
      (pdf_page_row ls ph c0 r0 c0 cols r acc)
  end.

(* The pages of the band of [cols] columns from column [c0], starting
   at row [r0] with [rows_left] rows to go, [per_page] rows to a page. *)
Fixpoint pdf_band (ls : loop_state) (ph : Z) (per_page c0 cols r0 rows_left fuel : nat)
  : list (list (Z * Z * PrimString.string)) :=
  match fuel with
  | O => []
  | S fuel' =>
    if Nat.eqb rows_left 0 then []
    else
      let n := Nat.min per_page rows_left in
      pdf_page_rows ls ph c0 r0 cols r0 n []
        :: pdf_band ls ph per_page c0 cols (r0 + n) (rows_left - n) fuel'
  end.

Fixpoint pdf_bands (ls : loop_state) (pw ph : Z) (c0 cols_left rows fuel : nat)
  : list (list (Z * Z * PrimString.string)) :=
  match fuel with
  | O => []
  | S fuel' =>
    if Nat.eqb cols_left 0 then []
    else
      let n := Nat.min (fits pw pdf_cell_w) cols_left in
      pdf_band ls ph (fits ph pdf_cell_h) c0 n 0 rows 200
        ++ pdf_bands ls pw ph (c0 + n) (cols_left - n) rows fuel'
  end.

(* The pages of the used rectangle on paper [pw] by [ph] points; an
   empty sheet prints one blank page. *)
Definition pdf_pages_on (pw ph : Z) (ls : loop_state)
  : list (list (Z * Z * PrimString.string)) :=
  let '(rows, cols) := used_extent (ls_sheet ls) in
  match pdf_bands ls pw ph 0 (nat_of_int cols) (nat_of_int rows) 260 with
  | [] => [[]]
  | ps => ps
  end.

Definition pdf_path : PrimString.string := "rocqsheet.pdf".

(* Write the pages to [pdf_path] on the paper the preference names. *)
Definition do_pdf_export (ls : loop_state) : itree imguiE loop_state :=
  p <- pref_get "paper" ;;
  let '(pw, ph) := paper_size p in
  ok <- imgui_pdf_emit (pdf_pages_on pw ph ls) pdf_path pw ph ;;
  (if ok then Ret tt else modal_open "Save failed") ;;
  Ret ls.

(* The Print Preview window, while it is open, over the pages PDF
   export would write. *)
Definition render_print_preview (ls : loop_state) : itree imguiE unit :=
  open_ <- preview_open ;;
  if open_ then
    p <- pref_get "paper" ;;
    let '(pw, ph) := paper_size p in
    print_preview (pdf_pages_on pw ph ls) pw ph
  else Ret tt.
