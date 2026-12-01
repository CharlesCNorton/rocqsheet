(* Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License. *)
(* Pure editing operators on [loop_state]: commit, undo / redo / clear,
   sheet switch, row and column insert / delete / swap, find / replace,
   merge, validation, column width, freeze and reseed.  An edit of the
   document pushes a snapshot of everything undo restores, clears the
   redo stack, marks the workbook dirty and advances [ls_rev]. *)

From Corelib Require Import PrimString PrimInt63.
From Stdlib Require Import List BinInt.
From Stdlib.Numbers.Cyclic.Int63 Require Import Uint63.
From Crane Require Extraction.
From Crane Require Import Mapping.NatIntStd Mapping.ZInt.
From Rocqsheet Require Import Rocqsheet.
From Rocqsheet Require Import Parser.
From Rocqsheet Require Import Formatting.
From Rocqsheet Require Import NumberFormat.
From Rocqsheet Require Import Charts.
From Rocqsheet Require Import Merges.
From Rocqsheet Require Import FindReplace.
From Rocqsheet Require Import Sorting.
From Rocqsheet Require Import Shift.
From Rocqsheet Require Import Validation.
From Rocqsheet Require Import Comments.
From Rocqsheet Require Import Conditional.
From Rocqsheet Require Import State.
Import ListNotations.
Import Rocqsheet.

Open Scope int63_scope.
Local Open Scope pstring_scope.

(* ----- Document snapshots ----------------------------------------- *)
(* An [undo_entry] doubles as the value of every field an edit can
   change; [restore] installs one. *)

(* [ls] with the document fields of [d], the given undo and redo
   stacks, the workbook dirty and the revision advanced.  The formula
   bar shows the selected cell as it now stands. *)
Definition restore (ls : loop_state) (d : undo_entry)
    (undo redo : list undo_entry) : loop_state :=
  {| ls_sheet := ue_sheet d;
     ls_selected := ls_selected ls;
     ls_fbar_text :=
       match ls_selected ls with
       | Some r => fbar_for_cell (ue_edit_buf d) (ue_sheet d) r
       | None => ls_fbar_text ls
       end;
     ls_edit_buf := ue_edit_buf d;
     ls_parse_errs := ue_parse_errs d;
     ls_undo := undo;
     ls_redo := redo;
     ls_formats := ue_formats d;
     ls_other_sheets := ls_other_sheets ls;
     ls_active := ls_active ls;
     ls_charts := ue_charts d;
     ls_merges := ue_merges d;
     ls_sheet_names := ls_sheet_names ls;
     ls_show_formulas := ls_show_formulas ls;
     ls_zoom := ls_zoom ls;
     ls_auto_recalc := ls_auto_recalc ls;
     ls_seed := ls_seed ls;
     ls_validation := ue_validation d;
     ls_col_widths := ue_col_widths d;
     ls_freeze := ls_freeze ls;
     ls_named_ranges := ue_named_ranges d;
     ls_comments := ue_comments d;
     ls_filters := ls_filters ls;
     ls_sel_extent := ls_sel_extent ls;
     ls_dirty := true;
     ls_path := ls_path ls;
     ls_protected := ls_protected ls;
     ls_cond := ue_cond d;
     ls_notice := ls_notice ls;
     ls_rev := Z.add (ls_rev ls) 1 |}.

(* Record an edit: the state before it goes on the undo stack under
   [desc], the redo stack empties, and the document becomes [d]. *)
Definition record_doc (ls : loop_state) (desc : PrimString.string)
    (d : undo_entry) : loop_state :=
  restore ls d (trim_undo (snapshot ls desc :: ls_undo ls)) nil.

(* Record an edit of the cells.  On a protected sheet an edit that
   changes a locked cell is refused, and [ls] stays as it is with a
   notice. *)
Definition commit_doc (ls : loop_state) (desc : PrimString.string)
    (d : undo_entry) : loop_state :=
  if negb (sheet_protected ls) then record_doc ls desc d
  else if locked_kept (ls_formats ls) (ls_sheet ls) (ue_sheet d)
  then record_doc ls desc d
  else with_notice ls locked_notice.

(* Record an edit of formats, merges, rows, columns, charts, comments,
   validation rules or column widths, which a protected sheet
   refuses. *)
Definition commit_meta (ls : loop_state) (desc : PrimString.string)
    (d : undo_entry) : loop_state :=
  if sheet_protected ls then with_notice ls protected_notice
  else record_doc ls desc d.

(* The current document with the cells and pending input replaced. *)
Definition doc_cells (ls : loop_state) (s : Sheet)
    (eb : list (CellRef * PrimString.string)) (pe : list CellRef)
  : undo_entry :=
  {| ue_sheet := s;
     ue_edit_buf := eb;
     ue_parse_errs := pe;
     ue_formats := ls_formats ls;
     ue_charts := ls_charts ls;
     ue_merges := ls_merges ls;
     ue_validation := ls_validation ls;
     ue_col_widths := ls_col_widths ls;
     ue_named_ranges := ls_named_ranges ls;
     ue_comments := ls_comments ls;
     ue_cond := ls_cond ls;
     ue_desc := "" |}.

(* The current document with the merge regions replaced. *)
Definition doc_merges (ls : loop_state) (ms : MergeList) : undo_entry :=
  {| ue_sheet := ls_sheet ls;
     ue_edit_buf := ls_edit_buf ls;
     ue_parse_errs := ls_parse_errs ls;
     ue_formats := ls_formats ls;
     ue_charts := ls_charts ls;
     ue_merges := ms;
     ue_validation := ls_validation ls;
     ue_col_widths := ls_col_widths ls;
     ue_named_ranges := ls_named_ranges ls;
     ue_comments := ls_comments ls;
     ue_cond := ls_cond ls;
     ue_desc := "" |}.

(* The current document with the charts replaced. *)
Definition doc_charts (ls : loop_state) (cs : list Chart) : undo_entry :=
  {| ue_sheet := ls_sheet ls;
     ue_edit_buf := ls_edit_buf ls;
     ue_parse_errs := ls_parse_errs ls;
     ue_formats := ls_formats ls;
     ue_charts := cs;
     ue_merges := ls_merges ls;
     ue_validation := ls_validation ls;
     ue_col_widths := ls_col_widths ls;
     ue_named_ranges := ls_named_ranges ls;
     ue_comments := ls_comments ls;
     ue_cond := ls_cond ls;
     ue_desc := "" |}.

(* The current document with the validation rules replaced. *)
Definition doc_validation (ls : loop_state) (vm : ValidationMap)
  : undo_entry :=
  {| ue_sheet := ls_sheet ls;
     ue_edit_buf := ls_edit_buf ls;
     ue_parse_errs := ls_parse_errs ls;
     ue_formats := ls_formats ls;
     ue_charts := ls_charts ls;
     ue_merges := ls_merges ls;
     ue_validation := vm;
     ue_col_widths := ls_col_widths ls;
     ue_named_ranges := ls_named_ranges ls;
     ue_comments := ls_comments ls;
     ue_cond := ls_cond ls;
     ue_desc := "" |}.

(* The current document with the formats replaced. *)
Definition doc_formats (ls : loop_state) (fm : FormatMap) : undo_entry :=
  {| ue_sheet := ls_sheet ls;
     ue_edit_buf := ls_edit_buf ls;
     ue_parse_errs := ls_parse_errs ls;
     ue_formats := fm;
     ue_charts := ls_charts ls;
     ue_merges := ls_merges ls;
     ue_validation := ls_validation ls;
     ue_col_widths := ls_col_widths ls;
     ue_named_ranges := ls_named_ranges ls;
     ue_comments := ls_comments ls;
     ue_cond := ls_cond ls;
     ue_desc := "" |}.

(* The current document with the column widths replaced. *)
Definition doc_widths (ls : loop_state) (ws : list (int * Z)) : undo_entry :=
  {| ue_sheet := ls_sheet ls;
     ue_edit_buf := ls_edit_buf ls;
     ue_parse_errs := ls_parse_errs ls;
     ue_formats := ls_formats ls;
     ue_charts := ls_charts ls;
     ue_merges := ls_merges ls;
     ue_validation := ls_validation ls;
     ue_col_widths := ws;
     ue_named_ranges := ls_named_ranges ls;
     ue_comments := ls_comments ls;
     ue_cond := ls_cond ls;
     ue_desc := "" |}.

(* ----- Commit ------------------------------------------------------ *)

(* The cell that text typed into [r] makes, or [None] for a formula
   that does not parse.  Blank text empties the cell.  Text starting
   with '=' is a formula; its RAND / RANDBETWEEN draws are fixed from
   the workbook seed, and a formula that is just a literal ("=TRUE",
   "=3.14", "="hi"") is stored as that literal.  Any other text is
   classified by [plain_cell]. *)
Definition cell_of_text (seed : Z) (r : CellRef) (txt : PrimString.string)
  : option Cell :=
  if all_whitespace txt then Some CEmpty
  else if starts_with_eq txt then
    match parse_formula (strip_leading_eq txt) with
    | Some e0 =>
      let e := seed_formula seed (Uint63.to_Z (cell_index r)) e0 in
      Some (match e with
            | EBool b  => CBool b
            | EFloat f => CFloat f
            | EStr sv  => CStr sv
            | _        => CForm e
            end)
    | None => None
    end
  else Some (plain_cell txt).

(* Whether the cell's validation rule lets [txt] in.  Clearing a cell
   is always allowed. *)
Definition commit_allowed (vm : ValidationMap) (r : CellRef)
    (txt : PrimString.string) : bool :=
  if all_whitespace txt then true
  else
    match lookup_validation vm r with
    | Some vr => check_rule vr txt
    | None => true
    end.

(* The document after committing [txt] to [r], where [made] is the cell
   the text makes, if any.  A function of its own, so the extraction
   initializes the commit's entry from a call: a [let]-bound [match] is
   declared before it is assigned, and an [undo_entry] has no default
   constructor. *)
Definition commit_entry (ls : loop_state) (r : CellRef)
    (txt : PrimString.string) (made : option Cell) : undo_entry :=
  match made with
  | Some c =>
    doc_cells ls (set_cell (ls_sheet ls) r c)
      (remove_edit (ls_edit_buf ls) r) (remove_ref (ls_parse_errs ls) r)
  | None =>
    doc_cells ls (ls_sheet ls)
      (put_edit (ls_edit_buf ls) r txt) (add_ref (ls_parse_errs ls) r)
  end.

(* Commit [txt] to cell [r].  Text that makes a cell replaces the
   cell's content and drops any pending input there.  Text that does
   not (a formula that does not parse, or, with [validate], text the
   cell's validation rule refuses) leaves the content alone and becomes
   the cell's pending input, which shows as #PARSE.  With [record] the
   commit is an undoable edit.  A locked cell of a protected sheet takes
   neither, and [ls] stays as it is with a notice. *)
Definition commit_core (record validate : bool) (ls : loop_state)
    (r : CellRef) (txt : PrimString.string) : loop_state :=
  if cell_refuses ls r then with_notice ls locked_notice
  else
  let made :=
    if orb (negb validate) (commit_allowed (ls_validation ls) r txt)
    then cell_of_text (ls_seed ls) r txt else None in
  let d := commit_entry ls r txt made in
  if record then commit_doc ls "edit cell" d
  else restore ls d (ls_undo ls) (ls_redo ls).

Definition commit_to (ls : loop_state) (r : CellRef) (txt : PrimString.string)
  : loop_state :=
  commit_core true true ls r txt.

Definition do_commit (ls : loop_state) : loop_state :=
  match ls_selected ls with
  | None => ls
  | Some r => commit_to ls r (ls_fbar_text ls)
  end.

(* ----- Undo / redo / clear ------------------------------------------ *)

Definition do_undo (ls : loop_state) : loop_state :=
  match ls_undo ls with
  | nil => ls
  | u :: rest => restore ls u rest (snapshot ls (ue_desc u) :: ls_redo ls)
  end.

Definition do_redo (ls : loop_state) : loop_state :=
  match ls_redo ls with
  | nil => ls
  | u :: rest =>
    restore ls u (trim_undo (snapshot ls (ue_desc u) :: ls_undo ls)) rest
  end.

(* Empty the active sheet's cells and pending input.  Formats, merges,
   charts, validation rules, widths and names stay. *)
Definition do_clear (ls : loop_state) : loop_state :=
  commit_doc ls "clear sheet" (doc_cells ls new_sheet nil nil).

Lemma commit_core_undo_head : forall validate ls r txt,
  sheet_protected ls = false ->
  exists rest,
    ls_undo (commit_core true validate ls r txt)
    = snapshot ls "edit cell" :: rest.
Proof.
  intros validate ls r txt Hp.
  unfold commit_core, cell_refuses, commit_doc, record_doc, restore,
    trim_undo, undo_max_depth.
  rewrite Hp. cbv zeta. simpl.
  eexists. reflexivity.
Qed.

(* Undo after a commit to an unprotected sheet gives back the document
   as it was. *)
Theorem undo_after_commit_restores : forall ls r txt,
  sheet_protected ls = false ->
  ls_sheet (do_undo (commit_to ls r txt)) = ls_sheet ls
  /\ ls_edit_buf (do_undo (commit_to ls r txt)) = ls_edit_buf ls
  /\ ls_parse_errs (do_undo (commit_to ls r txt)) = ls_parse_errs ls
  /\ ls_formats (do_undo (commit_to ls r txt)) = ls_formats ls.
Proof.
  intros ls r txt Hp. unfold commit_to.
  destruct (commit_core_undo_head true ls r txt Hp) as [rest Hu].
  unfold do_undo. rewrite Hu. simpl.
  repeat split; reflexivity.
Qed.

(* On an unprotected sheet, text the cell's validation rule refuses
   leaves the cell alone and becomes its pending input. *)
Theorem commit_refused_keeps_cell : forall ls r txt vr,
  sheet_protected ls = false ->
  all_whitespace txt = false ->
  lookup_validation (ls_validation ls) r = Some vr ->
  check_rule vr txt = false ->
  ls_sheet (commit_to ls r txt) = ls_sheet ls
  /\ lookup_edit (ls_edit_buf (commit_to ls r txt)) r = Some txt.
Proof.
  intros ls r txt vr Hp Hws Hlk Hchk.
  unfold commit_to, commit_core, cell_refuses, commit_allowed,
    commit_entry, commit_doc, record_doc.
  rewrite Hp, Hws, Hlk. cbv beta iota zeta. rewrite Hchk.
  unfold restore, doc_cells, put_edit. cbn.
  rewrite cellref_eqb_refl. split; reflexivity.
Qed.

(* A locked cell of a protected sheet refuses a commit: the sheet,
   the pending input and the undo history stay as they were. *)
Theorem commit_to_locked_refused : forall ls r txt,
  cell_refuses ls r = true ->
  ls_sheet (commit_to ls r txt) = ls_sheet ls
  /\ ls_edit_buf (commit_to ls r txt) = ls_edit_buf ls
  /\ ls_undo (commit_to ls r txt) = ls_undo ls.
Proof.
  intros ls r txt H. unfold commit_to, commit_core. rewrite H.
  unfold with_notice. cbn. repeat split; reflexivity.
Qed.

(* ----- Sheets ------------------------------------------------------ *)

Definition lookup_sheet_or_new
    (xs : list (int * Sheet)) (k : int) : Sheet :=
  match assoc_int_lookup xs k with
  | Some sh => sh
  | None => new_sheet
  end.

(* Make sheet [new_idx] the active one.  The selection, the pending
   input, the undo history and the column filters belong to the sheet
   being left. *)
Definition switch_to_sheet (ls : loop_state) (new_idx : int) : loop_state :=
  if PrimInt63.eqb new_idx (ls_active ls) then ls
  else
    let stored :=
      (ls_active ls, ls_sheet ls)
        :: assoc_int_remove (ls_other_sheets ls) (ls_active ls) in
    {| ls_sheet := lookup_sheet_or_new stored new_idx;
       ls_selected := None;
       ls_fbar_text := "";
       ls_edit_buf := nil;
       ls_parse_errs := nil;
       ls_undo := nil;
       ls_redo := nil;
       ls_formats := ls_formats ls;
       ls_other_sheets := assoc_int_remove stored new_idx;
       ls_active := new_idx;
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
       ls_filters := nil;
       ls_sel_extent := None;
       ls_dirty := ls_dirty ls;
       ls_path := ls_path ls;
       ls_protected := ls_protected ls;
       ls_cond := ls_cond ls;
       ls_notice := ls_notice ls;
       ls_rev := Z.add (ls_rev ls) 1 |}.

(* ----- Comments ---------------------------------------------------- *)

(* The current document with the comment threads replaced. *)
Definition doc_comments (ls : loop_state) (cm : CommentMap) : undo_entry :=
  {| ue_sheet := ls_sheet ls;
     ue_edit_buf := ls_edit_buf ls;
     ue_parse_errs := ls_parse_errs ls;
     ue_formats := ls_formats ls;
     ue_charts := ls_charts ls;
     ue_merges := ls_merges ls;
     ue_validation := ls_validation ls;
     ue_col_widths := ls_col_widths ls;
     ue_named_ranges := ls_named_ranges ls;
     ue_comments := cm;
     ue_cond := ls_cond ls;
     ue_desc := "" |}.

(* A comment by [author] at [time] added to the active cell's thread,
   as one undo step; empty text adds nothing. *)
Definition do_add_comment (ls : loop_state) (author : PrimString.string)
    (time : Z) (text : PrimString.string) : loop_state :=
  match ls_selected ls with
  | None => ls
  | Some r =>
    if all_whitespace text then ls
    else commit_meta ls "comment"
           (doc_comments ls (add_comment (ls_comments ls) r (author, time, text)))
  end.

(* The active cell's comment thread removed, as one undo step. *)
Definition do_delete_comments (ls : loop_state) : loop_state :=
  match ls_selected ls with
  | None => ls
  | Some r =>
    if has_comments (ls_comments ls) r
    then commit_meta ls "delete comments"
           (doc_comments ls (remove_thread (ls_comments ls) r))
    else ls
  end.

(* ----- Conditional formatting --------------------------------------- *)

(* The current document with the conditional formatting rules
   replaced. *)
Definition doc_cond (ls : loop_state) (cs : list CondRule) : undo_entry :=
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
     ue_cond := cs;
     ue_desc := "" |}.

Definition range_notice : PrimString.string :=
  "Give the range as two cells around a colon, such as A1:D1, or as one cell.".

(* A rule of the active sheet over the range written [range]: cells
   whose value meets operator [op] (numbered as [cond_op_of_z] reads
   it) against [value] take the text colour [color] and the fill
   [fill], each 0xRRGGBB or 0 for none, and bold when [bold].  It goes
   after the sheet's other rules, as one undo step; a range that names
   no range leaves the workbook alone with a notice. *)
Definition do_add_cond (ls : loop_state) (range : PrimString.string) (op : Z)
    (value : PrimString.string) (color fill : Z) (bold : bool) : loop_state :=
  match parse_range_text range with
  | Some (tl, br) =>
    commit_meta ls "conditional format"
      (doc_cond ls (ls_cond ls ++
                    [mkCondRule (ls_active ls) tl br (cond_op_of_z op) value
                       color fill bold]))
  | None => with_notice ls range_notice
  end.

(* The active sheet's rule [n], counting from 0, removed as one undo
   step; a number past its rules changes nothing. *)
Definition do_delete_cond (ls : loop_state) (n : nat) : loop_state :=
  if Nat.ltb n (List.length (rules_of_sheet (ls_cond ls) (ls_active ls)))
  then commit_meta ls "delete conditional format"
         (doc_cond ls (drop_sheet_rule (ls_cond ls) (ls_active ls) n))
  else ls.

(* ----- Charts ------------------------------------------------------ *)

(* A chart of [kind] over the range written [range], with a title and
   axis labels, added as one undo step; None when [range] names no
   range. *)
Definition do_add_chart (ls : loop_state) (range : PrimString.string)
    (kind : ChartKind) (title xlabel ylabel : PrimString.string)
  : option loop_state :=
  match parse_range_text range with
  | Some (tl, br) =>
    Some (commit_meta ls "new chart"
            (doc_charts ls (mkChart kind tl br title xlabel ylabel
                              :: ls_charts ls)))
  | None => None
  end.

(* ----- Sheet order ------------------------------------------------ *)

(* Where place [k] goes when the item at [from] moves to [to] and the
   items between shift over one place to make room. *)
Definition move_index (from to k : int) : int :=
  if PrimInt63.eqb k from then to
  else if andb (PrimInt63.ltb from k) (PrimInt63.leb k to) then k - 1
  else if andb (PrimInt63.leb to k) (PrimInt63.ltb k from) then k + 1
  else k.

(* The name at place [k] of [xs], whose head is at place [i]. *)
Fixpoint name_at (xs : list PrimString.string) (i k : int) : PrimString.string :=
  match xs with
  | nil => ""
  | x :: rest => if PrimInt63.eqb i k then x else name_at rest (i + 1) k
  end.

(* The names of [all] after the move of [from] to [to], from place [p]
   on, one for each element of [rest]. *)
Fixpoint moved_names (all rest : list PrimString.string) (p from to : int)
  : list PrimString.string :=
  match rest with
  | nil => nil
  | _ :: rest' =>
    name_at all 0 (move_index to from p)
      :: moved_names all rest' (p + 1) from to
  end.

Fixpoint name_count (xs : list PrimString.string) : int :=
  match xs with
  | nil => 0
  | _ :: rest => name_count rest + 1
  end.

Fixpoint moved_sheets (xs : list (int * Sheet)) (from to : int)
  : list (int * Sheet) :=
  match xs with
  | nil => nil
  | (k, s) :: rest => (move_index from to k, s) :: moved_sheets rest from to
  end.

(* The conditional formatting rules following their sheets' move. *)
Fixpoint move_cond_sheets (from to : int) (cs : list CondRule)
  : list CondRule :=
  match cs with
  | nil => nil
  | c :: rest =>
    rule_on_sheet (move_index from to (cr_sheet c)) c
      :: move_cond_sheets from to rest
  end.

(* Move sheet [from], its cells and its name, to place [to], the sheets
   between shifting over one place.  The active sheet stays active
   wherever it lands, with its selection and undo history.  A place
   outside the workbook leaves it unchanged. *)
Definition do_move_sheet (ls : loop_state) (from to : int) : loop_state :=
  let n := name_count (ls_sheet_names ls) in
  if orb (PrimInt63.eqb from to)
         (orb (negb (PrimInt63.ltb from n)) (negb (PrimInt63.ltb to n)))
  then ls
  else
    {| ls_sheet := ls_sheet ls;
       ls_selected := ls_selected ls;
       ls_fbar_text := ls_fbar_text ls;
       ls_edit_buf := ls_edit_buf ls;
       ls_parse_errs := ls_parse_errs ls;
       ls_undo := ls_undo ls;
       ls_redo := ls_redo ls;
       ls_formats := ls_formats ls;
       ls_other_sheets := moved_sheets (ls_other_sheets ls) from to;
       ls_active := move_index from to (ls_active ls);
       ls_charts := ls_charts ls;
       ls_merges := ls_merges ls;
       ls_sheet_names :=
         moved_names (ls_sheet_names ls) (ls_sheet_names ls) 0 from to;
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
       ls_protected := map (move_index from to) (ls_protected ls);
       ls_cond := move_cond_sheets from to (ls_cond ls);
       ls_notice := ls_notice ls;
       ls_rev := ls_rev ls |}.

Lemma move_index_right_smoke :
  map (move_index 0 2) [0; 1; 2; 3] = [2; 0; 1; 3].
Proof. vm_compute. reflexivity. Qed.

Lemma move_index_left_smoke :
  map (move_index 3 1) [0; 1; 2; 3; 4] = [0; 2; 3; 1; 4].
Proof. vm_compute. reflexivity. Qed.

Theorem move_sheet_names_smoke :
  firstn 4 (ls_sheet_names (do_move_sheet initial_loop_state 0 2))
  = ["Sheet 2"; "Sheet 3"; "Sheet 1"; "Sheet 4"].
Proof. vm_compute. reflexivity. Qed.

(* The active sheet 0 lands at place 2, and sheet 1, which holds the
   sales data, moves down to place 0. *)
Theorem move_sheet_keeps_contents_smoke :
  let ls := do_move_sheet initial_loop_state 0 2 in
  ls_active ls = 2 /\ map fst (ls_other_sheets ls) = [0].
Proof. vm_compute. split; reflexivity. Qed.

Theorem move_sheet_outside_unchanged_smoke :
  ls_sheet_names (do_move_sheet initial_loop_state 3 16)
  = ls_sheet_names initial_loop_state.
Proof. vm_compute. reflexivity. Qed.

Definition cond_apply (b : bool) (f : loop_state -> loop_state)
    (ls : loop_state) : loop_state :=
  if b then f ls else ls.

(* Inlined at every call site, so a call that is not taken costs
   nothing and a taken one moves the state into [f]. *)
Crane Extract Inlined Constant cond_apply =>
  "(%a0 ? %a1(std::move(%a2)) : (%a2))".

(* ----- Row and column edits ----------------------------------------- *)

(* A cell-keyed table with every key moved by the edit; entries whose
   cell the edit deletes are dropped. *)
Fixpoint ge_map_keyed {A : Type} (ge : grid_edit) (xs : list (CellRef * A))
  : list (CellRef * A) :=
  match xs with
  | nil => nil
  | (r, v) :: rest =>
    match ge_map_ref ge r with
    | Some r' => (r', v) :: ge_map_keyed ge rest
    | None => ge_map_keyed ge rest
    end
  end.

Fixpoint ge_map_refs (ge : grid_edit) (xs : list CellRef) : list CellRef :=
  match xs with
  | nil => nil
  | r :: rest =>
    match ge_map_ref ge r with
    | Some r' => r' :: ge_map_refs ge rest
    | None => ge_map_refs ge rest
    end
  end.

Fixpoint ge_map_names (ge : grid_edit)
    (xs : list (PrimString.string * CellRef))
  : list (PrimString.string * CellRef) :=
  match xs with
  | nil => nil
  | (n, r) :: rest =>
    match ge_map_ref ge r with
    | Some r' => (n, r') :: ge_map_names ge rest
    | None => ge_map_names ge rest
    end
  end.

Fixpoint ge_map_merges (ge : grid_edit) (ms : MergeList) : MergeList :=
  match ms with
  | nil => nil
  | (tl, br) :: rest =>
    match ge_map_range ge tl br with
    | Some m => m :: ge_map_merges ge rest
    | None => ge_map_merges ge rest
    end
  end.

Fixpoint ge_map_charts (ge : grid_edit) (cs : list Chart) : list Chart :=
  match cs with
  | nil => nil
  | c :: rest =>
    match ge_map_range ge (chart_tl c) (chart_br c) with
    | Some (tl, br) =>
      mkChart (chart_kind c) tl br (chart_title c) (chart_xlabel c)
        (chart_ylabel c) :: ge_map_charts ge rest
    | None => ge_map_charts ge rest
    end
  end.

(* The conditional formatting rules of sheet [k] move with a row or
   column edit there, and a rule whose range is deleted goes. *)
Fixpoint ge_map_conds (ge : grid_edit) (k : int) (cs : list CondRule)
  : list CondRule :=
  match cs with
  | nil => nil
  | c :: rest =>
    if PrimInt63.eqb (cr_sheet c) k then
      match ge_map_range ge (cr_tl c) (cr_br c) with
      | Some (tl, br) => rule_over tl br c :: ge_map_conds ge k rest
      | None => ge_map_conds ge k rest
      end
    else c :: ge_map_conds ge k rest
  end.

Fixpoint ge_map_widths_aux (ge : grid_edit) (ws : list (int * Z))
  : list (int * Z) :=
  match ws with
  | nil => nil
  | (c, w) :: rest =>
    let p := ge_at ge in
    if PrimInt63.ltb c p then (c, w) :: ge_map_widths_aux ge rest
    else if ge_insert ge then
      let c' := PrimInt63.add c 1 in
      if PrimInt63.ltb c' NUM_COLS then (c', w) :: ge_map_widths_aux ge rest
      else ge_map_widths_aux ge rest
    else if PrimInt63.eqb c p then ge_map_widths_aux ge rest
    else (PrimInt63.sub c 1, w) :: ge_map_widths_aux ge rest
  end.

(* Column widths move with a column edit; a row edit leaves them. *)
Definition ge_map_widths (ge : grid_edit) (ws : list (int * Z))
  : list (int * Z) :=
  if ge_rows ge then ws else ge_map_widths_aux ge ws.

(* Insert or delete a row or column of the active sheet.  Formulas,
   pending input, formats, validation rules, merges, charts, named
   ranges and, for a column, widths all move with the cells. *)
Definition apply_grid_edit (ls : loop_state) (ge : grid_edit)
    (desc : PrimString.string) : loop_state :=
  commit_meta ls desc
    {| ue_sheet := ge_edit_sheet ge (ls_sheet ls);
       ue_edit_buf := ge_map_keyed ge (ls_edit_buf ls);
       ue_parse_errs := ge_map_refs ge (ls_parse_errs ls);
       ue_formats := ge_map_keyed ge (ls_formats ls);
       ue_charts := ge_map_charts ge (ls_charts ls);
       ue_merges := ge_map_merges ge (ls_merges ls);
       ue_validation := ge_map_keyed ge (ls_validation ls);
       ue_col_widths := ge_map_widths ge (ls_col_widths ls);
       ue_named_ranges := ge_map_names ge (ls_named_ranges ls);
       ue_comments := ge_map_keyed ge (ls_comments ls);
       ue_cond := ge_map_conds ge (ls_active ls) (ls_cond ls);
       ue_desc := "" |}.

Definition do_insert_row (ls : loop_state) : loop_state :=
  match ls_selected ls with
  | None => ls
  | Some r => apply_grid_edit ls (mkGridEdit true true (cell_row_of r))
                "insert row"
  end.

Definition do_delete_row (ls : loop_state) : loop_state :=
  match ls_selected ls with
  | None => ls
  | Some r => apply_grid_edit ls (mkGridEdit true false (cell_row_of r))
                "delete row"
  end.

Definition do_insert_col (ls : loop_state) : loop_state :=
  match ls_selected ls with
  | None => ls
  | Some r => apply_grid_edit ls (mkGridEdit false true (cell_col_of r))
                "insert column"
  end.

Definition do_delete_col (ls : loop_state) : loop_state :=
  match ls_selected ls with
  | None => ls
  | Some r => apply_grid_edit ls (mkGridEdit false false (cell_col_of r))
                "delete column"
  end.

(* A cell's format moves down with it when a row is inserted above,
   and a column delete drops the rule of the deleted cell. *)
Theorem insert_row_moves_format_smoke :
  let a3 := mkRef 0 2%uint63 in
  let f := mkFormat true 0%Z false AlignLeft NFInteger true in
  ge_map_keyed (mkGridEdit true true 1%uint63) [(a3, f)]
  = [(mkRef 0 3%uint63, f)].
Proof. vm_compute. reflexivity. Qed.

Theorem delete_col_drops_validation_smoke :
  let b1 := mkRef 1%uint63 0 in
  ge_map_keyed (mkGridEdit false false 1%uint63)
    [(b1, VRIntBetween 0%Z 9%Z); (mkRef 2%uint63 0, VROneOf ["x"])]
  = [(mkRef 1%uint63 0, VROneOf ["x"])].
Proof. vm_compute. reflexivity. Qed.

(* ----- Row swap ---------------------------------------------------- *)

(* [r] with rows [a] and [b] exchanged. *)
Definition swap_row_ref (a b : int) (r : CellRef) : CellRef :=
  if negb (valid_ref r) then r
  else
    let row := cell_row_of r in
    if PrimInt63.eqb row a then mkRef (cell_col_of r) b
    else if PrimInt63.eqb row b then mkRef (cell_col_of r) a
    else r.

Fixpoint swap_keyed {A : Type} (a b : int) (xs : list (CellRef * A))
  : list (CellRef * A) :=
  match xs with
  | nil => nil
  | (r, v) :: rest => (swap_row_ref a b r, v) :: swap_keyed a b rest
  end.

Fixpoint swap_refs (a b : int) (xs : list CellRef) : list CellRef :=
  match xs with
  | nil => nil
  | r :: rest => swap_row_ref a b r :: swap_refs a b rest
  end.

(* A merge region inside one row moves with that row; a region over
   several rows stays. *)
Fixpoint swap_merges (a b : int) (ms : MergeList) : MergeList :=
  match ms with
  | nil => nil
  | (tl, br) :: rest =>
    (if PrimInt63.eqb (cell_row_of tl) (cell_row_of br)
     then (swap_row_ref a b tl, swap_row_ref a b br)
     else (tl, br)) :: swap_merges a b rest
  end.

(* Exchange the selected row with the one below it, with the pending
   input, formats, validation rules and one-row merges of both rows. *)
Definition do_swap_with_next_row (ls : loop_state) : loop_state :=
  match ls_selected ls with
  | None => ls
  | Some r =>
    let a := cell_row_of r in
    let b := PrimInt63.add a 1 in
    if PrimInt63.leb NUM_ROWS b then ls
    else
      commit_meta ls "swap rows"
        {| ue_sheet := swap_rows (ls_sheet ls) a b;
           ue_edit_buf := swap_keyed a b (ls_edit_buf ls);
           ue_parse_errs := swap_refs a b (ls_parse_errs ls);
           ue_formats := swap_keyed a b (ls_formats ls);
           ue_charts := ls_charts ls;
           ue_merges := swap_merges a b (ls_merges ls);
           ue_validation := swap_keyed a b (ls_validation ls);
           ue_col_widths := ls_col_widths ls;
           ue_named_ranges := ls_named_ranges ls;
           ue_comments := ls_comments ls;
           ue_cond := ls_cond ls;
           ue_desc := "" |}
  end.

(* ----- Find / replace ---------------------------------------------- *)

(* Walk every cell of the sheet by index, lifting [replace_int_in_expr]
   through any [CForm] cell.  The extraction runs the same walk as a
   loop. *)
Fixpoint replace_in_sheet_aux (from to : Z) (s : Sheet) (idx : int)
    (fuel : nat) : Sheet :=
  match fuel with
  | O => s
  | S fuel' =>
    if PrimInt63.leb GRID_SIZE idx then s
    else
      let s' :=
        match PrimArray.get s idx with
        | CForm e =>
          PrimArray.set s idx (CForm (replace_int_in_expr from to e))
        | _ => s
        end in
      replace_in_sheet_aux from to s' (PrimInt63.add idx 1) fuel'
  end.

Definition replace_in_sheet (from to : Z) (s : Sheet) : Sheet :=
  replace_in_sheet_aux from to s 0 60000.

Crane Extract Inlined Constant replace_in_sheet =>
  "::find_replace_helpers::replace_in_sheet_impl(::Rocqsheet::GRID_SIZE, %a2, [&](const ::Rocqsheet::Expr& _e) { return ::FindReplace::replace_int_in_expr(%a0, %a1, _e); })"
  From "find_replace_helpers.h".

(* Replace the integer literal [from] by [to] in every formula. *)
Definition do_replace (ls : loop_state) (from to : Z) : loop_state :=
  commit_doc ls "replace"
    (doc_cells ls (replace_in_sheet from to (ls_sheet ls))
       (ls_edit_buf ls) (ls_parse_errs ls)).

(* ----- Merge ------------------------------------------------------- *)

Definition do_merge_right (ls : loop_state) : loop_state :=
  match ls_selected ls with
  | None => ls
  | Some r =>
    let right_c := PrimInt63.add (cell_col_of r) 1 in
    if PrimInt63.leb NUM_COLS right_c then ls
    else
      let br := mkRef right_c (cell_row_of r) in
      commit_meta ls "merge cells" (doc_merges ls (add_merge (ls_merges ls) r br))
  end.

(* ----- Validation / width / freeze / seed operators ---------------- *)

(* Install the selected cell's validation rule from its "lo..hi" or
   "a|b|c" text.  Blank text removes the rule; text that is not a rule
   changes nothing. *)
Definition do_set_validation (ls : loop_state) (txt : PrimString.string)
  : loop_state :=
  match ls_selected ls with
  | None => ls
  | Some r =>
    if all_whitespace txt then
      commit_meta ls "clear validation"
        (doc_validation ls (remove_validation (ls_validation ls) r))
    else
      match rule_of_text txt with
      | Some vr =>
        commit_meta ls "set validation"
          (doc_validation ls (put_validation (ls_validation ls) r vr))
      | None => ls
      end
  end.

Definition do_clear_validation (ls : loop_state) : loop_state :=
  match ls_selected ls with
  | None => ls
  | Some r =>
    commit_meta ls "clear validation"
      (doc_validation ls (remove_validation (ls_validation ls) r))
  end.

(* Set the selected cell's column width from prompt text, clamped to
   [20, 600] pixels.  Text that is not an integer reverts the column to
   the default width. *)
Definition col_width_min : Z := 20%Z.
Definition col_width_max : Z := 600%Z.

Definition clamp_col_width (w : Z) : Z :=
  if Z.ltb w col_width_min then col_width_min
  else if Z.ltb col_width_max w then col_width_max
  else w.

Definition do_set_col_width (ls : loop_state) (txt : PrimString.string)
  : loop_state :=
  match ls_selected ls with
  | None => ls
  | Some r =>
    let c := cell_col_of r in
    let ws :=
      match parse_int_literal txt with
      | Some w => put_col_width (ls_col_widths ls) c (clamp_col_width w)
      | None => remove_col_width (ls_col_widths ls) c
      end in
    commit_meta ls "set column width" (doc_widths ls ws)
  end.

(* [ls] with the frozen pane counts replaced. *)
Definition set_freeze (ls : loop_state) (fz : int * int) : loop_state :=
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
     ls_freeze := fz;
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

(* Freeze the columns left of and the rows above the selected cell;
   selecting A1 unfreezes. *)
Definition do_freeze_at_selection (ls : loop_state) : loop_state :=
  match ls_selected ls with
  | None => ls
  | Some r => set_freeze ls (cell_col_of r, cell_row_of r)
  end.

Definition do_unfreeze (ls : loop_state) : loop_state :=
  set_freeze ls (0, 0).

(* Re-derive the workbook seed from the wall clock.  Existing cells
   keep their fixed draws; commits from here on draw from the new
   seed. *)
Definition do_reseed (ls : loop_state) : loop_state :=
  let new_seed :=
    Z.modulo (Z.add wall_clock_seconds
                    (Z.mul 7919%Z (Z.modulo (ls_seed ls) RAND_M)))
             RAND_M in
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
     ls_seed := new_seed;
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
