(* Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License. *)
(* Effect interface for the ImGui front-end.  Each constructor of
   [imguiE] corresponds one-to-one with a function in
   [src/imgui_helpers.h]. *)

From Corelib Require Import PrimString PrimInt63.
From Stdlib Require Import BinInt List.
From Crane Require Extraction.
From Crane Require Import Mapping.NatIntStd Mapping.ZInt.
From Crane Require Import Monads.ITree.
Open Scope itree_scope.

(* Outcome of a cell selectable for one frame.  [CellExtended] is a
   Shift+click on the cell, or the left button, pressed on another
   cell, dragged onto it: the selection grows to reach the cell. *)
Inductive cell_event : Type :=
  | CellNone
  | CellSelected
  | CellDoubleClicked
  | CellExtended.

Inductive imguiE : Type -> Type :=
  | EShouldClose      : imguiE bool
  | EPollEvents       : imguiE unit
  | ENewFrame         : imguiE unit
  | ERenderFrame      : imguiE unit
  | EFullViewport     : imguiE unit
  | EBeginWindow      : PrimString.string -> imguiE unit
  | EEndWindow        : imguiE unit
  | EText             : PrimString.string -> imguiE unit
  | ETextErr          : PrimString.string -> imguiE unit
  | ESeparator        : imguiE unit
  | EBeginTable       : PrimString.string -> int -> imguiE bool
  | EEndTable         : imguiE unit
  | ETableSetupFreeze : int -> int -> imguiE unit
  | ETableSetupColumn : PrimString.string -> int -> imguiE unit
  | ETableHeadersRow  : imguiE unit
  | ETableNextRow     : imguiE unit
  | ETableSetCol      : int -> imguiE unit
  | EClipperBegin     : int -> imguiE unit
  | EClipperStep      : imguiE bool
  | EClipperGetStart  : imguiE int
  | EClipperGetEnd    : imguiE int
  | EClipperEnd       : imguiE unit
  | ESelectable       : int -> int -> bool -> bool -> PrimString.string ->
                        imguiE cell_event
  (* Same as ESelectable plus formatting: bold, packed RGB foreground
     colour, border, alignment encoded as Z (0=left,1=center,2=right). *)
  | ESelectableFmt    : int -> int -> bool -> bool -> PrimString.string ->
                        bool -> Z -> bool -> Z -> imguiE cell_event
  (* InputText returns (current_buffer, enter_pressed). *)
  | EInputText        : PrimString.string -> PrimString.string ->
                        imguiE (PrimString.string * bool)
  | EBeginMenuBar     : imguiE bool
  | EEndMenuBar       : imguiE unit
  | EBeginMenu        : PrimString.string -> imguiE bool
  | EEndMenu          : imguiE unit
  | EMenuItem         : PrimString.string -> bool -> imguiE bool
  (* Sets the next-window flag so the upcoming begin_window opens
     a menu-bar-enabled window. *)
  | ENextWindowMenuBar : imguiE unit
  (* Pins the next [begin_window] to a specific position and size on
     first launch only (subsequent frames respect any user drag /
     resize). *)
  | ENextWindowInitialPosSize : Z -> Z -> Z -> Z -> imguiE unit
  | EFileRead         : PrimString.string -> imguiE (PrimString.string * bool)
  | EFileWrite        : PrimString.string -> PrimString.string -> imguiE bool
  (* Atomic save: write content to [path].tmp, fsync, then rename to
     [path].  Rotates [path].bak.1 ... [path].bak.3 before the rename
     so the last three save snapshots survive a midpoint crash.
     Returns [true] on success. *)
  | EFileSaveAtomic   : PrimString.string -> PrimString.string -> imguiE bool
  (* Lock document [path] for this process through an advisory lock on
     the side file [path].lock, so the document itself is never created
     or renamed by locking.  Returns [true] when this process holds the
     lock (already or now) and [false] when another process does. *)
  | EFileLock         : PrimString.string -> imguiE bool
  (* Maintain a per-user "Open Recent" file at
     ~/.config/rocqsheet/recent.  [ERecentRecord p] prepends [p],
     dedupes, caps the list at 10, atomically rewrites the file.
     [ERecentList] returns the current list (newest first). *)
  | ERecentRecord     : PrimString.string -> imguiE unit
  | ERecentList       : imguiE (list PrimString.string)
  (* Reusable modal framework.  Popup visibility and the
     text-input buffers live C++-side in modal_helpers; the tree sees
     each modal as an effect reporting the user's committed answer.
     [EModalOpen id] arms the popup named [id]. *)
  | EModalOpen        : PrimString.string -> imguiE unit
  (* Render a confirm modal (id, message).  Returns 0 while pending
     or closed, 1 on the OK frame, 2 on the Cancel frame. *)
  | EModalConfirm     : PrimString.string -> PrimString.string -> imguiE Z
  (* Render the Find / Replace modal.  Returns
     (done, (find_text, replace_text)); [done] is true exactly on
     the frame Replace All is clicked. *)
  | EModalFindReplace : imguiE (bool * (PrimString.string * PrimString.string))
  (* Three-button confirm (id, message, b1, b2, b3).
     Returns 0 while pending or closed, 1 / 2 / 3 on a button frame. *)
  | EModalConfirm3    : PrimString.string -> PrimString.string ->
                        PrimString.string -> PrimString.string ->
                        PrimString.string -> imguiE Z
  (* Sheet-rename (and future single-field) prompt: returns
     (done, text) where done is true exactly on the OK frame. *)
  | EModalTextPrompt  : PrimString.string -> PrimString.string ->
                        imguiE (bool * PrimString.string)
  (* True at most once per 30-second window (C++ monotonic
     clock); gates the autosave write. *)
  | EAutosaveDue      : imguiE bool
  (* True when file [a] exists and is newer than file [b]
     (or [b] is missing). *)
  | EFileNewer        : PrimString.string -> PrimString.string -> imguiE bool
  | EFileDelete       : PrimString.string -> imguiE unit
  (* Drive glfwSetWindowShouldClose, to cancel a close while
     the save-confirm modal runs and to re-request it afterwards. *)
  | ESetShouldClose   : bool -> imguiE unit
  | EClipboardGet     : imguiE PrimString.string
  | EClipboardSet     : PrimString.string -> imguiE unit
  | ECtrlKeyPressed   : PrimString.string -> imguiE bool
  | ECtrlShiftKeyPressed : PrimString.string -> imguiE bool
  | EKeyPressed       : PrimString.string -> imguiE bool
  | ECtrlArrowPressed : PrimString.string -> imguiE bool
  | ESameLine         : imguiE unit
  | EFbarRefLabel     : PrimString.string -> imguiE unit
  (* Renders a tab bar.  [names] supplies the per-tab labels; the tab
     count is the list length.  Returns the selected tab index and
     whether a tab was right-clicked this frame, with that tab's index;
     then whether a drag of a tab ended this frame with the tabs in a
     new order, with the place the tab came from and the place it was
     dropped at.  The tabs are shown again in the order of [names] on
     the next frame.  When [current] differs from the index the helper
     returned the frame before, the workbook switched sheets on its own
     (a load, say), and the helper selects tab [current]. *)
  | ETabBarSelect     : PrimString.string -> list PrimString.string ->
                        int ->
                        imguiE ((int * (bool * int)) * (bool * (int * int)))
  (* Inline chart drawing.  [kind] is encoded as Z (0=line, 1=bar,
     2=pie, 3=scatter, 4=area, 5=histogram); [values] is the
     row-major list of cell values in the chart's range; the title
     shows at the chart's top left, the y-axis label at its top right
     and the x-axis label under the plot. *)
  | EChartRender      : Z -> list Z -> PrimString.string ->
                        PrimString.string -> PrimString.string -> imguiE unit
  (* Emit a PDF 1.4 file at [path] with pages of the given width and
     height in points.  Each page is a flat list of (x, y, text) tuples
     in PDF coordinates already, so the C++ side never needs to know
     the spreadsheet's [Cell] layout.  Returns [true] on successful
     write. *)
  | EPdfEmit          : list (list (Z * Z * PrimString.string))
                        -> PrimString.string -> Z -> Z -> imguiE bool
  (* Release this process's lock on document [path]. *)
  | EFileUnlock       : PrimString.string -> imguiE unit
  (* The status-bar text cached for revision [rev]: (true, text) when
     the cache holds that revision, (false, "") otherwise. *)
  | EStatusLookup     : Z -> imguiE (bool * PrimString.string)
  | EStatusStore      : Z -> PrimString.string -> imguiE unit
  (* True while a text field (the formula bar or a prompt) has the
     keyboard, so key presses belong to it. *)
  | EWantTextInput    : imguiE bool
  (* The file an Open is waiting on while the unsaved-changes prompt
     is up. *)
  | EPendingOpenSet   : PrimString.string -> imguiE unit
  | EPendingOpenGet   : imguiE PrimString.string
  (* A press of the named key with Shift held and neither Ctrl nor
     Alt: the selection-extending twin of [EKeyPressed]. *)
  | EShiftKeyPressed  : PrimString.string -> imguiE bool
  (* The app's last copy: its text and the cell it was copied from. *)
  | EClipOriginSet    : PrimString.string -> int -> int -> imguiE unit
  (* Whether the text is the app's last copy, and the cell it was copied
     from. *)
  | EClipOrigin       : PrimString.string -> imguiE (bool * (int * int))
  (* A display preference, kept per user outside the workbook, by key:
     "theme" (0 light, 1 dark, 2 high-contrast light, 3 high-contrast
     dark), "font_px" (the text size in pixels at 100% scale),
     "ui_scale" (a percentage), "accessible" (0 or 1) and "paper"
     (0 US Letter, 1 A4, 2 US Legal); reading
     "text_px" or "scale_pct" gives the text size or scale in effect,
     which accessibility mode raises to at least 18 px and 125%.  A
     value outside the key's range is not stored. *)
  | EPrefGet          : PrimString.string -> imguiE Z
  | EPrefSet          : PrimString.string -> Z -> imguiE unit
  (* [EModalOpen id] with the text field of the prompt [id] holding the
     given text when it opens. *)
  | EModalOpenWith    : PrimString.string -> PrimString.string ->
                        imguiE unit
  (* Inside the grid table after its rows: on the frame a drag of a
     column border ends, (true, (c, w)) with the grid column c and the
     width w it was dragged to, in pixels at the current zoom and the
     default text size; (false, (0, 0)) otherwise. *)
  | ETableColumnResized : imguiE (bool * (int * Z))
  (* The formula bar's text field, given its text and the calls to
     suggest for the name being typed, one per line: (the text after
     this frame, whether Enter was pressed this frame).  While it has
     the keyboard the suggestions show below it; Up and Down highlight
     one and Tab replaces the name with the highlighted call's
     opening. *)
  | EFbarInput        : PrimString.string -> PrimString.string ->
                        imguiE (PrimString.string * bool)
  (* The byte offset of the formula bar's cursor in the given text:
     where the cursor last was, when that was in this text, else the
     end of the text. *)
  | EFbarCursor       : PrimString.string -> imguiE int
  (* Hand the formula bar the keyboard on the next frame, with its
     cursor at the given byte offset. *)
  | EFbarFocus        : int -> imguiE unit
  (* The Insert Function dialog over a catalogue of one line per
     function, its call, a tab and its description: (true, name) on the
     frame a function is chosen, (false, "") otherwise. *)
  | EFunctionPicker   : PrimString.string -> imguiE (bool * PrimString.string)
  (* The name being typed before the formula bar's cursor on the last
     frame it had the keyboard: the letters and underscores there in a
     formula; empty when it does not have the keyboard. *)
  | EFbarWord         : imguiE PrimString.string
  (* The Goal Seek dialog, its first field holding the text it was
     opened with: (true, (cell to set, (value, cell to change))) on the
     frame it is confirmed, (false, _) otherwise. *)
  | EModalGoalSeek    : imguiE (bool * (PrimString.string *
                                        (PrimString.string * PrimString.string)))
  (* A notice showing the text it was opened with, until OK. *)
  | EModalNotice      : PrimString.string -> imguiE unit
  (* The grid cell under the mouse this frame: (true, (column, row)), or
     (false, _) when the mouse is over none. *)
  | EHoveredCell      : imguiE (bool * (int * int))
  (* A tooltip at the mouse showing the text. *)
  | ETooltip          : PrimString.string -> imguiE unit
  (* The New Chart dialog, its range field holding the text it was
     opened with: (true, (range, (kind, (title, (x-axis label, y-axis
     label))))) on the frame it is confirmed, the kind numbered as for
     [EChartRender]; (false, _) otherwise. *)
  | EModalChartWizard : imguiE (bool * (PrimString.string * (Z *
                          (PrimString.string *
                           (PrimString.string * PrimString.string)))))
  (* Whether the Print Preview window is open, and opening or closing
     it. *)
  | EPreviewOpen      : imguiE bool
  | EPreviewSetOpen   : bool -> imguiE unit
  (* The Print Preview window over the pages, laid out as for
     [EPdfEmit], on paper of the given width and height in points. *)
  | EPrintPreview     : list (list (Z * Z * PrimString.string)) ->
                        Z -> Z -> imguiE unit
  (* The name of the user running the program, from the environment. *)
  | EUserName         : imguiE PrimString.string
  (* The time now, in seconds since 1970-01-01 UTC. *)
  | ETimeNow          : imguiE Z
  (* The mark of a commented cell, a small triangle in the top-right
     corner of the grid cell drawn last. *)
  | ECommentMark      : imguiE unit
  (* The Comment dialog: the cell's thread as text, above a field for a
     new comment.  (true, text) on the frame Add or Reply is clicked,
     (false, _) otherwise. *)
  | EModalComment     : PrimString.string -> imguiE (bool * PrimString.string)
  (* The grid's header row, begun with the row-number column's empty
     header. *)
  | ETableHeadersBegin : imguiE unit
  (* The header of grid column [col], in the current table column:
     the label and a filter button, marked when the column is
     filtered. *)
  | ETableHeaderFilter : PrimString.string -> int -> bool -> imguiE unit
  (* The column whose filter popup is open or was just asked for:
     (true, column), or (false, _) when none. *)
  | EFilterColumn     : imguiE (bool * int)
  (* The filter popup over the column's distinct texts and the texts
     its filter hides, each text ended by byte 31: (true, hidden) on
     the frame Apply or Clear is clicked, with the texts to hide in the
     same form, (false, _) otherwise. *)
  | EFilterPopup      : PrimString.string -> PrimString.string ->
                        imguiE (bool * PrimString.string)
  (* The fill handle, a small square at the bottom-right corner of the
     grid cell drawn last; pressing it starts a fill drag. *)
  | EFillHandle       : imguiE unit
  (* On the frame a fill drag ends over a grid cell: (true, (column,
     row)) of that cell; (false, _) otherwise. *)
  | EFillDrop         : imguiE (bool * (int * int))
  (* The grid cell right-clicked this frame: (true, (column, row)), or
     (false, _). *)
  | ECellContext      : imguiE (bool * (int * int))
  (* Arm the Format Cells dialog with a format: bold, text colour
     (0xRRGGBB, 0 for the theme's), border, alignment (0 left, 1
     centre, 2 right), number kind (0 general, 1 decimal, 2 currency,
     3 percent, 4 date) and decimal digits. *)
  | EFormatCellsOpen  : bool -> Z -> bool -> Z -> Z -> Z -> imguiE unit
  (* The Format Cells dialog: (true, format) on the frame OK is
     clicked or Enter pressed, the format as [EFormatCellsOpen] takes
     it; (false, _) otherwise. *)
  | EFormatCells      : imguiE (bool * (bool * (Z * (bool * (Z * (Z * Z))))))
  (* A link in the grid cell drawn last: its text underlined, and the
     pointer a hand while Ctrl is held over the cell.  True on the frame
     the cell is Ctrl+clicked. *)
  | ECellLink         : imguiE bool
  (* Hand the URL to the system's opener, when it is an http, https or
     mailto address; true when an opener was started. *)
  | EOpenUrl          : PrimString.string -> imguiE bool
  (* Fill the background of the grid cell being drawn with 0xRRGGBB. *)
  | ECellFill         : Z -> imguiE unit
  (* The Conditional Formatting dialog over the active sheet's rules,
     one description per line, its range field holding the text it was
     opened with: (1, (range, (operator, (value, (text colour, (fill,
     bold)))))) on the frame Add is clicked, the operator numbered >,
     >=, <, <=, =, <>, contains from 0 and a colour left out 0; (2 + k,
     _) on the frame rule k's Delete is clicked; (0, _) otherwise. *)
  | ECondEditor       : PrimString.string ->
                        imguiE (Z * (PrimString.string * (Z *
                          (PrimString.string * (Z * (Z * bool)))))).

(* Smart constructors. *)
Definition glfw_should_close : itree imguiE bool := trigger EShouldClose.
Definition glfw_poll_events : itree imguiE unit := trigger EPollEvents.
Definition imgui_new_frame : itree imguiE unit := trigger ENewFrame.
Definition imgui_render_frame : itree imguiE unit := trigger ERenderFrame.
Definition imgui_full_viewport : itree imguiE unit := trigger EFullViewport.
Definition imgui_begin_window (name : PrimString.string) : itree imguiE unit :=
  trigger (EBeginWindow name).
Definition imgui_end_window : itree imguiE unit := trigger EEndWindow.
Definition imgui_text (s : PrimString.string) : itree imguiE unit :=
  trigger (EText s).
Definition imgui_text_err (s : PrimString.string) : itree imguiE unit :=
  trigger (ETextErr s).
Definition imgui_separator : itree imguiE unit := trigger ESeparator.
Definition imgui_begin_table (id : PrimString.string) (cols : int)
  : itree imguiE bool := trigger (EBeginTable id cols).
Definition imgui_end_table : itree imguiE unit := trigger EEndTable.
Definition imgui_table_setup_freeze (cols rows : int) : itree imguiE unit :=
  trigger (ETableSetupFreeze cols rows).
Definition imgui_table_setup_column (label : PrimString.string) (width : int)
  : itree imguiE unit := trigger (ETableSetupColumn label width).
Definition imgui_table_headers_row : itree imguiE unit :=
  trigger ETableHeadersRow.
Definition imgui_table_next_row : itree imguiE unit :=
  trigger ETableNextRow.
Definition imgui_table_set_column_index (i : int) : itree imguiE unit :=
  trigger (ETableSetCol i).
Definition imgui_clipper_begin (n : int) : itree imguiE unit :=
  trigger (EClipperBegin n).
Definition imgui_clipper_step : itree imguiE bool := trigger EClipperStep.
Definition imgui_clipper_get_start : itree imguiE int := trigger EClipperGetStart.
Definition imgui_clipper_get_end : itree imguiE int := trigger EClipperGetEnd.
Definition imgui_clipper_end : itree imguiE unit := trigger EClipperEnd.
Definition imgui_selectable_cell
    (c r : int) (selected : bool) (is_error : bool)
    (display : PrimString.string)
  : itree imguiE cell_event :=
  trigger (ESelectable c r selected is_error display).
Definition imgui_selectable_cell_fmt
    (c r : int) (selected : bool) (is_error : bool)
    (display : PrimString.string)
    (bold : bool) (color_rgb : Z) (border : bool) (align : Z)
  : itree imguiE cell_event :=
  trigger (ESelectableFmt c r selected is_error display
                          bold color_rgb border align).
Definition imgui_input_text (id : PrimString.string) (cur : PrimString.string)
  : itree imguiE (PrimString.string * bool) :=
  trigger (EInputText id cur).
Definition imgui_begin_menu_bar : itree imguiE bool := trigger EBeginMenuBar.
Definition imgui_end_menu_bar : itree imguiE unit := trigger EEndMenuBar.
Definition imgui_begin_menu (label : PrimString.string) : itree imguiE bool :=
  trigger (EBeginMenu label).
Definition imgui_end_menu : itree imguiE unit := trigger EEndMenu.
Definition imgui_menu_item (label : PrimString.string) (enabled : bool)
  : itree imguiE bool := trigger (EMenuItem label enabled).
Definition imgui_next_window_menu_bar : itree imguiE unit :=
  trigger ENextWindowMenuBar.
Definition imgui_next_window_initial_pos_size
  (x y w h : Z) : itree imguiE unit :=
  trigger (ENextWindowInitialPosSize x y w h).
Definition file_read (path : PrimString.string)
  : itree imguiE (PrimString.string * bool) := trigger (EFileRead path).
Definition file_write (path : PrimString.string) (content : PrimString.string)
  : itree imguiE bool := trigger (EFileWrite path content).
Definition file_save_atomic (path : PrimString.string) (content : PrimString.string)
  : itree imguiE bool := trigger (EFileSaveAtomic path content).
Definition file_lock (path : PrimString.string) : itree imguiE bool :=
  trigger (EFileLock path).
Definition recent_record (path : PrimString.string) : itree imguiE unit :=
  trigger (ERecentRecord path).
Definition recent_list : itree imguiE (list PrimString.string) :=
  trigger ERecentList.
Definition modal_open (id : PrimString.string) : itree imguiE unit :=
  trigger (EModalOpen id).
Definition modal_confirm (id msg : PrimString.string) : itree imguiE Z :=
  trigger (EModalConfirm id msg).
Definition modal_find_replace
  : itree imguiE (bool * (PrimString.string * PrimString.string)) :=
  trigger EModalFindReplace.
Definition modal_confirm3 (id msg b1 b2 b3 : PrimString.string)
  : itree imguiE Z :=
  trigger (EModalConfirm3 id msg b1 b2 b3).
Definition modal_text_prompt (id label : PrimString.string)
  : itree imguiE (bool * PrimString.string) :=
  trigger (EModalTextPrompt id label).
Definition autosave_due : itree imguiE bool := trigger EAutosaveDue.
Definition file_newer (a b : PrimString.string) : itree imguiE bool :=
  trigger (EFileNewer a b).
Definition file_delete (path : PrimString.string) : itree imguiE unit :=
  trigger (EFileDelete path).
Definition set_should_close (v : bool) : itree imguiE unit :=
  trigger (ESetShouldClose v).
Definition clipboard_get : itree imguiE PrimString.string :=
  trigger EClipboardGet.
Definition clipboard_set (s : PrimString.string) : itree imguiE unit :=
  trigger (EClipboardSet s).
Definition ctrl_key_pressed (k : PrimString.string) : itree imguiE bool :=
  trigger (ECtrlKeyPressed k).
Definition ctrl_shift_key_pressed (k : PrimString.string)
  : itree imguiE bool := trigger (ECtrlShiftKeyPressed k).
Definition key_pressed (k : PrimString.string) : itree imguiE bool :=
  trigger (EKeyPressed k).
Definition ctrl_arrow_pressed (k : PrimString.string) : itree imguiE bool :=
  trigger (ECtrlArrowPressed k).
Definition imgui_same_line : itree imguiE unit := trigger ESameLine.
Definition fbar_ref_label (s : PrimString.string) : itree imguiE unit :=
  trigger (EFbarRefLabel s).
Definition imgui_tab_bar_select (id : PrimString.string)
                                (names : list PrimString.string)
                                (current : int)
  : itree imguiE ((int * (bool * int)) * (bool * (int * int))) :=
  trigger (ETabBarSelect id names current).
Definition imgui_chart_render (kind : Z) (values : list Z)
                              (title xlabel ylabel : PrimString.string)
  : itree imguiE unit := trigger (EChartRender kind values title xlabel ylabel).
Definition imgui_pdf_emit (pages : list (list (Z * Z * PrimString.string)))
                          (path : PrimString.string) (pw ph : Z)
  : itree imguiE bool := trigger (EPdfEmit pages path pw ph).
Definition file_unlock (path : PrimString.string) : itree imguiE unit :=
  trigger (EFileUnlock path).
Definition status_lookup (rev : Z)
  : itree imguiE (bool * PrimString.string) := trigger (EStatusLookup rev).
Definition status_store (rev : Z) (text : PrimString.string)
  : itree imguiE unit := trigger (EStatusStore rev text).
Definition want_text_input : itree imguiE bool := trigger EWantTextInput.
Definition pending_open_set (path : PrimString.string) : itree imguiE unit :=
  trigger (EPendingOpenSet path).
Definition pending_open_get : itree imguiE PrimString.string :=
  trigger EPendingOpenGet.
Definition shift_key_pressed (k : PrimString.string) : itree imguiE bool :=
  trigger (EShiftKeyPressed k).
Definition clip_origin_set (t : PrimString.string) (c r : int)
  : itree imguiE unit := trigger (EClipOriginSet t c r).
Definition clip_origin (t : PrimString.string)
  : itree imguiE (bool * (int * int)) := trigger (EClipOrigin t).
Definition pref_get (key : PrimString.string) : itree imguiE Z :=
  trigger (EPrefGet key).
Definition pref_set (key : PrimString.string) (v : Z) : itree imguiE unit :=
  trigger (EPrefSet key v).
Definition modal_open_with (id text : PrimString.string) : itree imguiE unit :=
  trigger (EModalOpenWith id text).
Definition imgui_table_column_resized : itree imguiE (bool * (int * Z)) :=
  trigger ETableColumnResized.
Definition fbar_input (cur suggestions : PrimString.string)
  : itree imguiE (PrimString.string * bool) :=
  trigger (EFbarInput cur suggestions).
Definition fbar_cursor (text : PrimString.string) : itree imguiE int :=
  trigger (EFbarCursor text).
Definition fbar_focus (pos : int) : itree imguiE unit :=
  trigger (EFbarFocus pos).
Definition function_picker (catalogue : PrimString.string)
  : itree imguiE (bool * PrimString.string) :=
  trigger (EFunctionPicker catalogue).
Definition fbar_word : itree imguiE PrimString.string := trigger EFbarWord.
Definition modal_goal_seek
  : itree imguiE (bool * (PrimString.string *
                          (PrimString.string * PrimString.string))) :=
  trigger EModalGoalSeek.
Definition modal_notice (id : PrimString.string) : itree imguiE unit :=
  trigger (EModalNotice id).
Definition hovered_cell : itree imguiE (bool * (int * int)) :=
  trigger EHoveredCell.
Definition imgui_tooltip (text : PrimString.string) : itree imguiE unit :=
  trigger (ETooltip text).
Definition modal_chart_wizard
  : itree imguiE (bool * (PrimString.string * (Z *
                   (PrimString.string *
                    (PrimString.string * PrimString.string))))) :=
  trigger EModalChartWizard.
Definition preview_open : itree imguiE bool := trigger EPreviewOpen.
Definition preview_set_open (b : bool) : itree imguiE unit :=
  trigger (EPreviewSetOpen b).
Definition print_preview (pages : list (list (Z * Z * PrimString.string)))
    (pw ph : Z) : itree imguiE unit :=
  trigger (EPrintPreview pages pw ph).
Definition user_name : itree imguiE PrimString.string := trigger EUserName.
Definition time_now : itree imguiE Z := trigger ETimeNow.
Definition comment_mark : itree imguiE unit := trigger ECommentMark.
Definition modal_comment (thread : PrimString.string)
  : itree imguiE (bool * PrimString.string) := trigger (EModalComment thread).
Definition table_headers_begin : itree imguiE unit := trigger ETableHeadersBegin.
Definition table_header_filter (label : PrimString.string) (col : int)
    (active : bool) : itree imguiE unit :=
  trigger (ETableHeaderFilter label col active).
Definition filter_column : itree imguiE (bool * int) := trigger EFilterColumn.
Definition filter_popup (values hidden : PrimString.string)
  : itree imguiE (bool * PrimString.string) :=
  trigger (EFilterPopup values hidden).
Definition fill_handle : itree imguiE unit := trigger EFillHandle.
Definition fill_drop : itree imguiE (bool * (int * int)) := trigger EFillDrop.
Definition cell_context : itree imguiE (bool * (int * int)) := trigger ECellContext.
Definition format_cells_open (bold : bool) (color : Z) (border : bool)
    (align kind digits : Z) : itree imguiE unit :=
  trigger (EFormatCellsOpen bold color border align kind digits).
Definition format_cells
  : itree imguiE (bool * (bool * (Z * (bool * (Z * (Z * Z)))))) :=
  trigger EFormatCells.
Definition cell_link : itree imguiE bool := trigger ECellLink.
Definition open_url (url : PrimString.string) : itree imguiE bool :=
  trigger (EOpenUrl url).
Definition cell_fill (rgb : Z) : itree imguiE unit := trigger (ECellFill rgb).
Definition cond_editor (rules : PrimString.string)
  : itree imguiE (Z * (PrimString.string * (Z *
                   (PrimString.string * (Z * (Z * bool)))))) :=
  trigger (ECondEditor rules).

(* Erased-itree extraction: each constructor inlines to its C++
   helper at the call site; the inductive itself maps to the empty
   string and disappears. *)
Crane Extract Inductive cell_event =>
  "imgui_helpers::cell_event"
  [ "imgui_helpers::cell_event::None"
    "imgui_helpers::cell_event::Selected"
    "imgui_helpers::cell_event::DoubleClicked"
    "imgui_helpers::cell_event::Extended" ]
  "switch (%scrut) { case imgui_helpers::cell_event::None: { %br0 } break; case imgui_helpers::cell_event::Selected: { %br1 } break; case imgui_helpers::cell_event::DoubleClicked: { %br2 } break; default: { %br3 } break; }"
  From "imgui_helpers.h".

Crane Extract Inductive imguiE => ""
  [ "imgui_helpers::should_close()"
    "imgui_helpers::poll_events()"
    "imgui_helpers::new_frame()"
    "imgui_helpers::render_frame()"
    "imgui_helpers::full_viewport()"
    "imgui_helpers::begin_window(%a0)"
    "imgui_helpers::end_window()"
    "imgui_helpers::text(%a0)"
    "imgui_helpers::text_err(%a0)"
    "imgui_helpers::separator()"
    "imgui_helpers::begin_table(%a0, %a1)"
    "imgui_helpers::end_table()"
    "imgui_helpers::table_setup_freeze(%a0, %a1)"
    "imgui_helpers::table_setup_column(%a0, %a1)"
    "imgui_helpers::table_headers_row()"
    "imgui_helpers::table_next_row()"
    "imgui_helpers::table_set_column_index(%a0)"
    "imgui_helpers::clipper_begin(%a0)"
    "imgui_helpers::clipper_step()"
    "imgui_helpers::clipper_get_start()"
    "imgui_helpers::clipper_get_end()"
    "imgui_helpers::clipper_end()"
    "imgui_helpers::selectable_cell(%a0, %a1, %a2, %a3, %a4)"
    "imgui_helpers::selectable_cell_formatted(%a0, %a1, %a2, %a3, %a4, %a5, %a6, %a7, %a8)"
    "imgui_helpers::input_text(%a0, %a1)"
    "imgui_helpers::begin_menu_bar()"
    "imgui_helpers::end_menu_bar()"
    "imgui_helpers::begin_menu(%a0)"
    "imgui_helpers::end_menu()"
    "imgui_helpers::menu_item(%a0, %a1)"
    "imgui_helpers::next_window_menu_bar()"
    "imgui_helpers::next_window_initial_pos_size(%a0, %a1, %a2, %a3)"
    "imgui_helpers::file_read(%a0)"
    "imgui_helpers::file_write(%a0, %a1)"
    "imgui_helpers::file_save_atomic(%a0, %a1)"
    "imgui_helpers::file_lock(%a0)"
    "recent_helpers::record(%a0)"
    "recent_helpers::list()"
    "modal_helpers::open(%a0)"
    "modal_helpers::confirm(%a0, %a1)"
    "modal_helpers::find_replace()"
    "modal_helpers::confirm3(%a0, %a1, %a2, %a3, %a4)"
    "modal_helpers::text_prompt(%a0, %a1)"
    "autosave_helpers::due()"
    "autosave_helpers::newer(%a0, %a1)"
    "autosave_helpers::remove_file(%a0)"
    "imgui_helpers::set_should_close(%a0)"
    "imgui_helpers::clipboard_get()"
    "imgui_helpers::clipboard_set(%a0)"
    "imgui_helpers::ctrl_key_pressed(%a0)"
    "imgui_helpers::ctrl_shift_key_pressed(%a0)"
    "imgui_helpers::key_pressed(%a0)"
    "imgui_helpers::ctrl_arrow_pressed(%a0)"
    "imgui_helpers::same_line()"
    "imgui_helpers::fbar_ref_label(%a0)"
    "imgui_helpers::tab_bar_select(%a0, %a1, %a2)"
    "chart_helpers::chart_render(%a0, %a1, %a2, %a3, %a4)"
    "pdf_helpers::emit_pdf(%a0, %a1, %a2, %a3)"
    "imgui_helpers::file_unlock(%a0)"
    "imgui_helpers::status_lookup(%a0)"
    "imgui_helpers::status_store(%a0, %a1)"
    "imgui_helpers::want_text_input()"
    "modal_helpers::pending_open_set(%a0)"
    "modal_helpers::pending_open_get()"
    "imgui_helpers::shift_key_pressed(%a0)"
    "imgui_helpers::clip_origin_set(%a0, %a1, %a2)"
    "imgui_helpers::clip_origin(%a0)"
    "prefs_helpers::pref(%a0)"
    "prefs_helpers::set_pref(%a0, %a1)"
    "modal_helpers::open_with(%a0, %a1)"
    "imgui_helpers::table_column_resized()"
    "imgui_helpers::fbar_input(%a0, %a1)"
    "imgui_helpers::fbar_cursor(%a0)"
    "imgui_helpers::fbar_focus(%a0)"
    "modal_helpers::function_picker(%a0)"
    "imgui_helpers::fbar_word()"
    "modal_helpers::goal_seek()"
    "modal_helpers::notice(%a0)"
    "imgui_helpers::hovered_cell()"
    "imgui_helpers::tooltip(%a0)"
    "modal_helpers::chart_wizard()"
    "pdf_helpers::preview_open()"
    "pdf_helpers::set_preview_open(%a0)"
    "pdf_helpers::print_preview(%a0, %a1, %a2)"
    "imgui_helpers::user_name()"
    "imgui_helpers::time_now()"
    "imgui_helpers::comment_mark()"
    "modal_helpers::comment(%a0)"
    "imgui_helpers::table_headers_begin()"
    "imgui_helpers::table_header_filter(%a0, %a1, %a2)"
    "imgui_helpers::filter_column()"
    "imgui_helpers::filter_popup(%a0, %a1)"
    "imgui_helpers::fill_handle()"
    "imgui_helpers::fill_drop()"
    "imgui_helpers::cell_context()"
    "modal_helpers::format_cells_open(%a0, %a1, %a2, %a3, %a4, %a5)"
    "modal_helpers::format_cells()"
    "imgui_helpers::cell_link()"
    "imgui_helpers::open_url(%a0)"
    "imgui_helpers::cell_fill(%a0)"
    "modal_helpers::cond_editor(%a0)" ]
  From "imgui_helpers.h" "recent_helpers.h" "modal_helpers.h"
       "autosave_helpers.h" "prefs_helpers.h".

Crane Extract Inlined Constant glfw_should_close =>
  "imgui_helpers::should_close()" From "imgui_helpers.h".
Crane Extract Inlined Constant glfw_poll_events =>
  "imgui_helpers::poll_events()" From "imgui_helpers.h".
Crane Extract Inlined Constant imgui_new_frame =>
  "imgui_helpers::new_frame()" From "imgui_helpers.h".
Crane Extract Inlined Constant imgui_render_frame =>
  "imgui_helpers::render_frame()" From "imgui_helpers.h".
Crane Extract Inlined Constant imgui_full_viewport =>
  "imgui_helpers::full_viewport()" From "imgui_helpers.h".
Crane Extract Inlined Constant imgui_begin_window =>
  "imgui_helpers::begin_window(%a0)" From "imgui_helpers.h".
Crane Extract Inlined Constant imgui_end_window =>
  "imgui_helpers::end_window()" From "imgui_helpers.h".
Crane Extract Inlined Constant imgui_text =>
  "imgui_helpers::text(%a0)" From "imgui_helpers.h".
Crane Extract Inlined Constant imgui_text_err =>
  "imgui_helpers::text_err(%a0)" From "imgui_helpers.h".
Crane Extract Inlined Constant imgui_separator =>
  "imgui_helpers::separator()" From "imgui_helpers.h".
Crane Extract Inlined Constant imgui_begin_table =>
  "imgui_helpers::begin_table(%a0, %a1)" From "imgui_helpers.h".
Crane Extract Inlined Constant imgui_end_table =>
  "imgui_helpers::end_table()" From "imgui_helpers.h".
Crane Extract Inlined Constant imgui_table_setup_freeze =>
  "imgui_helpers::table_setup_freeze(%a0, %a1)" From "imgui_helpers.h".
Crane Extract Inlined Constant imgui_table_setup_column =>
  "imgui_helpers::table_setup_column(%a0, %a1)" From "imgui_helpers.h".
Crane Extract Inlined Constant imgui_table_headers_row =>
  "imgui_helpers::table_headers_row()" From "imgui_helpers.h".
Crane Extract Inlined Constant imgui_table_next_row =>
  "imgui_helpers::table_next_row()" From "imgui_helpers.h".
Crane Extract Inlined Constant imgui_table_set_column_index =>
  "imgui_helpers::table_set_column_index(%a0)" From "imgui_helpers.h".
Crane Extract Inlined Constant imgui_clipper_begin =>
  "imgui_helpers::clipper_begin(%a0)" From "imgui_helpers.h".
Crane Extract Inlined Constant imgui_clipper_step =>
  "imgui_helpers::clipper_step()" From "imgui_helpers.h".
Crane Extract Inlined Constant imgui_clipper_get_start =>
  "imgui_helpers::clipper_get_start()" From "imgui_helpers.h".
Crane Extract Inlined Constant imgui_clipper_get_end =>
  "imgui_helpers::clipper_get_end()" From "imgui_helpers.h".
Crane Extract Inlined Constant imgui_clipper_end =>
  "imgui_helpers::clipper_end()" From "imgui_helpers.h".
Crane Extract Inlined Constant imgui_selectable_cell =>
  "imgui_helpers::selectable_cell(%a0, %a1, %a2, %a3, %a4)" From "imgui_helpers.h".
Crane Extract Inlined Constant imgui_selectable_cell_fmt =>
  "imgui_helpers::selectable_cell_formatted(%a0, %a1, %a2, %a3, %a4, %a5, %a6, %a7, %a8)"
  From "imgui_helpers.h".
Crane Extract Inlined Constant imgui_input_text =>
  "imgui_helpers::input_text(%a0, %a1)" From "imgui_helpers.h".
Crane Extract Inlined Constant imgui_begin_menu_bar =>
  "imgui_helpers::begin_menu_bar()" From "imgui_helpers.h".
Crane Extract Inlined Constant imgui_end_menu_bar =>
  "imgui_helpers::end_menu_bar()" From "imgui_helpers.h".
Crane Extract Inlined Constant imgui_begin_menu =>
  "imgui_helpers::begin_menu(%a0)" From "imgui_helpers.h".
Crane Extract Inlined Constant imgui_end_menu =>
  "imgui_helpers::end_menu()" From "imgui_helpers.h".
Crane Extract Inlined Constant imgui_menu_item =>
  "imgui_helpers::menu_item(%a0, %a1)" From "imgui_helpers.h".
Crane Extract Inlined Constant imgui_next_window_menu_bar =>
  "imgui_helpers::next_window_menu_bar()" From "imgui_helpers.h".
Crane Extract Inlined Constant imgui_next_window_initial_pos_size =>
  "imgui_helpers::next_window_initial_pos_size(%a0, %a1, %a2, %a3)"
  From "imgui_helpers.h".
Crane Extract Inlined Constant file_read =>
  "imgui_helpers::file_read(%a0)" From "imgui_helpers.h".
Crane Extract Inlined Constant file_write =>
  "imgui_helpers::file_write(%a0, %a1)" From "imgui_helpers.h".
Crane Extract Inlined Constant file_save_atomic =>
  "imgui_helpers::file_save_atomic(%a0, %a1)" From "imgui_helpers.h".
Crane Extract Inlined Constant file_lock =>
  "imgui_helpers::file_lock(%a0)" From "imgui_helpers.h".
Crane Extract Inlined Constant recent_record =>
  "recent_helpers::record(%a0)" From "recent_helpers.h".
Crane Extract Inlined Constant recent_list =>
  "recent_helpers::list()" From "recent_helpers.h".
Crane Extract Inlined Constant modal_open =>
  "modal_helpers::open(%a0)" From "modal_helpers.h".
Crane Extract Inlined Constant modal_confirm =>
  "modal_helpers::confirm(%a0, %a1)" From "modal_helpers.h".
Crane Extract Inlined Constant modal_find_replace =>
  "modal_helpers::find_replace()" From "modal_helpers.h".
Crane Extract Inlined Constant modal_confirm3 =>
  "modal_helpers::confirm3(%a0, %a1, %a2, %a3, %a4)"
  From "modal_helpers.h".
Crane Extract Inlined Constant modal_text_prompt =>
  "modal_helpers::text_prompt(%a0, %a1)" From "modal_helpers.h".
Crane Extract Inlined Constant autosave_due =>
  "autosave_helpers::due()" From "autosave_helpers.h".
Crane Extract Inlined Constant file_newer =>
  "autosave_helpers::newer(%a0, %a1)" From "autosave_helpers.h".
Crane Extract Inlined Constant file_delete =>
  "autosave_helpers::remove_file(%a0)" From "autosave_helpers.h".
Crane Extract Inlined Constant set_should_close =>
  "imgui_helpers::set_should_close(%a0)" From "imgui_helpers.h".
Crane Extract Inlined Constant clipboard_get =>
  "imgui_helpers::clipboard_get()" From "imgui_helpers.h".
Crane Extract Inlined Constant clipboard_set =>
  "imgui_helpers::clipboard_set(%a0)" From "imgui_helpers.h".
Crane Extract Inlined Constant ctrl_key_pressed =>
  "imgui_helpers::ctrl_key_pressed(%a0)" From "imgui_helpers.h".
Crane Extract Inlined Constant ctrl_shift_key_pressed =>
  "imgui_helpers::ctrl_shift_key_pressed(%a0)" From "imgui_helpers.h".
Crane Extract Inlined Constant key_pressed =>
  "imgui_helpers::key_pressed(%a0)" From "imgui_helpers.h".
Crane Extract Inlined Constant ctrl_arrow_pressed =>
  "imgui_helpers::ctrl_arrow_pressed(%a0)" From "imgui_helpers.h".
Crane Extract Inlined Constant imgui_same_line =>
  "imgui_helpers::same_line()" From "imgui_helpers.h".
Crane Extract Inlined Constant fbar_ref_label =>
  "imgui_helpers::fbar_ref_label(%a0)" From "imgui_helpers.h".
Crane Extract Inlined Constant imgui_tab_bar_select =>
  "imgui_helpers::tab_bar_select(%a0, %a1, %a2)" From "imgui_helpers.h".
Crane Extract Inlined Constant imgui_chart_render =>
  "chart_helpers::chart_render(%a0, %a1, %a2, %a3, %a4)" From "imgui_helpers.h".
Crane Extract Inlined Constant imgui_pdf_emit =>
  "pdf_helpers::emit_pdf(%a0, %a1, %a2, %a3)" From "imgui_helpers.h".
Crane Extract Inlined Constant file_unlock =>
  "imgui_helpers::file_unlock(%a0)" From "imgui_helpers.h".
Crane Extract Inlined Constant status_lookup =>
  "imgui_helpers::status_lookup(%a0)" From "imgui_helpers.h".
Crane Extract Inlined Constant status_store =>
  "imgui_helpers::status_store(%a0, %a1)" From "imgui_helpers.h".
Crane Extract Inlined Constant want_text_input =>
  "imgui_helpers::want_text_input()" From "imgui_helpers.h".
Crane Extract Inlined Constant pending_open_set =>
  "modal_helpers::pending_open_set(%a0)" From "modal_helpers.h".
Crane Extract Inlined Constant pending_open_get =>
  "modal_helpers::pending_open_get()" From "modal_helpers.h".
Crane Extract Inlined Constant shift_key_pressed =>
  "imgui_helpers::shift_key_pressed(%a0)" From "imgui_helpers.h".
Crane Extract Inlined Constant clip_origin_set =>
  "imgui_helpers::clip_origin_set(%a0, %a1, %a2)" From "imgui_helpers.h".
Crane Extract Inlined Constant clip_origin =>
  "imgui_helpers::clip_origin(%a0)" From "imgui_helpers.h".
Crane Extract Inlined Constant pref_get =>
  "prefs_helpers::pref(%a0)" From "prefs_helpers.h".
Crane Extract Inlined Constant pref_set =>
  "prefs_helpers::set_pref(%a0, %a1)" From "prefs_helpers.h".
Crane Extract Inlined Constant modal_open_with =>
  "modal_helpers::open_with(%a0, %a1)" From "modal_helpers.h".
Crane Extract Inlined Constant imgui_table_column_resized =>
  "imgui_helpers::table_column_resized()" From "imgui_helpers.h".
Crane Extract Inlined Constant fbar_input =>
  "imgui_helpers::fbar_input(%a0, %a1)" From "imgui_helpers.h".
Crane Extract Inlined Constant fbar_cursor =>
  "imgui_helpers::fbar_cursor(%a0)" From "imgui_helpers.h".
Crane Extract Inlined Constant fbar_focus =>
  "imgui_helpers::fbar_focus(%a0)" From "imgui_helpers.h".
Crane Extract Inlined Constant function_picker =>
  "modal_helpers::function_picker(%a0)" From "modal_helpers.h".
Crane Extract Inlined Constant fbar_word =>
  "imgui_helpers::fbar_word()" From "imgui_helpers.h".
Crane Extract Inlined Constant modal_goal_seek =>
  "modal_helpers::goal_seek()" From "modal_helpers.h".
Crane Extract Inlined Constant modal_notice =>
  "modal_helpers::notice(%a0)" From "modal_helpers.h".
Crane Extract Inlined Constant hovered_cell =>
  "imgui_helpers::hovered_cell()" From "imgui_helpers.h".
Crane Extract Inlined Constant imgui_tooltip =>
  "imgui_helpers::tooltip(%a0)" From "imgui_helpers.h".
Crane Extract Inlined Constant modal_chart_wizard =>
  "modal_helpers::chart_wizard()" From "modal_helpers.h".
Crane Extract Inlined Constant preview_open =>
  "pdf_helpers::preview_open()" From "imgui_helpers.h".
Crane Extract Inlined Constant preview_set_open =>
  "pdf_helpers::set_preview_open(%a0)" From "imgui_helpers.h".
Crane Extract Inlined Constant print_preview =>
  "pdf_helpers::print_preview(%a0, %a1, %a2)" From "imgui_helpers.h".
Crane Extract Inlined Constant user_name =>
  "imgui_helpers::user_name()" From "imgui_helpers.h".
Crane Extract Inlined Constant time_now =>
  "imgui_helpers::time_now()" From "imgui_helpers.h".
Crane Extract Inlined Constant comment_mark =>
  "imgui_helpers::comment_mark()" From "imgui_helpers.h".
Crane Extract Inlined Constant modal_comment =>
  "modal_helpers::comment(%a0)" From "modal_helpers.h".
Crane Extract Inlined Constant table_headers_begin =>
  "imgui_helpers::table_headers_begin()" From "imgui_helpers.h".
Crane Extract Inlined Constant table_header_filter =>
  "imgui_helpers::table_header_filter(%a0, %a1, %a2)" From "imgui_helpers.h".
Crane Extract Inlined Constant filter_column =>
  "imgui_helpers::filter_column()" From "imgui_helpers.h".
Crane Extract Inlined Constant filter_popup =>
  "imgui_helpers::filter_popup(%a0, %a1)" From "imgui_helpers.h".
Crane Extract Inlined Constant fill_handle =>
  "imgui_helpers::fill_handle()" From "imgui_helpers.h".
Crane Extract Inlined Constant fill_drop =>
  "imgui_helpers::fill_drop()" From "imgui_helpers.h".
Crane Extract Inlined Constant cell_context =>
  "imgui_helpers::cell_context()" From "imgui_helpers.h".
Crane Extract Inlined Constant format_cells_open =>
  "modal_helpers::format_cells_open(%a0, %a1, %a2, %a3, %a4, %a5)"
  From "modal_helpers.h".
Crane Extract Inlined Constant format_cells =>
  "modal_helpers::format_cells()" From "modal_helpers.h".
Crane Extract Inlined Constant cell_link =>
  "imgui_helpers::cell_link()" From "imgui_helpers.h".
Crane Extract Inlined Constant open_url =>
  "imgui_helpers::open_url(%a0)" From "imgui_helpers.h".
Crane Extract Inlined Constant cell_fill =>
  "imgui_helpers::cell_fill(%a0)" From "imgui_helpers.h".
Crane Extract Inlined Constant cond_editor =>
  "modal_helpers::cond_editor(%a0)" From "modal_helpers.h".
