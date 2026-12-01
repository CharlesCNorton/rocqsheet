# Rocqsheet

![Rocqsheet screenshot](assets/screenshot.png)

A small spreadsheet written in [Rocq](https://rocq-prover.org/) and
extracted to C++ with [Crane](https://github.com/bloomberg/crane).
The evaluation kernel, the formula parser, the editing operations,
the save format and the per-frame UI logic are Rocq definitions; a
Dear ImGui front-end draws the window, and small C++ helpers perform
the ImGui calls, file access and the loops that replace deep
recursions over the grid.

## Verified properties

`theories/Rocqsheet.v` proves, among others:

* `get_set_eq`, `get_set_neq` — writing a cell and reading it back
  returns the written value; writing one cell leaves the others alone.
* `eval_self_cycle_diverges`, `eval_divzero` — self-cycles and
  division by zero evaluate to an error.
* `eval_add_promotes_float`, `eval_div_mixed_is_float` — an integer
  and a float combine as floats.

`theories/FuelMonotone.v` proves `fuel_monotone_all`: once evaluation
produces a result with some fuel, more fuel produces the same result.
Other theory files cover the printer and parser (`State.v`,
`Parser.v`), row and column edits and the references they move
(`Shift.v`, `InsertWithShift.v`), undo (`Edit.v`), the save format's
escaping (`SaveLoad.v`), CSV and HTML export (`Csv.v`, `Html.v`), and
a small-step machine for the integer fragment (`RocqsheetCofix.v`).

## Build

```bash
git clone --recurse-submodules https://github.com/CharlesCNorton/rocqsheet.git
cd rocqsheet
make           # extract + configure + build
make run       # launch the GUI
make test      # theories, runtime tests, headless smoke test
```

Requirements:

* Rocq 9.0 or newer with `dune`
* Crane installed via opam (`opam pin add rocq-crane ./crane`)
* a C++23 compiler (clang 18 or newer, or recent gcc)
* GLFW 3 + OpenGL + `cmake` + `pkg-config`

CMake's `FetchContent` pulls Dear ImGui (v1.91.5) at configure time.

### Linux (Debian/Ubuntu)

```bash
sudo apt-get install -y clang pkg-config cmake \
    libglfw3-dev libgl-dev
```

### macOS

```bash
brew install glfw cmake pkg-config
```

OpenGL ships with the OS as a framework; nothing extra to install.

## Usage

* `rocqsheet [--load FILE]` opens `FILE`, or `rocqsheet.txt` in the
  working directory; a file that does not exist yet is created by the
  first save.  A second window on the same file is refused.
* Click a cell to select it, type into the formula bar, and press
  Enter to commit and move down.  Arrows, Home / End, PageUp /
  PageDown and Tab move the selection while no text field has the
  keyboard; Ctrl+arrow jumps to the next filled cell.
* Right-clicking a cell, Ctrl+1 or the Edit menu's Format Cells opens
  the format of the active cell: bold, a border, a text colour, the
  alignment and a number format (general, decimal with its digits,
  currency, percent or date).  OK gives that format to every selected
  cell, as one undo step.
* The Edit menu's Conditional Formatting lists the active sheet's
  rules and adds one: a range, starting as the selection, a comparison
  (`>`, `>=`, `<`, `<=`, `=`, `<>` or contains) with a value, and a
  text colour, a fill or bold for the cells that meet it.  Against a
  numeric value a number compares as a number; otherwise the cell's
  shown text compares, letters in either case.  The first rule a cell
  meets styles it, in the grid and in HTML export.  Rules belong to
  their sheet, move with inserted and deleted rows and columns, and
  are saved with the workbook; adding or deleting one is an undo step.
* The Data menu's Protect Sheet protects the active sheet.  Its locked
  cells, which are all cells but those the Data menu's Unlock Cells
  has unlocked, refuse new contents, and its formats, merges, rows,
  columns, sorting, charts, comments, validation rules and column
  widths stay as they are; a refused edit says why in a notice, and
  the status bar marks the sheet.  Unprotect Sheet lifts it.  Changing
  a sheet's protection clears its undo history, and protection and
  unlocked cells are saved with the workbook.
* Shift+click, a drag, or Shift with an arrow, PageUp / PageDown, Home
  or End selects a range from the active cell; Ctrl+Space,
  Shift+Space and Ctrl+Shift+Space select the column, the row and the
  whole grid.  Delete clears the selection, the Edit menu fills it
  down or right and paints the active cell's format across it, Ctrl+B
  turns bold on or off across it, and the Data menu sorts its rows by
  the active cell's column.
* Dragging the small square at the bottom-right of the selection to a
  cell below, above, right or left of it fills out to that cell: a
  series of integers with a constant step continues, and other cells
  repeat, formulas with their references moved as a copy moves them.
* Plain input is classified: `42` is an integer, `2.5` and `1e3`
  floats, `2026-06-04` a date, `TRUE` / `FALSE` booleans, an `http://`,
  `https://` or `mailto:` address a link, and anything else text.
  Input starting with `=` is a formula.
* A link typed as `Label <https://example.com>` shows its label, and
  one typed as the bare address shows the address.  Links are drawn
  underlined in blue unless their format gives a colour, read as their
  label in formulas and CSV export, and become anchors in HTML export.
  Hovering a link shows its address; Ctrl+click hands it to
  `xdg-open` (`open` on macOS) as a single argument, with no shell.
* Formula operators: `+ - * / % ^`, parentheses, unary minus, and the
  comparisons `= < > <>`, which give `1` or `0`.  Integer division
  floors; an integer and a float combine as floats.  Strings are
  written `"..."` with `""` for a quote inside.
* Functions include `IF`, `IFERROR`, `NOT`, `AND`, `OR`, `SUM`, `AVG`,
  `MIN`, `MAX`, `COUNT`, `COUNTA`, `RANGE_SIZE`, `SUMIF`, `COUNTIF`,
  `AVERAGEIF`, `VAR`, `VARP`, `STDEV`, `STDEVP`, `MEDIAN`, `MODE`,
  `RANK`, `PERCENTILE`, `NPV`, `PV`, `FV`, `PMT`, `IRR`, `VLOOKUP`,
  `HLOOKUP`, `MATCH`, `INDEX`,
  `CONCAT`, `LEN`, `SUBSTR`, `UPPER`, `LOWER`, `TRIM`, `FIND`,
  `REPLACE`, `DATE`, `WEEKDAY`, `EDATE`, `EOMONTH`, `DATEDIF`, `TODAY`,
  `NOW`, `RAND`, `RANDBETWEEN` and the `TO_INT` / `TO_FLOAT` /
  `TO_STR` / `TO_BOOL` / `TO_DATE` conversions.  `LEN`, `SUBSTR`,
  `FIND` and `REPLACE` count characters, the Unicode code points of
  the UTF-8 text, so `LEN("é")` is 1.  Cell refs are
  `<column><1-based row>` with columns `A..IZ` over rows `1..200`.
* Shift+F3, or the Edit menu's Insert Function, lists every function
  with its arguments, a description and an example, narrowed by a
  search field; choosing one opens a call of it at the formula bar's
  cursor.  While a formula is typed, the functions whose names begin
  with the name before the cursor show below the formula bar with
  their arguments; Up and Down choose one and Tab inserts it.
* `#PARSE` marks input that did not commit (a malformed formula, or
  text the cell's validation rule refuses); the cell keeps its
  previous value and the formula bar shows the input.  `#ERR` marks a
  cycle, a division by zero, a type mismatch or a `#REF!` reference;
  `#FUEL` marks evaluation that ran out of fuel.  Hovering a cell that
  shows one of these markers explains it; for `#ERR` the tooltip
  follows the failure through the cells and ranges the formula reads to
  the part that fails, such as `#ERR: via A1, division by zero in 1/0`.
* The triangle at the right of a column header opens the column's
  filter: a list of the texts the column shows, each ticked to show
  the rows holding it.  Apply hides the rows of the unticked texts and
  marks the triangle; Clear removes the filter.  Filters belong to the
  view and end when another sheet is chosen or a file is opened.
* Shift+F2, or the Edit menu's Comment, shows the active cell's
  comments and adds one, signed with the user's name and the time; a
  red corner marks a commented cell, hovering it shows the thread, and
  Delete Comments removes it.  Comments are saved with the workbook and
  move with their cells.
* Inserting or deleting a row or column moves formula references,
  formats, validation rules, merges and charts with the cells; a
  reference to a deleted cell becomes `#REF!`.
* The Data menu's Goal Seek asks for a cell holding a formula, a value
  and a cell holding a value, and sets the second cell to the value
  that brings the formula to the goal: an integer when one reaches it
  exactly, else a float within a billionth of it.  A notice reports
  the outcome, and undo restores the cell.
* The Data menu's New Chart asks for a range, starting as the
  selection, a kind (line, bar, pie, scatter, area, or a histogram of
  how often values occur), a title and axis labels, and adds the chart
  to the Charts window; the chart is saved with the workbook and undo
  removes it.
* Dragging the border at the right of a column header sets the
  column's width, as the View menu's Set Column Width does; widths are
  kept at 100% zoom and saved with the workbook.
* Ctrl+Z / Ctrl+Y undo and redo (100 levels), including row and
  column edits, merges, validation rules and column widths.
* Ctrl+C copies the selection as tab-separated cell sources, and
  Ctrl+X copies it and clears it.  Ctrl+V pastes a block of cells from
  the active cell on, moving the references of formulas copied in this
  window as a copy does, and puts a single value in the formula bar.
* A workbook holds sixteen sheets, one tab each.  Dragging a tab moves
  its sheet, cells and name, to where the tab is dropped.
  Right-clicking a tab, or the Edit menu's Rename Active Sheet, opens a
  prompt holding the sheet's name; Enter or OK renames the sheet.
* The File menu's Export to PDF writes `rocqsheet.pdf`, and its Print
  Preview shows the same pages one at a time.  The preview's paper
  choice, US Letter, A4 or US Legal, sets how many rows and columns go
  on a page for both, and is kept per user.
* The View menu's Theme submenu switches between light, dark and two
  high-contrast themes.  Its Text Size submenu steps the text size,
  sets the UI scale, which enlarges the text with every padding and
  spacing, and turns on an accessibility mode that holds the text at
  18 px or more and the scale at 125% or more.  These choices are kept
  per user in `~/.config/rocqsheet/config`.
* Ctrl+S saves the document; Ctrl+O reopens it from disk, asking
  first when there are unsaved changes.  A dirty workbook is written
  to `<file>.autosave` every 30 seconds and offered for recovery on
  the next launch.
* The save file is text: `V=4`, workbook settings and metadata as
  directive lines, then one block of `col,row,source` lines per sheet.

## License

MIT.  See [LICENSE](LICENSE).
