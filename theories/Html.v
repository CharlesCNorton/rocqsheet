(* Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License. *)
(* HTML export: the active sheet's used rectangle as a [<table>]-based
   document.  Each cell shows the text the grid shows, with number
   formats applied and merged cells read through their top-left cell,
   and carries its bold, colour, border and alignment as inline CSS.
   The write to disk goes through [file_save_atomic]. *)

From Corelib Require Import PrimString PrimInt63.
From Stdlib Require Import List BinInt.
From Stdlib.Numbers.Cyclic.Int63 Require Import Uint63.
From Crane Require Extraction.
From Crane Require Import Mapping.NatIntStd Mapping.ZInt.
From Rocqsheet Require Import Rocqsheet.
From Rocqsheet Require Import Formatting.
From Rocqsheet Require Import NumberFormat.
From Rocqsheet Require Import State.
From Rocqsheet Require Import Csv.
Import ListNotations.
Import Rocqsheet.

Open Scope int63_scope.
Local Open Scope pstring_scope.

(* HTML-entity escaping for text placed in a [<td>]: the less-than,
   greater-than, ampersand and double-quote characters become
   entities. *)
Axiom html_escape : PrimString.string -> PrimString.string.
Crane Extract Inlined Constant html_escape =>
  "::html_helpers::escape(%a0)"
  From "html_helpers.h".

Definition hex_digit (n : Z) : PrimString.string :=
  PrimString.make 1
    (Uint63.of_Z (if Z.ltb n 10%Z then Z.add 48%Z n else Z.add 87%Z n)).

Definition hex2 (n : Z) : PrimString.string :=
  PrimString.cat (hex_digit (Z.div n 16%Z)) (hex_digit (Z.modulo n 16%Z)).

(* "#rrggbb" for a packed 0xRRGGBB colour. *)
Definition css_color (rgb : Z) : PrimString.string :=
  PrimString.cat "#"
    (PrimString.cat (hex2 (Z.modulo (Z.div rgb 65536%Z) 256%Z))
      (PrimString.cat (hex2 (Z.modulo (Z.div rgb 256%Z) 256%Z))
                      (hex2 (Z.modulo rgb 256%Z)))).

Theorem css_color_red : css_color 16711680%Z = "#ff0000".
Proof. vm_compute. reflexivity. Qed.

Theorem css_color_mixed : css_color 1194684%Z = "#123abc".
Proof. vm_compute. reflexivity. Qed.

(* The inline CSS of a format; empty for the default format.  Colour 0
   is the default text colour, as in the grid. *)
Definition cell_style (f : CellFormat) : PrimString.string :=
  let bold := if fmt_bold f then "font-weight:bold;" else "" in
  let color :=
    if Z.eqb (fmt_color_rgb f) 0%Z then ""
    else PrimString.cat "color:"
           (PrimString.cat (css_color (fmt_color_rgb f)) ";") in
  let border := if fmt_border f then "border:2px solid #000;" else "" in
  let align :=
    match fmt_align f with
    | AlignLeft => ""
    | AlignCenter => "text-align:center;"
    | AlignRight => "text-align:right;"
    end in
  PrimString.cat bold (PrimString.cat color (PrimString.cat border align)).

Theorem cell_style_default : cell_style default_format = "".
Proof. vm_compute. reflexivity. Qed.

Theorem cell_style_smoke :
  cell_style (mkFormat true 16711680%Z false AlignRight NFInteger true)
  = "font-weight:bold;color:#ff0000;text-align:right;".
Proof. vm_compute. reflexivity. Qed.

(* A cell's text in a [<td>]: escaped, and for a cell that links to
   [url], an anchor to it. *)
Definition html_text (url txt : PrimString.string) : PrimString.string :=
  if PrimInt63.eqb (PrimString.length url) 0 then html_escape txt
  else
    PrimString.cat "<a href="
      (PrimString.cat dquote_str
        (PrimString.cat (html_escape url)
          (PrimString.cat dquote_str
            (PrimString.cat ">" (PrimString.cat (html_escape txt) "</a>"))))).

(* One [<td>]: the cell's display text, with errors in red and links as
   anchors. *)
Definition html_cell (ls : loop_state) (r : CellRef) : PrimString.string :=
  let '(txt, is_err) :=
    cell_display (ls_sheet ls) (ls_merges ls) (ls_parse_errs ls)
                 (ls_formats ls) r in
  let style :=
    PrimString.cat (cell_style (lookup_format (ls_formats ls) r))
                   (if is_err then "color:#dc5050;" else "") in
  let open_tag :=
    if PrimInt63.eqb (PrimString.length style) 0 then "<td>"
    else PrimString.cat "<td style='" (PrimString.cat style "'>") in
  let url := cell_url (ls_sheet ls) (ls_merges ls) (ls_parse_errs ls) r in
  PrimString.cat open_tag (PrimString.cat (html_text url txt) "</td>").

(* Columns [c] to [cols - 1] of row [r]. *)
Fixpoint html_row (ls : loop_state) (r c cols : int) (fuel : nat)
    (acc : PrimString.string) : PrimString.string :=
  match fuel with
  | O => acc
  | S fuel' =>
    if PrimInt63.leb cols c then acc
    else
      html_row ls r (PrimInt63.add c 1) cols fuel'
        (PrimString.cat acc (html_cell ls (mkRef c r)))
  end.

(* Rows [r] to [rows - 1], one [<tr>] each. *)
Fixpoint html_rows (ls : loop_state) (r rows cols : int) (fuel : nat)
    (acc : PrimString.string) : PrimString.string :=
  match fuel with
  | O => acc
  | S fuel' =>
    if PrimInt63.leb rows r then acc
    else
      html_rows ls (PrimInt63.add r 1) rows cols fuel'
        (PrimString.cat acc
          (PrimString.cat "<tr>"
            (PrimString.cat (html_row ls r 0 cols 300 "")
              (PrimString.cat "</tr>" newline_str))))
  end.

Definition html_preamble : PrimString.string :=
  PrimString.cat
    "<!doctype html><html><head><meta charset='utf-8'><style>"
    (PrimString.cat
      "table{border-collapse:collapse}"
      (PrimString.cat
        "td{border:1px solid #888;padding:2px 6px;font-family:monospace}"
        "</style></head><body><table>")).

Definition html_epilogue : PrimString.string :=
  "</table></body></html>".

(* The used rectangle of the active sheet as an HTML document. *)
Definition to_html (ls : loop_state) : PrimString.string :=
  let '(rows, cols) := used_extent (ls_sheet ls) in
  PrimString.cat html_preamble
    (PrimString.cat (html_rows ls 0 rows cols 300 "") html_epilogue).
