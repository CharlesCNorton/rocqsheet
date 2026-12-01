// Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License.
//
// Forward-declared PDF emitter.  The body in pdf_helpers.cpp pulls
// in the generated rocqsheet.h for the full [List<...>] body; this
// header keeps a forward declaration so the Crane-extracted code
// can resolve the symbol via the same include it already pulls in
// for [imgui_helpers].
//
// The Coq side flattens each page into a list of (x, y, text)
// tuples — that way this header never has to mention [Cell] /
// [CellRef] / [persistent_array], side-stepping the nested-type
// forward-declaration problem with Crane's [struct Rocqsheet].

#ifndef INCLUDED_PDF_HELPERS
#define INCLUDED_PDF_HELPERS

#include <cstdint>
#include <string>
#include <utility>

template <typename T> struct List;

namespace pdf_helpers {

using PdfTextEntry = std::pair<std::pair<int64_t, int64_t>, std::string>;
using PdfPageEntries = List<PdfTextEntry>;

// Write [pages] to [path] as a PDF with pages [page_w] by [page_h]
// points.
bool emit_pdf(const List<PdfPageEntries>& pages, const std::string& path,
              int64_t page_w, int64_t page_h);

// Whether the Print Preview window is open, and opening or closing it.
bool preview_open();
void set_preview_open(bool open);

// The Print Preview window over [pages], [page_w] by [page_h] points:
// one page at a time, drawn to fit the window, with a paper-size choice
// that sets the "paper" preference and buttons to page through.
void print_preview(const List<PdfPageEntries>& pages, int64_t page_w,
                   int64_t page_h);

}  // namespace pdf_helpers

#endif  // INCLUDED_PDF_HELPERS
