// Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License.
//
// Whole-sheet passes behind theories/Shift.v, Sorting.v and
// SaveLoad.v.  The Coq definitions walk the 52,000-cell grid by
// recursion and set cells through persistent arrays; extracted as is,
// that is one stack frame per cell and, since a named array's set
// copies it, one copy of the sheet per cell.  These loops build the
// result in a single copy and set cells in place through
// persistent_array's rvalue overload.  Each is instantiated where the
// extracted code calls it, so the nested Rocqsheet types stay out of
// this header.

#ifndef INCLUDED_SHEET_HELPERS
#define INCLUDED_SHEET_HELPERS

#include <cstdint>
#include <utility>
#include <variant>

template <typename T> class persistent_array;

namespace sheet_helpers {

// [ge_apply_sheet]: the array whose element i is cell_at(src, ge, i)
// below [n] and src's element i from there on.
template <typename Cell, typename Edit, typename CellAt>
inline persistent_array<Cell> tabulate(int64_t n,
                                       const persistent_array<Cell>& src,
                                       const Edit& ge, CellAt cell_at) {
  const int64_t len = src.length();
  persistent_array<Cell> out(len, src.get(-1));
  for (int64_t i = 0; i < len; ++i) {
    out = std::move(out).set(i, i < n ? cell_at(src, ge, i) : src.get(i));
  }
  return out;
}

// [swap_rows]: rows [a] and [b] of a grid [cols] wide exchanged.
template <typename Cell>
inline persistent_array<Cell> swap_rows(persistent_array<Cell> s, int64_t a,
                                        int64_t b, int64_t cols) {
  for (int64_t c = 0; c < cols; ++c) {
    const int64_t ia = a * cols + c;
    const int64_t ib = b * cols + c;
    Cell ca = s.get(ia);
    Cell cb = s.get(ib);
    s = std::move(s).set(ia, std::move(cb));
    s = std::move(s).set(ib, std::move(ca));
  }
  return s;
}

// [sheet_map_rect]: each cell r of the rectangle tl:br replaced by
// f(r), row by row.  The first in-place set copies the shared sheet
// once; the rest write into that copy.
template <typename Cell, typename Ref, typename F>
inline persistent_array<Cell> map_rect(persistent_array<Cell> s,
                                       const Ref& tl, const Ref& br,
                                       int64_t cols, F f) {
  for (int64_t r = tl.ref_row; r <= br.ref_row; ++r) {
    for (int64_t c = tl.ref_col; c <= br.ref_col; ++c) {
      s = std::move(s).set(r * cols + c, f(Ref{c, r}));
    }
  }
  return s;
}

// [sheet_is_empty]: whether the first [n] cells are all empty.
template <typename Cell>
inline bool all_empty(const persistent_array<Cell>& s, int64_t n) {
  for (int64_t i = 0; i < n; ++i) {
    if (!std::holds_alternative<typename Cell::CEmpty>(s.get(i).v())) {
      return false;
    }
  }
  return true;
}

// [locked_kept]: whether ok(i) holds for every index below [n].
template <typename F>
inline bool all_indices(int64_t n, F ok) {
  for (int64_t i = 0; i < n; ++i) {
    if (!ok(i)) return false;
  }
  return true;
}

}  // namespace sheet_helpers

#endif  // INCLUDED_SHEET_HELPERS
