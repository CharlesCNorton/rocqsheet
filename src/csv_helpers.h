// Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License.
//
// The CSV import loop behind [csv_run] in theories/Csv.v.  The Coq
// Fixpoint stays the executable spec; this loop applies the same
// per-character step without one stack frame per input byte, and
// writes each finished field into the sheet in place.

#ifndef ROCQSHEET_CSV_HELPERS_H
#define ROCQSHEET_CSV_HELPERS_H

#include <cstdint>
#include <utility>

namespace csv_helpers {

template <typename Sheet, typename Cur, typename Step>
inline std::pair<Sheet, Cur> run_impl(int64_t len, Sheet s, Cur cur,
                                      Step&& step) {
  while (cur.cc_next < len) {
    cur = step(std::move(cur));
    if (cur.cc_out.has_value()) {
      s = std::move(s).set(cur.cc_out->first, std::move(cur.cc_out->second));
    }
  }
  return {std::move(s), std::move(cur)};
}

}  // namespace csv_helpers

#endif  // ROCQSHEET_CSV_HELPERS_H
