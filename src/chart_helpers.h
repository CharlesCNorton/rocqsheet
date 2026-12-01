// Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License.
//
// Forward-declared chart drawing helper.  The implementation lives in
// chart_helpers.cpp where it can include the generated rocqsheet.h
// for the full [List<int64_t>] body — this header keeps a forward
// declaration so the Crane-extracted side can call it without
// re-introducing a circular include.

#ifndef INCLUDED_CHART_HELPERS
#define INCLUDED_CHART_HELPERS

#include <cstdint>
#include <string>
#include <vector>

template <typename T> struct List;

namespace chart_helpers {

void chart_render(int64_t kind, const List<int64_t>& values,
                  const std::string& title, const std::string& xlabel,
                  const std::string& ylabel);

// The counts of a histogram of [vs] over [bins] equal-width bins from
// the least value to the greatest; one bin when all values are equal.
std::vector<int64_t> histogram_counts(const std::vector<int64_t>& vs,
                                      int64_t bins);

}  // namespace chart_helpers

#endif  // INCLUDED_CHART_HELPERS
