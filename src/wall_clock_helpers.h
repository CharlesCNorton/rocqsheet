// Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License.
//
// Wall-clock reads behind the kernel's [wall_clock_days] /
// [wall_clock_seconds] axioms.  TODAY is local-time days since
// 1970-01-01 (Hinnant's days-from-civil over the broken-down local
// time), NOW is the Unix epoch-second count.

#ifndef INCLUDED_WALL_CLOCK_HELPERS
#define INCLUDED_WALL_CLOCK_HELPERS

#include <cstdint>
#include <ctime>

namespace wall_clock_helpers {

inline int64_t days_from_civil(int64_t y, int64_t m, int64_t d) {
  y -= m <= 2;
  const int64_t era = (y >= 0 ? y : y - 399) / 400;
  const int64_t yoe = y - era * 400;
  const int64_t doy = (153 * (m + (m > 2 ? -3 : 9)) + 2) / 5 + d - 1;
  const int64_t doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
  return era * 146097 + doe - 719468;
}

inline int64_t today_days() {
  std::time_t t = std::time(nullptr);
  std::tm tmv{};
  localtime_r(&t, &tmv);
  return days_from_civil(tmv.tm_year + 1900, tmv.tm_mon + 1, tmv.tm_mday);
}

inline int64_t now_seconds() {
  return static_cast<int64_t>(std::time(nullptr));
}

}  // namespace wall_clock_helpers

#endif  // INCLUDED_WALL_CLOCK_HELPERS
