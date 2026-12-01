// Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License.
//
// Decimal text and binary64, behind the kernel's [float_of_literal]
// and [float_to_literal] axioms (theories/Rocqsheet.v).
//
// [from_literal] reads the unsigned literal syntax the formula parser
// accepts (digits, an optional fraction, an optional exponent) to the
// nearest double; a magnitude past the range of double reads as an
// infinity, one below it as zero.  Nothing in the program sets
// LC_NUMERIC, so strtod reads '.' as the decimal point.
//
// [to_literal] prints the shortest text that reads back as the same
// double, and adds ".0" when that text has neither a fraction nor an
// exponent, so it reads back as a float rather than an integer.  The
// infinities print as 1e999 and -1e999, which read back as themselves.

#ifndef INCLUDED_FLOAT_TEXT_HELPERS
#define INCLUDED_FLOAT_TEXT_HELPERS

#include <charconv>
#include <cmath>
#include <cstdlib>
#include <string>

namespace float_text_helpers {

inline double from_literal(const std::string& s) {
  return std::strtod(s.c_str(), nullptr);
}

inline std::string to_literal(double f) {
  if (std::isnan(f)) return "nan";
  if (std::isinf(f)) return f > 0 ? "1e999" : "-1e999";
  char buf[64];
  auto res = std::to_chars(buf, buf + sizeof buf, f);
  std::string s(buf, res.ptr);
  if (s.find_first_of(".eE") == std::string::npos) s += ".0";
  return s;
}

}  // namespace float_text_helpers

#endif  // INCLUDED_FLOAT_TEXT_HELPERS
