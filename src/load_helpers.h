// Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License.
//
// Save-file support for theories/SaveLoad.v: the line escaping of
// format version 4, and the line loop that runs [load_run].  The loop
// hands each line to the extracted [load_line] and writes the cells it
// returns into the sheet in place, so loading a file copies the sheet
// once rather than once per cell.

#ifndef INCLUDED_LOAD_HELPERS
#define INCLUDED_LOAD_HELPERS

#include <cstdint>
#include <string>
#include <utility>
#include <variant>

namespace load_helpers {

// A backslash, line feed and carriage return become \\, \n and \r.
inline std::string escape(const std::string& s) {
  std::string out;
  out.reserve(s.size());
  for (char c : s) {
    switch (c) {
      case '\\': out += "\\\\"; break;
      case '\n': out += "\\n";  break;
      case '\r': out += "\\r";  break;
      default:   out.push_back(c);
    }
  }
  return out;
}

// The inverse of [escape]; any other backslash pair stands for its
// second character, and a final lone backslash stays.
inline std::string unescape(const std::string& s) {
  std::string out;
  out.reserve(s.size());
  for (size_t i = 0; i < s.size(); ++i) {
    if (s[i] == '\\' && i + 1 < s.size()) {
      const char d = s[i + 1];
      out.push_back(d == 'n' ? '\n' : d == 'r' ? '\r' : d);
      ++i;
    } else {
      out.push_back(s[i]);
    }
  }
  return out;
}

// [load_run]: each line of [text], without its line feed, through
// [load_line], until the text ends or the loader stops.  A [LoadCell]
// step sets the cell in the current sheet; a [LoadNext] step replaces
// the loader state.
template <typename LoadState, typename LineFn>
inline LoadState run_lines(LoadState st, const std::string& text,
                           LineFn load_line) {
  const size_t n = text.size();
  size_t i = 0;
  while (i < n && !st.ld_stop) {
    size_t eol = text.find('\n', i);
    if (eol == std::string::npos) eol = n;
    auto step = load_line(st, text.substr(i, eol - i));
    using Step = decltype(step);
    if (std::holds_alternative<typename Step::LoadCell>(step.v())) {
      auto& cell = std::get<typename Step::LoadCell>(step.v_mut());
      st.ld_ls.ls_sheet =
          std::move(st.ld_ls.ls_sheet).set(cell.d_a0, std::move(cell.d_a1));
    } else {
      st = std::move(std::get<typename Step::LoadNext>(step.v_mut()).d_a0);
    }
    i = eol + 1;
  }
  return st;
}

}  // namespace load_helpers

#endif  // INCLUDED_LOAD_HELPERS
