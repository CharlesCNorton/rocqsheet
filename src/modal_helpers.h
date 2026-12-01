// Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License.
//
// reusable ImGui modal-popup framework.  Popup visibility is
// owned by ImGui (OpenPopup / BeginPopupModal); per-modal text buffers
// are C++ statics here, mirroring the g_window / g_clipper pattern in
// imgui_helpers.  The Coq tree drives a modal as an effect that
// reports the user's committed answer on the frame it happens:
//   modal_helpers::open(id)        -- arm the popup named id
//   modal_helpers::confirm(id, m)  -- 0 pending/closed, 1 OK, 2 Cancel
//   modal_helpers::find_replace()  -- (done, (find_text, replace_text))
//
// Each render function must be called every frame from the same ImGui
// ID scope that called open() (the main window body), or the popup
// will never appear.

#ifndef ROCQSHEET_MODAL_HELPERS_H
#define ROCQSHEET_MODAL_HELPERS_H

#include <imgui.h>

#include <algorithm>
#include <cctype>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <string>
#include <utility>
#include <vector>

namespace modal_helpers {

// Deferred-open latch: open() may be called from any ImGui ID scope
// (the menu runs inside the main window, shortcuts run outside), but
// OpenPopup must execute in the same scope as BeginPopupModal.  The
// renderers below consume the latch at their fixed call site.
inline std::string g_pending_open;

// The text the armed prompt's field starts with.
inline std::string g_pending_text;

inline void open(const std::string& id) {
  g_pending_open = id;
  g_pending_text.clear();
}

// Arm the prompt named [id] with its field holding [text].
inline void open_with(const std::string& id, const std::string& text) {
  g_pending_open = id;
  g_pending_text = text;
}

// The file an Open is waiting on while the "Open file" prompt asks
// about unsaved changes.
inline std::string g_pending_open_path;

inline void pending_open_set(const std::string& path) {
  g_pending_open_path = path;
}

inline std::string pending_open_get() {
  return g_pending_open_path;
}

// Open the popup [id] when it is the one armed; true on that frame.
inline bool consume_pending(const char* id) {
  if (g_pending_open != id) return false;
  ImGui::OpenPopup(id);
  g_pending_open.clear();
  return true;
}

// A button [w] pixels wide at the 13 px font, wider in proportion at a
// larger one.
inline bool button(const char* label, float w) {
  return ImGui::Button(label, ImVec2(w * ImGui::GetFontSize() / 13.0f, 0));
}

// Generic confirm prompt.  Returns 1 on the OK frame, 2 on the
// Cancel frame, 0 otherwise.
inline int64_t confirm(const std::string& id, const std::string& msg) {
  int64_t result = 0;
  consume_pending(id.c_str());
  if (ImGui::BeginPopupModal(id.c_str(), nullptr,
                             ImGuiWindowFlags_AlwaysAutoResize)) {
    ImGui::TextUnformatted(msg.c_str());
    ImGui::Separator();
    if (button("OK", 120)) {
      result = 1;
      ImGui::CloseCurrentPopup();
    }
    ImGui::SetItemDefaultFocus();
    ImGui::SameLine();
    if (button("Cancel", 120)) {
      result = 2;
      ImGui::CloseCurrentPopup();
    }
    ImGui::EndPopup();
  }
  return result;
}

// three-button confirm.  Returns 1 / 2 / 3 on the frame the
// corresponding button is clicked, 0 otherwise.
inline int64_t confirm3(const std::string& id, const std::string& msg,
                        const std::string& b1, const std::string& b2,
                        const std::string& b3) {
  int64_t result = 0;
  consume_pending(id.c_str());
  if (ImGui::BeginPopupModal(id.c_str(), nullptr,
                             ImGuiWindowFlags_AlwaysAutoResize)) {
    ImGui::TextUnformatted(msg.c_str());
    ImGui::Separator();
    if (ImGui::Button(b1.c_str())) {
      result = 1;
      ImGui::CloseCurrentPopup();
    }
    ImGui::SetItemDefaultFocus();
    ImGui::SameLine();
    if (ImGui::Button(b2.c_str())) {
      result = 2;
      ImGui::CloseCurrentPopup();
    }
    ImGui::SameLine();
    if (ImGui::Button(b3.c_str())) {
      result = 3;
      ImGui::CloseCurrentPopup();
    }
    ImGui::EndPopup();
  }
  return result;
}

// Single-text-field prompt (sheet rename, validation rule, column
// width).  The field starts with the text the prompt was armed with,
// selected and holding the keyboard.  Returns (done, text); done is
// true exactly on the frame OK is clicked or Enter is pressed.
inline std::pair<bool, std::string> text_prompt(const std::string& id,
                                                const std::string& label) {
  static char buf[256] = "";
  bool done = false;
  std::string out;
  if (consume_pending(id.c_str())) {
    std::snprintf(buf, sizeof buf, "%s", g_pending_text.c_str());
    g_pending_text.clear();
  }
  if (ImGui::BeginPopupModal(id.c_str(), nullptr,
                             ImGuiWindowFlags_AlwaysAutoResize)) {
    if (ImGui::IsWindowAppearing()) ImGui::SetKeyboardFocusHere();
    const bool enter = ImGui::InputText(
        label.c_str(), buf, sizeof buf,
        ImGuiInputTextFlags_AutoSelectAll | ImGuiInputTextFlags_EnterReturnsTrue);
    ImGui::Separator();
    if (button("OK", 120) || enter) {
      done = true;
      out = buf;
      buf[0] = '\0';
      ImGui::CloseCurrentPopup();
    }
    ImGui::SameLine();
    if (button("Cancel", 120)) {
      buf[0] = '\0';
      ImGui::CloseCurrentPopup();
    }
    ImGui::EndPopup();
  }
  return {done, out};
}

// Whether [hay] holds [needle], ASCII letters matching either case.
inline bool contains_nocase(const std::string& hay, const char* needle) {
  const size_t n = std::strlen(needle);
  if (n == 0) return true;
  for (size_t i = 0; i + n <= hay.size(); ++i) {
    size_t k = 0;
    while (k < n && std::toupper(static_cast<unsigned char>(hay[i + k])) ==
                        std::toupper(static_cast<unsigned char>(needle[k])))
      ++k;
    if (k == n) return true;
  }
  return false;
}

// The Insert Function dialog over [catalogue], one line per function
// holding its call, its description and an example formula, separated
// by tabs.  The list shows the functions whose line holds the search
// text, and the highlighted one's description and example below it;
// Up and Down move the highlight, and Enter, Insert or a double-click
// chooses the highlighted function, Escape or Cancel closes the
// dialog.  Returns (done, name), done exactly on the frame a function
// is chosen, with that function's name.
inline std::pair<bool, std::string> function_picker(
    const std::string& catalogue) {
  static char search[64] = "";
  static int pick = 0;
  const char* id = "Insert Function";
  bool done = false;
  std::string name;
  if (consume_pending(id)) {
    search[0] = '\0';
    pick = 0;
  }
  if (!ImGui::BeginPopupModal(id, nullptr, ImGuiWindowFlags_AlwaysAutoResize))
    return {false, name};
  const float k = ImGui::GetFontSize() / 13.0f;
  if (ImGui::IsWindowAppearing()) ImGui::SetKeyboardFocusHere();
  const bool enter = ImGui::InputText("Search", search, sizeof search,
                                      ImGuiInputTextFlags_EnterReturnsTrue);
  struct Entry { std::string call, desc, example; };
  std::vector<Entry> shown;
  size_t at = 0;
  while (at < catalogue.size()) {
    size_t end = catalogue.find('\n', at);
    if (end == std::string::npos) end = catalogue.size();
    const std::string line = catalogue.substr(at, end - at);
    at = end + 1;
    if (!contains_nocase(line, search)) continue;
    Entry e;
    const size_t t1 = line.find('\t');
    e.call = line.substr(0, t1);
    if (t1 != std::string::npos) {
      const size_t t2 = line.find('\t', t1 + 1);
      e.desc = line.substr(t1 + 1, t2 == std::string::npos
                                       ? std::string::npos : t2 - t1 - 1);
      if (t2 != std::string::npos) e.example = "Example: =" + line.substr(t2 + 1);
    }
    shown.push_back(std::move(e));
  }
  const int count = static_cast<int>(shown.size());
  bool moved = false;
  if (ImGui::IsKeyPressed(ImGuiKey_DownArrow)) { ++pick; moved = true; }
  if (ImGui::IsKeyPressed(ImGuiKey_UpArrow)) { --pick; moved = true; }
  pick = count == 0 ? 0 : std::clamp(pick, 0, count - 1);
  bool chosen = enter;
  ImGui::BeginChild("functions", ImVec2(560.0f * k, 240.0f * k),
                    ImGuiChildFlags_Borders);
  for (int i = 0; i < count; ++i) {
    if (ImGui::Selectable(shown[static_cast<size_t>(i)].call.c_str(),
                          i == pick, ImGuiSelectableFlags_AllowDoubleClick)) {
      pick = i;
      if (ImGui::IsMouseDoubleClicked(ImGuiMouseButton_Left)) chosen = true;
    }
    if (i == pick && moved) ImGui::SetScrollHereY();
  }
  ImGui::EndChild();
  ImGui::PushTextWrapPos(ImGui::GetCursorPosX() + 560.0f * k);
  if (count == 0) {
    ImGui::TextUnformatted("No function matches.");
    ImGui::TextUnformatted("");
  } else {
    const Entry& e = shown[static_cast<size_t>(pick)];
    ImGui::TextUnformatted(e.desc.c_str());
    ImGui::TextUnformatted(e.example.c_str());
  }
  ImGui::PopTextWrapPos();
  ImGui::Separator();
  if (button("Insert", 120)) chosen = true;
  ImGui::SameLine();
  const bool cancel =
      button("Cancel", 120) || ImGui::IsKeyPressed(ImGuiKey_Escape);
  if (chosen && count > 0) {
    const std::string& call = shown[static_cast<size_t>(pick)].call;
    name = call.substr(0, call.find('('));
    done = true;
    ImGui::CloseCurrentPopup();
  } else if (cancel) {
    ImGui::CloseCurrentPopup();
  }
  ImGui::EndPopup();
  return {done, name};
}

// The Goal Seek dialog: the cell to set, which starts with the text the
// dialog was armed with, the value to reach and the cell to change.
// Returns (done, (set, (value, changing))), done exactly on the frame OK
// is clicked or Enter is pressed.
inline std::pair<bool, std::pair<std::string, std::pair<std::string, std::string>>>
goal_seek() {
  static char set_buf[32] = "";
  static char to_buf[64] = "";
  static char by_buf[32] = "";
  const char* id = "Goal Seek";
  bool done = false;
  if (consume_pending(id)) {
    std::snprintf(set_buf, sizeof set_buf, "%s", g_pending_text.c_str());
    g_pending_text.clear();
    to_buf[0] = '\0';
    by_buf[0] = '\0';
  }
  if (ImGui::BeginPopupModal(id, nullptr, ImGuiWindowFlags_AlwaysAutoResize)) {
    if (ImGui::IsWindowAppearing()) ImGui::SetKeyboardFocusHere();
    const ImGuiInputTextFlags f = ImGuiInputTextFlags_EnterReturnsTrue;
    bool enter = ImGui::InputText("Set cell", set_buf, sizeof set_buf, f);
    enter = ImGui::InputText("To value", to_buf, sizeof to_buf, f) || enter;
    enter = ImGui::InputText("By changing cell", by_buf, sizeof by_buf, f) || enter;
    ImGui::Separator();
    if (button("OK", 120) || enter) {
      done = true;
      ImGui::CloseCurrentPopup();
    }
    ImGui::SameLine();
    if (button("Cancel", 120)) ImGui::CloseCurrentPopup();
    ImGui::EndPopup();
  }
  return {done, {set_buf, {to_buf, by_buf}}};
}

// The New Chart dialog: the range, which starts with the text the
// dialog was armed with, the kind (line, bar, pie, scatter, area,
// histogram, numbered from 0), the title and the axis labels.  Returns
// (done, (range, (kind, (title, (x label, y label))))), done exactly on
// the frame OK is clicked or Enter is pressed.
inline std::pair<bool,
                 std::pair<std::string,
                           std::pair<int64_t,
                                     std::pair<std::string,
                                               std::pair<std::string,
                                                         std::string>>>>>
chart_wizard() {
  static char range_buf[32] = "";
  static char title_buf[128] = "";
  static char x_buf[64] = "";
  static char y_buf[64] = "";
  static int kind = 0;
  const char* id = "New Chart";
  bool done = false;
  if (consume_pending(id)) {
    std::snprintf(range_buf, sizeof range_buf, "%s", g_pending_text.c_str());
    g_pending_text.clear();
    title_buf[0] = x_buf[0] = y_buf[0] = '\0';
    kind = 0;
  }
  if (ImGui::BeginPopupModal(id, nullptr, ImGuiWindowFlags_AlwaysAutoResize)) {
    static const char* const kinds[] = {"Line", "Bar", "Pie",
                                        "Scatter", "Area", "Histogram"};
    if (ImGui::IsWindowAppearing()) ImGui::SetKeyboardFocusHere();
    const ImGuiInputTextFlags f = ImGuiInputTextFlags_EnterReturnsTrue;
    bool enter = ImGui::InputText("Range", range_buf, sizeof range_buf, f);
    ImGui::Combo("Kind", &kind, kinds, 6);
    enter = ImGui::InputText("Title", title_buf, sizeof title_buf, f) || enter;
    enter = ImGui::InputText("X axis label", x_buf, sizeof x_buf, f) || enter;
    enter = ImGui::InputText("Y axis label", y_buf, sizeof y_buf, f) || enter;
    ImGui::Separator();
    if (button("OK", 120) || enter) {
      done = true;
      ImGui::CloseCurrentPopup();
    }
    ImGui::SameLine();
    if (button("Cancel", 120)) ImGui::CloseCurrentPopup();
    ImGui::EndPopup();
  }
  return {done, {range_buf, {kind, {title_buf, {x_buf, y_buf}}}}};
}

// The Comment dialog: the cell's [thread], one comment to a line, and
// a field for a new comment, which opens empty and holding the
// keyboard.  Returns (true, text) on the frame OK is clicked.
inline std::pair<bool, std::string> comment(const std::string& thread) {
  static char buf[1024] = "";
  const char* id = "Comment";
  bool done = false;
  std::string out;
  if (consume_pending(id)) buf[0] = '\0';
  if (ImGui::BeginPopupModal(id, nullptr, ImGuiWindowFlags_AlwaysAutoResize)) {
    const float k = ImGui::GetFontSize() / 13.0f;
    if (!thread.empty()) {
      ImGui::PushTextWrapPos(ImGui::GetCursorPosX() + 420.0f * k);
      ImGui::TextUnformatted(thread.c_str());
      ImGui::PopTextWrapPos();
      ImGui::Separator();
    }
    if (ImGui::IsWindowAppearing()) ImGui::SetKeyboardFocusHere();
    ImGui::InputTextMultiline("##comment", buf, sizeof buf,
                              ImVec2(420.0f * k, 90.0f * k));
    ImGui::Separator();
    if (button(thread.empty() ? "Add" : "Reply", 120)) {
      done = true;
      out = buf;
      buf[0] = '\0';
      ImGui::CloseCurrentPopup();
    }
    ImGui::SameLine();
    if (button("Cancel", 120)) {
      buf[0] = '\0';
      ImGui::CloseCurrentPopup();
    }
    ImGui::EndPopup();
  }
  return {done, out};
}

// The Format Cells dialog's fields, set when it is armed.
struct FormatFields {
  bool bold = false;
  bool border = false;
  bool coloured = false;
  float colour[3] = {0, 0, 0};
  int align = 0;
  int kind = 0;
  int digits = 2;
};
inline FormatFields g_format;

// Arm the Format Cells dialog with a format: bold, text colour
// (0xRRGGBB, 0 for the theme's), border, alignment (0 left, 1 centre,
// 2 right), number kind (0 general, 1 decimal, 2 currency, 3 percent,
// 4 date) and decimal digits.
inline void format_cells_open(bool bold, int64_t colour, bool border,
                              int64_t align, int64_t kind, int64_t digits) {
  g_format.bold = bold;
  g_format.border = border;
  g_format.coloured = colour != 0;
  g_format.colour[0] = static_cast<float>((colour >> 16) & 0xFF) / 255.0f;
  g_format.colour[1] = static_cast<float>((colour >> 8) & 0xFF) / 255.0f;
  g_format.colour[2] = static_cast<float>(colour & 0xFF) / 255.0f;
  g_format.align = static_cast<int>(std::clamp<int64_t>(align, 0, 2));
  g_format.kind = static_cast<int>(std::clamp<int64_t>(kind, 0, 4));
  g_format.digits = static_cast<int>(std::clamp<int64_t>(digits, 0, 10));
  g_pending_open = "Format Cells";
  g_pending_text.clear();
}

// The Format Cells dialog.  Returns (true, format) on the frame OK is
// clicked or Enter is pressed, the format as [format_cells_open] takes
// it; (false, _) otherwise.
inline std::pair<bool, std::pair<bool, std::pair<int64_t, std::pair<bool,
    std::pair<int64_t, std::pair<int64_t, int64_t>>>>>>
format_cells() {
  const char* id = "Format Cells";
  bool done = false;
  consume_pending(id);
  FormatFields& f = g_format;
  if (ImGui::BeginPopupModal(id, nullptr, ImGuiWindowFlags_AlwaysAutoResize)) {
    ImGui::Checkbox("Bold", &f.bold);
    ImGui::SameLine();
    ImGui::Checkbox("Border", &f.border);
    ImGui::Checkbox("Text colour", &f.coloured);
    if (f.coloured) {
      ImGui::SameLine();
      ImGui::ColorEdit3("##colour", f.colour, ImGuiColorEditFlags_NoInputs);
    }
    ImGui::TextUnformatted("Alignment:");
    ImGui::SameLine();
    ImGui::RadioButton("Left", &f.align, 0);
    ImGui::SameLine();
    ImGui::RadioButton("Centre", &f.align, 1);
    ImGui::SameLine();
    ImGui::RadioButton("Right", &f.align, 2);
    static const char* const kinds[] = {"General", "Decimal", "Currency",
                                        "Percent", "Date"};
    ImGui::SetNextItemWidth(ImGui::GetFontSize() * 9.0f);
    ImGui::Combo("Number", &f.kind, kinds, 5);
    if (f.kind == 1) {
      ImGui::SetNextItemWidth(ImGui::GetFontSize() * 7.0f);
      if (ImGui::InputInt("Digits", &f.digits)) f.digits = std::clamp(f.digits, 0, 10);
    }
    ImGui::Separator();
    const bool enter = !ImGui::GetIO().WantTextInput &&
                       ImGui::IsKeyPressed(ImGuiKey_Enter, false);
    if (button("OK", 120) || enter) {
      done = true;
      ImGui::CloseCurrentPopup();
    }
    ImGui::SameLine();
    if (button("Cancel", 120)) ImGui::CloseCurrentPopup();
    ImGui::EndPopup();
  }
  auto channel = [](float v) {
    return static_cast<int64_t>(std::lround(std::clamp(v, 0.0f, 1.0f) * 255.0f));
  };
  const int64_t colour =
      f.coloured ? (channel(f.colour[0]) << 16) | (channel(f.colour[1]) << 8) |
                       channel(f.colour[2])
                 : 0;
  return {done, {f.bold, {colour, {f.border, {f.align, {f.kind, f.digits}}}}}};
}

// The Conditional Formatting dialog's fields for a new rule.
struct CondFields {
  char range[64] = "";
  int op = 0;
  char value[128] = "";
  bool coloured = true;
  float colour[3] = {0.75f, 0.0f, 0.0f};
  bool filled = false;
  float fill[3] = {1.0f, 0.88f, 0.5f};
  bool bold = false;
};
inline CondFields g_cond;

using CondRuleFields =
    std::pair<std::string,
              std::pair<int64_t, std::pair<std::string,
                                           std::pair<int64_t, std::pair<int64_t, bool>>>>>;

// 0xRRGGBB of a colour edit's channels; a colour that packs to 0, which
// means none, is taken as 0x010101.
inline int64_t pack_rgb(const float c[3]) {
  auto channel = [](float v) {
    return static_cast<int64_t>(std::lround(std::clamp(v, 0.0f, 1.0f) * 255.0f));
  };
  const int64_t rgb = (channel(c[0]) << 16) | (channel(c[1]) << 8) | channel(c[2]);
  return rgb == 0 ? 0x010101 : rgb;
}

// The Conditional Formatting dialog over the active sheet's rules, one
// description per line of [rules], each with a Delete button, and the
// fields of a new rule: its range, starting as the text the dialog was
// opened with, a comparison and its operand, a text colour, a fill and
// bold.  (1, rule) on the frame Add Rule is clicked or Enter pressed,
// the comparison numbered >, >=, <, <=, =, <>, contains from 0 and a
// colour left unticked 0; (2 + k, _) on the frame rule k's Delete is
// clicked; (0, _) otherwise.
inline std::pair<int64_t, CondRuleFields> cond_editor(const std::string& rules) {
  const char* id = "Conditional Formatting";
  std::pair<int64_t, CondRuleFields> out{0, {}};
  CondFields& f = g_cond;
  if (consume_pending(id)) {
    std::snprintf(f.range, sizeof f.range, "%s", g_pending_text.c_str());
    g_pending_text.clear();
  }
  if (ImGui::BeginPopupModal(id, nullptr, ImGuiWindowFlags_AlwaysAutoResize)) {
    ImGui::TextUnformatted("Rules of this sheet, the first a cell meets styling it:");
    int k = 0;
    size_t start = 0;
    while (start < rules.size()) {
      size_t end = rules.find('\n', start);
      if (end == std::string::npos) end = rules.size();
      const std::string line = rules.substr(start, end - start);
      ImGui::PushID(k);
      if (button("Delete", 70)) out.first = 2 + k;
      ImGui::SameLine();
      ImGui::TextUnformatted(line.c_str());
      ImGui::PopID();
      ++k;
      start = end + 1;
    }
    if (k == 0) ImGui::TextDisabled("(none)");
    ImGui::Separator();
    static const char* const ops[] = {">", ">=", "<", "<=", "=", "<>", "contains"};
    ImGui::SetNextItemWidth(ImGui::GetFontSize() * 10.0f);
    ImGui::InputText("Range", f.range, sizeof f.range);
    ImGui::SetNextItemWidth(ImGui::GetFontSize() * 6.0f);
    ImGui::Combo("##op", &f.op, ops, 7);
    ImGui::SameLine();
    ImGui::SetNextItemWidth(ImGui::GetFontSize() * 10.0f);
    bool add = ImGui::InputText("Value", f.value, sizeof f.value,
                                ImGuiInputTextFlags_EnterReturnsTrue);
    ImGui::Checkbox("Text colour", &f.coloured);
    ImGui::SameLine();
    ImGui::ColorEdit3("##text", f.colour, ImGuiColorEditFlags_NoInputs);
    ImGui::SameLine();
    ImGui::Checkbox("Fill", &f.filled);
    ImGui::SameLine();
    ImGui::ColorEdit3("##fill", f.fill, ImGuiColorEditFlags_NoInputs);
    ImGui::SameLine();
    ImGui::Checkbox("Bold", &f.bold);
    ImGui::Separator();
    add = add || (!ImGui::GetIO().WantTextInput &&
                  ImGui::IsKeyPressed(ImGuiKey_Enter, false));
    if (button("Add Rule", 120) || add) {
      out.first = 1;
      out.second = {f.range,
                    {f.op, {f.value, {f.coloured ? pack_rgb(f.colour) : 0,
                                      {f.filled ? pack_rgb(f.fill) : 0, f.bold}}}}};
    }
    ImGui::SameLine();
    if (button("Close", 120) || ImGui::IsKeyPressed(ImGuiKey_Escape, false))
      ImGui::CloseCurrentPopup();
    ImGui::EndPopup();
  }
  return out;
}

// A notice: the text the popup [id] was armed with and an OK button.
inline void notice(const std::string& id) {
  static std::string text;
  if (consume_pending(id.c_str())) {
    text = g_pending_text;
    g_pending_text.clear();
  }
  if (ImGui::BeginPopupModal(id.c_str(), nullptr,
                             ImGuiWindowFlags_AlwaysAutoResize)) {
    ImGui::PushTextWrapPos(ImGui::GetFontSize() * 30.0f);
    ImGui::TextUnformatted(text.c_str());
    ImGui::PopTextWrapPos();
    ImGui::Separator();
    if (button("OK", 120) || ImGui::IsKeyPressed(ImGuiKey_Enter, false) ||
        ImGui::IsKeyPressed(ImGuiKey_Escape, false))
      ImGui::CloseCurrentPopup();
    ImGui::EndPopup();
  }
}

// Find / Replace modal.  Two integer-literal fields; the
// pair is reported once, on the Replace All frame, with the buffers
// left intact for the next invocation.
inline std::pair<bool, std::pair<std::string, std::string>> find_replace() {
  static char find_buf[256] = "";
  static char repl_buf[256] = "";
  bool done = false;
  std::string find_text;
  std::string repl_text;
  consume_pending("Find / Replace");
  if (ImGui::BeginPopupModal("Find / Replace", nullptr,
                             ImGuiWindowFlags_AlwaysAutoResize)) {
    ImGui::InputText("Find (integer)", find_buf, sizeof find_buf);
    ImGui::InputText("Replace with", repl_buf, sizeof repl_buf);
    ImGui::Separator();
    if (button("Replace All", 140)) {
      done = true;
      find_text = find_buf;
      repl_text = repl_buf;
      ImGui::CloseCurrentPopup();
    }
    ImGui::SameLine();
    if (button("Cancel", 120)) {
      ImGui::CloseCurrentPopup();
    }
    ImGui::EndPopup();
  }
  return {done, {find_text, repl_text}};
}

}  // namespace modal_helpers

#endif  // ROCQSHEET_MODAL_HELPERS_H
