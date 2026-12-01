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
