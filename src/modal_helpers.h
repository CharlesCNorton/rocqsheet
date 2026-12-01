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

#include <cstdint>
#include <cstdio>
#include <cstring>
#include <string>
#include <utility>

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
