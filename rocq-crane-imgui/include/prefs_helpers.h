// Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License.
//
// Per-user display preferences, persisted at ~/.config/rocqsheet/config
// as "key=value" lines: the colour theme.  They belong to the user,
// not the workbook, so the save file does not carry them.
//
// Themes: 0 light, 1 dark, 2 high-contrast light, 3 high-contrast
// dark.

#ifndef ROCQSHEET_PREFS_HELPERS_H
#define ROCQSHEET_PREFS_HELPERS_H

#include <imgui.h>

#include <cstdint>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <sstream>
#include <string>
#include <system_error>

#include "recent_helpers.h"

namespace prefs_helpers {

struct Prefs {
  int64_t theme = 1;
};

inline Prefs g_prefs;

inline std::filesystem::path prefs_path() {
  return recent_helpers::config_dir() / "config";
}

// The preferences a config text sets, over the defaults; unknown keys
// and malformed values are ignored.
inline Prefs parse(const std::string& text) {
  Prefs p;
  std::istringstream in(text);
  std::string line;
  while (std::getline(in, line)) {
    const auto eq = line.find('=');
    if (eq == std::string::npos) continue;
    const std::string key = line.substr(0, eq);
    char* end = nullptr;
    const long long v = std::strtoll(line.c_str() + eq + 1, &end, 10);
    if (end == line.c_str() + eq + 1) continue;
    if (key == "theme" && v >= 0 && v <= 3) p.theme = v;
  }
  return p;
}

inline std::string serialize(const Prefs& p) {
  return "theme=" + std::to_string(p.theme) + "\n";
}

inline void save() {
  std::error_code ec;
  std::filesystem::create_directories(recent_helpers::config_dir(), ec);
  if (ec) return;
  const auto target = prefs_path();
  auto tmp = target;
  tmp += ".tmp";
  {
    std::ofstream out(tmp, std::ios::binary | std::ios::trunc);
    if (!out.is_open()) return;
    out << serialize(g_prefs);
  }
  std::filesystem::rename(tmp, target, ec);
}

// Black on white, or white on black, with every frame outlined and a
// selection colour the cell text stays readable on.
inline void high_contrast(bool dark) {
  if (dark) ImGui::StyleColorsDark(); else ImGui::StyleColorsLight();
  ImVec4* c = ImGui::GetStyle().Colors;
  const ImVec4 fg = dark ? ImVec4(1, 1, 1, 1) : ImVec4(0, 0, 0, 1);
  const ImVec4 bg = dark ? ImVec4(0, 0, 0, 1) : ImVec4(1, 1, 1, 1);
  const ImVec4 sel = dark ? ImVec4(0.0f, 0.0f, 0.6f, 1) : ImVec4(1.0f, 1.0f, 0.4f, 1);
  const ImVec4 hover = dark ? ImVec4(0.0f, 0.3f, 0.3f, 1) : ImVec4(0.8f, 0.9f, 1.0f, 1);
  for (ImGuiCol k : {ImGuiCol_WindowBg, ImGuiCol_ChildBg, ImGuiCol_PopupBg,
                     ImGuiCol_MenuBarBg, ImGuiCol_FrameBg, ImGuiCol_TitleBg,
                     ImGuiCol_TitleBgActive, ImGuiCol_TableHeaderBg,
                     ImGuiCol_TableRowBg, ImGuiCol_TableRowBgAlt,
                     ImGuiCol_Button, ImGuiCol_Tab}) {
    c[k] = bg;
  }
  for (ImGuiCol k : {ImGuiCol_Text, ImGuiCol_Border, ImGuiCol_Separator,
                     ImGuiCol_TableBorderStrong, ImGuiCol_TableBorderLight,
                     ImGuiCol_CheckMark}) {
    c[k] = fg;
  }
  for (ImGuiCol k : {ImGuiCol_Header, ImGuiCol_HeaderActive,
                     ImGuiCol_ButtonActive, ImGuiCol_TabSelected,
                     ImGuiCol_FrameBgActive}) {
    c[k] = sel;
  }
  for (ImGuiCol k : {ImGuiCol_HeaderHovered, ImGuiCol_ButtonHovered,
                     ImGuiCol_TabHovered, ImGuiCol_FrameBgHovered}) {
    c[k] = hover;
  }
}

inline void apply_theme() {
  ImGuiStyle& st = ImGui::GetStyle();
  switch (g_prefs.theme) {
    case 0: ImGui::StyleColorsLight(); break;
    case 2: high_contrast(false); break;
    case 3: high_contrast(true); break;
    default: ImGui::StyleColorsDark(); break;
  }
  const bool hc = g_prefs.theme >= 2;
  st.FrameBorderSize = hc ? 1.0f : 0.0f;
  st.WindowBorderSize = 1.0f;
  st.PopupBorderSize = 1.0f;
}

// Read the config file and apply it; called once the ImGui context
// exists.
inline void load() {
  std::ifstream in(prefs_path());
  if (in.is_open()) {
    std::ostringstream ss;
    ss << in.rdbuf();
    g_prefs = parse(ss.str());
  }
  apply_theme();
}

inline int64_t theme() { return g_prefs.theme; }

inline void set_theme(int64_t t) {
  if (t < 0 || t > 3 || t == g_prefs.theme) return;
  g_prefs.theme = t;
  apply_theme();
  save();
}

}  // namespace prefs_helpers

#endif  // ROCQSHEET_PREFS_HELPERS_H
