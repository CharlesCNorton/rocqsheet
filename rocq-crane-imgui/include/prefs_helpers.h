// Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License.
//
// Per-user preferences, persisted at ~/.config/rocqsheet/config as
// "key=value" lines: the colour theme, the text size, the UI scale,
// the accessibility mode and the paper size printing uses (0 US
// Letter, 1 A4, 2 US Legal).  They belong to the user, not the
// workbook, so the save file does not carry them.
//
// Themes: 0 light, 1 dark, 2 high-contrast light, 3 high-contrast
// dark.  The text size is the font's pixel height at 100% scale; the
// UI scale, a percentage, multiplies the font and every padding and
// spacing.  Accessibility mode raises the text size to at least 18 px
// and the scale to at least 125%.

#ifndef ROCQSHEET_PREFS_HELPERS_H
#define ROCQSHEET_PREFS_HELPERS_H

#include <imgui.h>
#include <imgui_impl_opengl3.h>

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <sstream>
#include <string>
#include <system_error>

#include "imgui_helpers.h"
#include "recent_helpers.h"

namespace prefs_helpers {

struct Prefs {
  int64_t theme = 1;
  int64_t font_px = 13;
  int64_t ui_scale = 100;
  int64_t accessible = 0;
  int64_t paper = 0;
  bool operator==(const Prefs&) const = default;
};

inline Prefs g_prefs;

inline std::filesystem::path prefs_path() {
  return recent_helpers::config_dir() / "config";
}

// [p] with [key] set to [v] when [v] is in the key's range.
inline bool set_field(Prefs& p, const std::string& key, long long v) {
  if (key == "theme" && v >= 0 && v <= 3) { p.theme = v; return true; }
  if (key == "font_px" && v >= 8 && v <= 40) { p.font_px = v; return true; }
  if (key == "ui_scale" && v >= 50 && v <= 300) { p.ui_scale = v; return true; }
  if (key == "accessible" && (v == 0 || v == 1)) { p.accessible = v; return true; }
  if (key == "paper" && v >= 0 && v <= 2) { p.paper = v; return true; }
  return false;
}

// The preferences a config text sets, over the defaults; unknown keys
// and out-of-range or malformed values are ignored.
inline Prefs parse(const std::string& text) {
  Prefs p;
  std::istringstream in(text);
  std::string line;
  while (std::getline(in, line)) {
    const auto eq = line.find('=');
    if (eq == std::string::npos) continue;
    char* end = nullptr;
    const long long v = std::strtoll(line.c_str() + eq + 1, &end, 10);
    if (end == line.c_str() + eq + 1) continue;
    set_field(p, line.substr(0, eq), v);
  }
  return p;
}

inline std::string serialize(const Prefs& p) {
  return "theme=" + std::to_string(p.theme) + "\n" +
         "font_px=" + std::to_string(p.font_px) + "\n" +
         "ui_scale=" + std::to_string(p.ui_scale) + "\n" +
         "accessible=" + std::to_string(p.accessible) + "\n" +
         "paper=" + std::to_string(p.paper) + "\n";
}

// The text size and UI scale in effect, accessibility mode included.
inline int64_t base_font_px(const Prefs& p) {
  return p.accessible ? std::max<int64_t>(p.font_px, 18) : p.font_px;
}
inline int64_t scale_pct(const Prefs& p) {
  return p.accessible ? std::max<int64_t>(p.ui_scale, 125) : p.ui_scale;
}
// The font's pixel height: the text size times the scale, to the
// nearest whole pixel.
inline float font_px(const Prefs& p) {
  return static_cast<float>((base_font_px(p) * scale_pct(p) + 50) / 100);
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

// The style from scratch: the theme's colours and borders, then every
// size scaled.  The pixel sizes the app passes in (column widths, the
// reference box, chart and button sizes) follow the font through
// imgui_helpers::size_scale.
inline void apply_style() {
  ImGuiStyle& st = ImGui::GetStyle();
  st = ImGuiStyle();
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
  st.ScaleAllSizes(static_cast<float>(scale_pct(g_prefs)) / 100.0f);
}

// The font atlas rebuilt at the text size in effect.
inline void build_font_atlas() {
  ImGuiIO& io = ImGui::GetIO();
  io.Fonts->Clear();
  ImFontConfig cfg;
  cfg.SizePixels = font_px(g_prefs);
  io.Fonts->AddFontDefault(&cfg);
  io.Fonts->Build();
}

// Set when the text size changed; the next frame rebuilds the font
// atlas and its texture before the frame starts.
inline bool g_fonts_dirty = false;

inline void before_frame() {
  if (!g_fonts_dirty) return;
  g_fonts_dirty = false;
  build_font_atlas();
  ImGui_ImplOpenGL3_DestroyFontsTexture();
  ImGui_ImplOpenGL3_CreateFontsTexture();
}

// Read the config file and apply it.  Called once the ImGui context
// exists and before the first frame, whose backend set-up uploads the
// font atlas built here.
inline void load() {
  std::ifstream in(prefs_path());
  if (in.is_open()) {
    std::ostringstream ss;
    ss << in.rdbuf();
    g_prefs = parse(ss.str());
  }
  apply_style();
  build_font_atlas();
  imgui_helpers::g_before_frame = before_frame;
}

// The preference [key]: the stored "theme", "font_px", "ui_scale",
// "accessible" and "paper", or the text size and scale in effect,
// "text_px" and "scale_pct".
inline int64_t pref(const std::string& key) {
  if (key == "theme") return g_prefs.theme;
  if (key == "font_px") return g_prefs.font_px;
  if (key == "ui_scale") return g_prefs.ui_scale;
  if (key == "accessible") return g_prefs.accessible;
  if (key == "paper") return g_prefs.paper;
  if (key == "text_px") return base_font_px(g_prefs);
  if (key == "scale_pct") return scale_pct(g_prefs);
  return 0;
}

// Set the stored preference [key] to [v] when [v] is in its range,
// restyle when it is a display preference, and save.
inline void set_pref(const std::string& key, int64_t v) {
  Prefs next = g_prefs;
  if (!set_field(next, key, v) || next == g_prefs) return;
  const float old_px = font_px(g_prefs);
  g_prefs = next;
  if (key != "paper") apply_style();
  if (font_px(g_prefs) != old_px) g_fonts_dirty = true;
  save();
}

}  // namespace prefs_helpers

#endif  // ROCQSHEET_PREFS_HELPERS_H
