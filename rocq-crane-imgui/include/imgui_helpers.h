// Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License.
//
// C++ binding for the imguiE effect interface declared in
// theories/ImGuiE.v.

#ifndef INCLUDED_IMGUI_HELPERS
#define INCLUDED_IMGUI_HELPERS

#include <algorithm>
#include <cctype>
#include <cerrno>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <filesystem>
#include <fstream>
#include <sstream>
#include <string>
#include <memory>
#include <system_error>
#include <unordered_map>
#include <utility>
#include <vector>

#include <fcntl.h>
#include <sys/wait.h>
#include <unistd.h>

#include <imgui.h>
#include <imgui_internal.h>
#include <imgui_impl_glfw.h>
#include <imgui_impl_opengl3.h>
#include <GLFW/glfw3.h>

// Forward declarations of out-of-line helpers.  Bodies live in
// src/chart_helpers.cpp / src/pdf_helpers.cpp where the full
// [List<...>] body is visible.  These declarations only mention
// primitive types or [List<int64_t>] / [List<pair<...>>] so they
// avoid touching the [Rocqsheet::Cell] forward-declaration tangle.
template <typename T> struct List;
namespace chart_helpers {
void chart_render(int64_t kind, const List<int64_t>& values,
                  const std::string& title, const std::string& xlabel,
                  const std::string& ylabel);
}  // namespace chart_helpers
namespace pdf_helpers {
using PdfTextEntry = std::pair<std::pair<int64_t, int64_t>, std::string>;
using PdfPageEntries = List<PdfTextEntry>;
bool emit_pdf(const List<PdfPageEntries>& pages, const std::string& path,
              int64_t page_w, int64_t page_h);
bool preview_open();
void set_preview_open(bool open);
void print_preview(const List<PdfPageEntries>& pages, int64_t page_w,
                   int64_t page_h);
}  // namespace pdf_helpers

namespace imgui_helpers {

// Process-global handles set by src/main.cpp at startup.
inline GLFWwindow* g_window = nullptr;
inline std::unique_ptr<ImGuiListClipper> g_clipper;
inline bool g_clipper_active = false;

enum class cell_event { None, Selected, DoubleClicked, Extended };

// ----- Frame lifecycle --------------------------------------------------

inline bool should_close() {
  return g_window ? glfwWindowShouldClose(g_window) : true;
}
// cancel a pending close while the save-confirm modal runs,
// or re-request it after the user picks an exit path.
inline void set_should_close(bool v) {
  if (g_window) {
    glfwSetWindowShouldClose(g_window, v ? GLFW_TRUE : GLFW_FALSE);
  }
}
inline void poll_events() { glfwPollEvents(); }

// Run at the start of each frame before the backends start it; the
// display preferences rebuild the font atlas there.
inline void (*g_before_frame)() = nullptr;

// The grid cell under the mouse this frame, reset as each frame starts.
inline bool g_hover_set = false;
inline int64_t g_hover_c = 0;
inline int64_t g_hover_r = 0;

inline void new_frame() {
  g_hover_set = false;
  if (g_before_frame) g_before_frame();
  ImGui_ImplOpenGL3_NewFrame();
  ImGui_ImplGlfw_NewFrame();
  ImGui::NewFrame();
}

inline void render_frame() {
  ImGui::Render();
  int w = 0, h = 0;
  if (g_window) glfwGetFramebufferSize(g_window, &w, &h);
  glViewport(0, 0, w, h);
  glClearColor(0.10f, 0.10f, 0.12f, 1.0f);
  glClear(GL_COLOR_BUFFER_BIT);
  ImGui_ImplOpenGL3_RenderDrawData(ImGui::GetDrawData());
  if (g_window) glfwSwapBuffers(g_window);
}

inline void full_viewport() {
  ImGuiViewport* vp = ImGui::GetMainViewport();
  ImGui::SetNextWindowPos(vp->WorkPos);
  ImGui::SetNextWindowSize(vp->WorkSize);
}

// ----- Window scope -----------------------------------------------------

// next_window_menu_bar() sets a flag observed by the next
// begin_window().  Persists across the call boundary.
inline bool g_next_window_menu_bar = false;

inline void next_window_menu_bar() { g_next_window_menu_bar = true; }

// Pins the next [begin_window] to a bottom strip on the first launch
// so the floating "Charts" panel doesn't cover the upper rows of the
// grid.  Subsequent frames respect any user drag/resize because of
// [ImGuiCond_FirstUseEver].
inline void next_window_initial_pos_size(int64_t x, int64_t y,
                                         int64_t w, int64_t h) {
  ImGui::SetNextWindowPos(
      ImVec2(static_cast<float>(x), static_cast<float>(y)),
      ImGuiCond_FirstUseEver);
  ImGui::SetNextWindowSize(
      ImVec2(static_cast<float>(w), static_cast<float>(h)),
      ImGuiCond_FirstUseEver);
}

inline void begin_window(const std::string& name) {
  ImGuiWindowFlags flags = ImGuiWindowFlags_NoCollapse;
  if (g_next_window_menu_bar) {
    flags |= ImGuiWindowFlags_MenuBar;
    g_next_window_menu_bar = false;
  }
  ImGui::Begin(name.c_str(), nullptr, flags);
}
inline void end_window() { ImGui::End(); }

// ----- Text -------------------------------------------------------------

inline void text(const std::string& s) {
  ImGui::TextUnformatted(s.c_str());
}
inline void text_err(const std::string& s) {
  ImGui::PushStyleColor(ImGuiCol_Text, IM_COL32(220, 80, 80, 255));
  ImGui::TextUnformatted(s.c_str());
  ImGui::PopStyleColor();
}
inline void separator() { ImGui::Separator(); }

// ----- Tables -----------------------------------------------------------

inline bool begin_table(const std::string& id, int64_t cols) {
  static const ImGuiTableFlags flags =
      ImGuiTableFlags_Resizable | ImGuiTableFlags_Borders |
      ImGuiTableFlags_RowBg | ImGuiTableFlags_ScrollX |
      ImGuiTableFlags_ScrollY | ImGuiTableFlags_SizingFixedFit;
  ImVec2 outer = ImGui::GetContentRegionAvail();
  return ImGui::BeginTable(id.c_str(), static_cast<int>(cols), flags, outer);
}
inline void end_table() { ImGui::EndTable(); }

inline void table_setup_freeze(int64_t cols, int64_t rows) {
  ImGui::TableSetupScrollFreeze(static_cast<int>(cols),
                                static_cast<int>(rows));
}
// The ratio of the font in use to the 13 px font that the pixel sizes
// the app passes in were chosen for.
inline float size_scale() { return ImGui::GetFontSize() / 13.0f; }

// The width each table column was last given, by table ID and column.
// ImGui reads a column's initial width only when it creates the table,
// so a column given a new width (a zoom, the Column Width prompt, a
// change of text size, a drag of its border) is resized explicitly.
inline std::unordered_map<uint64_t, float> g_col_width_given;

inline void table_setup_column(const std::string& label, int64_t width) {
  const float w = static_cast<float>(width) * size_scale();
  ImGui::TableSetupColumn(
      label.c_str(),
      ImGuiTableColumnFlags_WidthFixed | ImGuiTableColumnFlags_NoHide, w);
  ImGuiTable* t = ImGui::GetCurrentTable();
  if (t == nullptr || t->IsInitializing) return;
  const int n = t->DeclColumnsCount - 1;
  const uint64_t key =
      (static_cast<uint64_t>(t->ID) << 32) | static_cast<uint32_t>(n);
  const auto it = g_col_width_given.find(key);
  if (it != g_col_width_given.end() && it->second == w) return;
  g_col_width_given[key] = w;
  ImGui::TableSetColumnWidth(n, w);
}
// The table column whose border the user just finished dragging, as
// grid column c (the table's column c + 1, after the row-number
// column), with the width it was dragged to in pixels at the 13 px
// font: (true, (c, w)) on the frame the drag ends, (false, (0, 0))
// otherwise.  Called inside the table after its rows.  The column is
// recorded as given that width, so the width the app then gives it
// takes over, whether it is the dragged one or another.
inline std::pair<bool, std::pair<int64_t, int64_t>> table_column_resized() {
  ImGuiTable* t = ImGui::GetCurrentTable();
  if (t == nullptr || t->ResizedColumn != -1 || t->LastResizedColumn < 1)
    return {false, {0, 0}};
  const int n = t->LastResizedColumn;
  const float w = t->Columns[n].WidthRequest;
  const uint64_t key =
      (static_cast<uint64_t>(t->ID) << 32) | static_cast<uint32_t>(n);
  g_col_width_given[key] = w;
  return {true, {n - 1, static_cast<int64_t>(std::lround(w / size_scale()))}};
}

inline void table_headers_row() { ImGui::TableHeadersRow(); }

// ----- Column filters -----------------------------------------------------
// A header button asks for column [g_filter_pending]'s filter popup;
// the popup opens at the window's level, where [filter_popup] runs,
// and stays on column [g_filter_col] until it closes.

inline int64_t g_filter_pending = -1;
inline int64_t g_filter_col = -1;

inline void table_headers_begin() {
  ImGui::TableNextRow(ImGuiTableRowFlags_Headers);
  ImGui::TableSetColumnIndex(0);
  ImGui::TableHeader("");
}

// The header of grid column [col] in the current table column: its
// label, and at the right a small triangle button for its filter,
// bright when the column is filtered.
inline void table_header_filter(const std::string& label, int64_t col,
                                bool active) {
  ImGui::TableHeader(label.c_str());
  const ImVec2 mn = ImGui::GetItemRectMin();
  const ImVec2 mx = ImGui::GetItemRectMax();
  const float s = std::min(ImGui::GetFontSize() * 0.75f, mx.y - mn.y);
  const ImVec2 at{mx.x - s - 2.0f * size_scale(), mn.y + (mx.y - mn.y - s) / 2};
  ImGui::SetCursorScreenPos(at);
  ImGui::PushID(static_cast<int>(col));
  if (ImGui::InvisibleButton("##filter", ImVec2(s, s))) g_filter_pending = col;
  const bool hovered = ImGui::IsItemHovered();
  ImGui::PopID();
  const ImU32 colour = active ? IM_COL32(255, 200, 60, 255)
                     : hovered ? IM_COL32(230, 230, 230, 255)
                               : IM_COL32(140, 140, 140, 255);
  ImGui::GetWindowDrawList()->AddTriangleFilled(
      {at.x, at.y + s * 0.25f}, {at.x + s, at.y + s * 0.25f},
      {at.x + s / 2, at.y + s * 0.8f}, colour);
}

inline std::pair<bool, int64_t> filter_column() {
  if (g_filter_pending >= 0) return {true, g_filter_pending};
  return {g_filter_col >= 0, g_filter_col < 0 ? 0 : g_filter_col};
}

// The texts of [s], each ended by byte 31.
inline std::vector<std::string> split_unit(const std::string& s) {
  std::vector<std::string> out;
  size_t at = 0;
  for (size_t i = 0; i < s.size(); ++i) {
    if (s[i] != '\x1f') continue;
    out.push_back(s.substr(at, i - at));
    at = i + 1;
  }
  return out;
}

// The filter popup over a column's distinct texts [values], each
// ticked unless [hidden] holds it, both lists with each text ended by
// byte 31.  Returns (true, the unticked texts in that form) on the
// frame Apply is clicked, (true, "") when Clear is, (false, "")
// otherwise.
inline std::pair<bool, std::string> filter_popup(const std::string& values,
                                                 const std::string& hidden) {
  static std::vector<std::string> vals;
  static std::vector<char> shown;
  const char* id = "Column Filter";
  if (g_filter_pending >= 0) {
    g_filter_col = g_filter_pending;
    g_filter_pending = -1;
    vals = split_unit(values);
    const std::vector<std::string> hid = split_unit(hidden);
    shown.assign(vals.size(), 1);
    for (size_t i = 0; i < vals.size(); ++i)
      if (std::find(hid.begin(), hid.end(), vals[i]) != hid.end()) shown[i] = 0;
    ImGui::OpenPopup(id);
  }
  bool applied = false;
  std::string out;
  if (ImGui::BeginPopup(id)) {
    const float k = size_scale();
    ImGui::TextUnformatted("Show the rows whose cell shows:");
    bool all = std::all_of(shown.begin(), shown.end(), [](char c) { return c; });
    if (ImGui::Checkbox("(all)", &all)) std::fill(shown.begin(), shown.end(), all);
    ImGui::BeginChild("values", ImVec2(220.0f * k, 200.0f * k),
                      ImGuiChildFlags_Borders);
    for (size_t i = 0; i < vals.size(); ++i) {
      bool on = shown[i] != 0;
      ImGui::PushID(static_cast<int>(i));
      if (ImGui::Checkbox(vals[i].empty() ? "(empty)" : vals[i].c_str(), &on))
        shown[i] = on;
      ImGui::PopID();
    }
    ImGui::EndChild();
    if (ImGui::Button("Apply")) {
      applied = true;
      for (size_t i = 0; i < vals.size(); ++i) {
        if (shown[i]) continue;
        out += vals[i];
        out += '\x1f';
      }
      ImGui::CloseCurrentPopup();
    }
    ImGui::SameLine();
    if (ImGui::Button("Clear")) {
      applied = true;
      out.clear();
      ImGui::CloseCurrentPopup();
    }
    ImGui::EndPopup();
  } else {
    g_filter_col = -1;
  }
  return {applied, out};
}
inline void table_next_row() { ImGui::TableNextRow(); }
inline void table_set_column_index(int64_t i) {
  ImGui::TableSetColumnIndex(static_cast<int>(i));
}

// ----- Clipper ----------------------------------------------------------
// One [ImGuiListClipper] reused frame-to-frame.  Caller invokes
// [clipper_begin] once, [clipper_step] in a loop, [clipper_end] once.

inline void clipper_begin(int64_t total_rows) {
  g_clipper = std::make_unique<ImGuiListClipper>();
  g_clipper->Begin(static_cast<int>(total_rows));
  g_clipper_active = true;
}
inline bool clipper_step() {
  if (!g_clipper_active) return false;
  bool more = g_clipper->Step();
  if (!more) g_clipper_active = false;
  return more;
}
inline int64_t clipper_get_start() {
  return static_cast<int64_t>(g_clipper->DisplayStart);
}
inline int64_t clipper_get_end() {
  return static_cast<int64_t>(g_clipper->DisplayEnd);
}
inline void clipper_end() {
  if (g_clipper_active) {
    g_clipper->End(); g_clipper.reset();
    g_clipper_active = false;
  }
}

// ----- Cell selectables and inline edit ---------------------------------

// The grid's pointer state.  A press on a cell selects it, or with
// Shift held extends the selection to it; while the left button stays
// down after a press on a cell, each cell the pointer moves onto
// extends the selection.
inline bool g_cell_drag = false;
inline int64_t g_drag_c = -1;
inline int64_t g_drag_r = -1;

// The rectangle of the grid cell drawn last, whether the mouse was over
// it, and where its text went and in which colour.
inline ImVec2 g_last_cell_min{0, 0};
inline ImVec2 g_last_cell_max{0, 0};
inline bool g_last_cell_hovered = false;
inline ImVec2 g_last_text_min{0, 0};
inline ImVec2 g_last_text_max{0, 0};
inline ImU32 g_last_text_col = 0;

// The background of the grid cell being drawn, filled with 0xRRGGBB.
inline void cell_fill(int64_t rgb) {
  const uint32_t v = static_cast<uint32_t>(rgb);
  ImGui::TableSetBgColor(ImGuiTableBgTarget_CellBg,
                         IM_COL32((v >> 16) & 0xFF, (v >> 8) & 0xFF, v & 0xFF, 255));
}

// A small red triangle in the top-right corner of the grid cell drawn
// last: the mark of a cell with comments.
inline void comment_mark() {
  const float s = 6.0f * size_scale();
  const ImVec2 tr{g_last_cell_max.x, g_last_cell_min.y};
  ImGui::GetWindowDrawList()->AddTriangleFilled(
      {tr.x - s, tr.y}, tr, {tr.x, tr.y + s}, IM_COL32(220, 60, 60, 255));
}

// The fill handle: a small square at the bottom-right corner of the
// grid cell drawn last.  Pressing it starts a fill drag, which ends
// when the button comes up; [fill_drop] reports the cell it ends on.
inline bool g_fill_drag = false;

inline void fill_handle() {
  const float s = 6.0f * size_scale();
  const ImVec2 br = g_last_cell_max;
  const ImVec2 at{br.x - s, br.y - s};
  ImGui::SetCursorScreenPos(at);
  ImGui::InvisibleButton("##fill", ImVec2(s, s));
  if (ImGui::IsItemActivated()) g_fill_drag = true;
  if (ImGui::IsItemHovered() || g_fill_drag)
    ImGui::SetMouseCursor(ImGuiMouseCursor_ResizeAll);
  ImGui::GetWindowDrawList()->AddRectFilled(at, br,
                                            ImGui::GetColorU32(ImGuiCol_Text));
}

inline std::pair<bool, std::pair<int64_t, int64_t>> fill_drop() {
  if (!g_fill_drag || ImGui::IsMouseDown(ImGuiMouseButton_Left))
    return {false, {0, 0}};
  g_fill_drag = false;
  return {g_hover_set, {g_hover_c, g_hover_r}};
}

// The name of the user running the program, from the environment.
inline std::string user_name() {
  for (const char* var : {"USER", "LOGNAME", "USERNAME"}) {
    const char* v = std::getenv(var);
    if (v != nullptr && *v != '\0') return v;
  }
  return "user";
}

inline int64_t time_now() { return static_cast<int64_t>(std::time(nullptr)); }

inline std::pair<bool, std::pair<int64_t, int64_t>> hovered_cell() {
  return {g_hover_set, {g_hover_c, g_hover_r}};
}

inline void tooltip(const std::string& text) {
  ImGui::SetTooltip("%s", text.c_str());
}

// The grid cell right-clicked this frame, taken by [cell_context].
inline bool g_context_set = false;
inline int64_t g_context_c = 0;
inline int64_t g_context_r = 0;

inline std::pair<bool, std::pair<int64_t, int64_t>> cell_context() {
  const bool set = g_context_set;
  g_context_set = false;
  return {set, {g_context_c, g_context_r}};
}

// The event of the cell whose Selectable was just submitted, given
// whether that Selectable reported a click.
inline cell_event cell_interaction(int64_t c, int64_t r, bool clicked) {
  const ImGuiIO& io = ImGui::GetIO();
  g_last_cell_hovered = ImGui::IsItemHovered();
  if (ImGui::IsItemHovered(ImGuiHoveredFlags_AllowWhenBlockedByActiveItem)) {
    g_hover_set = true;
    g_hover_c = c;
    g_hover_r = r;
  }
  if (ImGui::IsItemClicked(ImGuiMouseButton_Right)) {
    g_context_set = true;
    g_context_c = c;
    g_context_r = r;
  }
  if (!ImGui::IsMouseDown(ImGuiMouseButton_Left)) g_cell_drag = false;
  const bool dbl =
      clicked && ImGui::IsMouseDoubleClicked(ImGuiMouseButton_Left);
  if (dbl || ImGui::IsItemActivated()) {
    g_cell_drag = true;
    g_drag_c = c;
    g_drag_r = r;
    if (dbl) return cell_event::DoubleClicked;
    return io.KeyShift ? cell_event::Extended : cell_event::Selected;
  }
  if (g_cell_drag && (c != g_drag_c || r != g_drag_r) &&
      ImGui::IsItemHovered(ImGuiHoveredFlags_AllowWhenBlockedByActiveItem)) {
    g_drag_c = c;
    g_drag_r = r;
    return cell_event::Extended;
  }
  return cell_event::None;
}

// One per-cell widget call: hidden Selectable for hit-testing plus
// an overlay text rendering of the cell's display value.  Unique ID
// is established via PushID on the cell coordinates.
inline cell_event selectable_cell(int64_t c, int64_t r, bool selected,
                                  bool is_error, const std::string& display) {
  ImGui::PushID(static_cast<int>(c));
  ImGui::PushID(static_cast<int>(r));
  ImGuiSelectableFlags f = ImGuiSelectableFlags_AllowDoubleClick |
                           ImGuiSelectableFlags_AllowOverlap;
  ImVec2 size = {ImGui::GetContentRegionAvail().x,
                 ImGui::GetTextLineHeightWithSpacing()};
  ImVec2 start = ImGui::GetCursorScreenPos();
  bool clicked = ImGui::Selectable("##cell", selected, f, size);
  g_last_cell_min = ImGui::GetItemRectMin();
  g_last_cell_max = ImGui::GetItemRectMax();
  const cell_event ev = cell_interaction(c, r, clicked);
  g_last_text_min = g_last_text_max = start;
  if (!display.empty()) {
    ImGui::SetCursorScreenPos(start);
    if (is_error)
      ImGui::PushStyleColor(ImGuiCol_Text, IM_COL32(220, 80, 80, 255));
    g_last_text_col = ImGui::GetColorU32(ImGuiCol_Text);
    ImGui::TextUnformatted(display.c_str());
    g_last_text_min = ImGui::GetItemRectMin();
    g_last_text_max = ImGui::GetItemRectMax();
    if (is_error) ImGui::PopStyleColor();
  }
  ImGui::PopID();
  ImGui::PopID();
  return ev;
}

// Same as [selectable_cell] but applies the per-cell formatting:
// bold (FontStyle is approximated by colour boost since ImGui needs a
// preloaded bold font asset), packed RGB foreground colour
// (0xRRGGBB), border, and horizontal alignment (0=left, 1=center,
// 2=right).  When all attributes are at the defaults the rendering
// is byte-identical to [selectable_cell].
inline cell_event selectable_cell_formatted(
    int64_t c, int64_t r, bool selected, bool is_error,
    const std::string& display,
    bool bold, int64_t color_rgb, bool border, int64_t align) {
  ImGui::PushID(static_cast<int>(c));
  ImGui::PushID(static_cast<int>(r));
  ImGuiSelectableFlags f = ImGuiSelectableFlags_AllowDoubleClick |
                           ImGuiSelectableFlags_AllowOverlap;
  ImVec2 size = {ImGui::GetContentRegionAvail().x,
                 ImGui::GetTextLineHeightWithSpacing()};
  ImVec2 start = ImGui::GetCursorScreenPos();
  bool clicked = ImGui::Selectable("##cell_fmt", selected, f, size);
  g_last_cell_min = ImGui::GetItemRectMin();
  g_last_cell_max = ImGui::GetItemRectMax();
  const cell_event ev = cell_interaction(c, r, clicked);
  g_last_text_min = g_last_text_max = start;
  if (border) {
    ImVec2 a = start;
    ImVec2 b{start.x + size.x, start.y + size.y};
    ImGui::GetWindowDrawList()->AddRect(
        a, b, IM_COL32(180, 180, 180, 220), 0.0f, 0, 1.0f);
  }
  if (!display.empty()) {
    float text_w = ImGui::CalcTextSize(display.c_str()).x;
    float dx = 0.0f;
    if (align == 1) dx = (size.x - text_w) * 0.5f;
    else if (align == 2) dx = size.x - text_w - 2.0f;
    if (dx < 0.0f) dx = 0.0f;
    ImGui::SetCursorScreenPos({start.x + dx, start.y});
    ImU32 col;
    if (is_error) {
      col = IM_COL32(220, 80, 80, 255);
    } else if (color_rgb == 0) {
      col = ImGui::GetColorU32(ImGuiCol_Text);
    } else {
      uint32_t v = static_cast<uint32_t>(color_rgb);
      col = IM_COL32((v >> 16) & 0xFF, (v >> 8) & 0xFF, v & 0xFF, 255);
    }
    ImGui::PushStyleColor(ImGuiCol_Text, col);
    if (bold) {
      ImVec2 p = ImGui::GetCursorScreenPos();
      ImGui::GetWindowDrawList()->AddText({p.x + 1.0f, p.y},
                                          col, display.c_str());
    }
    ImGui::TextUnformatted(display.c_str());
    g_last_text_min = ImGui::GetItemRectMin();
    g_last_text_max = ImGui::GetItemRectMax();
    g_last_text_col = col;
    ImGui::PopStyleColor();
  }
  ImGui::PopID();
  ImGui::PopID();
  return ev;
}

// ----- Links ------------------------------------------------------------

// Whether [url] is one a link may open: http://, https:// or mailto:,
// in either case, then at least one more byte, and no space, control
// character, DEL or angle bracket anywhere.  The kernel's [url_ok] is
// the same test.
inline bool url_openable(const std::string& url) {
  auto starts = [&](const char* p) {
    const size_t n = std::strlen(p);
    if (url.size() < n) return false;
    for (size_t i = 0; i < n; ++i)
      if (std::tolower(static_cast<unsigned char>(url[i])) != p[i])
        return false;
    return true;
  };
  size_t k = 0;
  if (starts("https://")) k = 8;
  else if (starts("http://")) k = 7;
  else if (starts("mailto:")) k = 7;
  if (k == 0 || url.size() <= k) return false;
  for (const char ch : url) {
    const unsigned char b = static_cast<unsigned char>(ch);
    if (b <= 32 || b == 127 || b == '<' || b == '>') return false;
  }
  return true;
}

// When set, takes the place of the system's opener: it is given the
// URL and says whether it took it.  The tests set it.
inline bool (*g_open_url_hook)(const std::string&) = nullptr;

// The program [name] in the first absolute directory of PATH that holds
// it as an executable, or "" when none does.
inline std::string find_program(const char* name) {
  const char* path = std::getenv("PATH");
  if (path == nullptr) return "";
  const std::string dirs(path);
  size_t start = 0;
  while (start <= dirs.size()) {
    size_t end = dirs.find(':', start);
    if (end == std::string::npos) end = dirs.size();
    const std::string dir = dirs.substr(start, end - start);
    if (!dir.empty() && dir[0] == '/') {
      const std::string full = dir + "/" + name;
      if (::access(full.c_str(), X_OK) == 0) return full;
    }
    start = end + 1;
  }
  return "";
}

// Hand [url] to xdg-open (open on macOS) when [url_openable] allows it.
// The opener gets the URL as its one argument, with no shell between,
// and runs in a session of its own with only the standard streams open;
// an intermediate child exits at once, so the opener is adopted by init
// and leaves no zombie.  True when the opener was started.
inline bool open_url(const std::string& url) {
  if (!url_openable(url)) return false;
  if (g_open_url_hook != nullptr) return g_open_url_hook(url);
#ifdef __APPLE__
  const std::string opener = find_program("open");
#else
  const std::string opener = find_program("xdg-open");
#endif
  if (opener.empty()) return false;
  const pid_t pid = ::fork();
  if (pid < 0) return false;
  if (pid == 0) {
    const pid_t grandchild = ::fork();
    if (grandchild == 0) {
      ::setsid();
      const long top = ::sysconf(_SC_OPEN_MAX);
      const long limit = (top > 0 && top < 65536) ? top : 65536;
      for (long fd = 3; fd < limit; ++fd) ::close(static_cast<int>(fd));
      ::execl(opener.c_str(), opener.c_str(), url.c_str(),
              static_cast<char*>(nullptr));
      ::_exit(127);
    }
    ::_exit(grandchild < 0 ? 1 : 0);
  }
  int status = 0;
  while (::waitpid(pid, &status, 0) < 0) {
    if (errno != EINTR) return false;
  }
  return WIFEXITED(status) && WEXITSTATUS(status) == 0;
}

// A link in the grid cell drawn last: its text underlined in the text's
// colour, as far as the cell shows it, and the pointer a hand while Ctrl
// is held over the cell.  True on the frame the cell is Ctrl+clicked.
inline bool cell_link() {
  const float x1 = std::min(g_last_text_max.x, g_last_cell_max.x);
  if (x1 > g_last_text_min.x) {
    const float y = g_last_text_max.y - 1.0f;
    ImGui::GetWindowDrawList()->AddLine({g_last_text_min.x, y}, {x1, y},
                                        g_last_text_col, 1.0f);
  }
  if (!g_last_cell_hovered || !ImGui::GetIO().KeyCtrl) return false;
  ImGui::SetMouseCursor(ImGuiMouseCursor_Hand);
  return ImGui::IsMouseClicked(ImGuiMouseButton_Left);
}

// Returns (current buffer contents after this frame, true iff Enter
// was pressed this frame).  When Enter is pressed the kernel-side
// driver should commit; otherwise it just stores the current buffer.
inline std::pair<std::string, bool> input_text(const std::string& id,
                                               const std::string& cur) {
  static thread_local std::string buf;
  buf = cur;
  buf.resize(buf.size() + 256);  // headroom for typing
  bool enter = ImGui::InputText(id.c_str(), buf.data(),
                                buf.size() + 1,
                                ImGuiInputTextFlags_EnterReturnsTrue);
  std::string out(buf.c_str());  // strip trailing zeros
  return {std::move(out), enter};
}

// ----- Formula bar ------------------------------------------------------
// The formula bar's text field remembers where its cursor was and in
// which text, and takes the keyboard, with its cursor where the app
// asks, after a [fbar_focus].  It records the name being typed before
// the cursor, and while it has the keyboard it shows the app's
// suggestions for that name below it: Up and Down highlight one, and
// Tab replaces the name with the highlighted function's opening call.

inline std::string g_fbar_cursor_text;
inline int64_t g_fbar_cursor = 0;
inline int64_t g_fbar_focus_at = -1;
inline std::string g_fbar_word;
inline std::vector<std::string> g_fbar_suggestions;
inline int g_fbar_pick = 0;

// The name being typed before byte [pos] of the formula [s]: the
// letters and underscores just before it, unless they follow a digit,
// as an exponent does.  Empty when [s] is not a formula.
inline std::string word_before(const char* s, int len, int pos) {
  if (len == 0 || s[0] != '=') return "";
  int b = pos;
  while (b > 0 && (std::isalpha(static_cast<unsigned char>(s[b - 1])) ||
                   s[b - 1] == '_'))
    --b;
  if (b > 0 && std::isdigit(static_cast<unsigned char>(s[b - 1]))) return "";
  return std::string(s + b, static_cast<size_t>(pos - b));
}

inline int fbar_callback(ImGuiInputTextCallbackData* d) {
  const int n = static_cast<int>(g_fbar_suggestions.size());
  if (d->EventFlag == ImGuiInputTextFlags_CallbackCompletion && n > 0) {
    const std::string& s =
        g_fbar_suggestions[static_cast<size_t>(std::clamp(g_fbar_pick, 0, n - 1))];
    const std::string call = s.substr(0, s.find('(') + 1);
    const int w = static_cast<int>(
        word_before(d->Buf, d->BufTextLen, d->CursorPos).size());
    d->DeleteChars(d->CursorPos - w, w);
    d->InsertChars(d->CursorPos, call.c_str());
  } else if (d->EventFlag == ImGuiInputTextFlags_CallbackHistory && n > 0) {
    g_fbar_pick += d->EventKey == ImGuiKey_UpArrow ? -1 : 1;
    g_fbar_pick = std::clamp(g_fbar_pick, 0, n - 1);
  }
  if (g_fbar_focus_at >= 0) {
    const int p = static_cast<int>(
        std::min<int64_t>(g_fbar_focus_at, d->BufTextLen));
    d->CursorPos = d->SelectionStart = d->SelectionEnd = p;
    g_fbar_focus_at = -1;
  }
  g_fbar_cursor = d->CursorPos;
  g_fbar_cursor_text.assign(d->Buf, static_cast<size_t>(d->BufTextLen));
  std::string word = word_before(d->Buf, d->BufTextLen, d->CursorPos);
  if (word != g_fbar_word) g_fbar_pick = 0;
  g_fbar_word = std::move(word);
  return 0;
}

// The formula bar with [suggestions], the calls offered for the name
// being typed, one per line: (the text after this frame, whether
// Enter was pressed this frame).
inline std::pair<std::string, bool> fbar_input(const std::string& cur,
                                               const std::string& suggestions) {
  static std::string buf;
  g_fbar_suggestions.clear();
  for (size_t at = 0; at < suggestions.size();) {
    size_t end = suggestions.find('\n', at);
    if (end == std::string::npos) end = suggestions.size();
    if (end > at) g_fbar_suggestions.push_back(suggestions.substr(at, end - at));
    at = end + 1;
  }
  buf = cur;
  buf.resize(buf.size() + 256);  // headroom for typing
  if (g_fbar_focus_at >= 0) ImGui::SetKeyboardFocusHere();
  ImGuiInputTextFlags flags =
      ImGuiInputTextFlags_EnterReturnsTrue | ImGuiInputTextFlags_CallbackAlways;
  if (!g_fbar_suggestions.empty())
    flags |= ImGuiInputTextFlags_CallbackCompletion |
             ImGuiInputTextFlags_CallbackHistory;
  const bool enter = ImGui::InputText("##fbar", buf.data(), buf.size() + 1,
                                      flags, fbar_callback);
  if (!ImGui::IsItemActive()) g_fbar_word.clear();
  if (ImGui::IsItemActive() && !g_fbar_suggestions.empty()) {
    ImGui::SetNextWindowPos(
        ImVec2(ImGui::GetItemRectMin().x, ImGui::GetItemRectMax().y));
    ImGui::BeginTooltip();
    const int n = static_cast<int>(g_fbar_suggestions.size());
    for (int i = 0; i < n; ++i)
      ImGui::Selectable(g_fbar_suggestions[static_cast<size_t>(i)].c_str(),
                        i == std::clamp(g_fbar_pick, 0, n - 1));
    ImGui::TextDisabled("Tab inserts; Up and Down choose");
    ImGui::EndTooltip();
  }
  return {std::string(buf.c_str()), enter};
}

// The name being typed before the formula bar's cursor, as of the
// last frame the formula bar had the keyboard; empty when it does not
// have it.
inline std::string fbar_word() { return g_fbar_word; }

// The formula bar's cursor in [text]: where it last was, when that was
// in this text, else the end of the text.
inline int64_t fbar_cursor(const std::string& text) {
  if (text == g_fbar_cursor_text) return g_fbar_cursor;
  return static_cast<int64_t>(text.size());
}

inline void fbar_focus(int64_t pos) { g_fbar_focus_at = pos; }

// ----- Tab bar ----------------------------------------------------------
// Forward declared here; the body lives in src/tab_bar_helpers.cpp
// where the full [List<std::string>] template body is visible.
// (selected tab, (right-clicked, its tab)), (moved, (from, to)).
using TabBarResult = std::pair<std::pair<int64_t, std::pair<bool, int64_t>>,
                               std::pair<bool, std::pair<int64_t, int64_t>>>;
TabBarResult tab_bar_select(const std::string& id,
                            const List<std::string>& names, int64_t current);

// The one move that takes the places 0..n-1 to [order], which gives
// the original place of the tab shown at each place: (true, (from,
// to)) when the tab from [from] now shows at [to] with the tabs
// between shifted over one place, (false, (0, 0)) when no tab moved or
// the order is not one move.
std::pair<bool, std::pair<int64_t, int64_t>> single_move(
    const std::vector<int64_t>& order);

// ----- Menu bar ---------------------------------------------------------

inline bool begin_menu_bar() { return ImGui::BeginMenuBar(); }
inline void end_menu_bar() { ImGui::EndMenuBar(); }
inline bool begin_menu(const std::string& label) {
  return ImGui::BeginMenu(label.c_str());
}
inline void end_menu() { ImGui::EndMenu(); }
inline bool menu_item(const std::string& label, bool enabled) {
  return ImGui::MenuItem(label.c_str(), nullptr, false, enabled);
}

// ----- Layout -----------------------------------------------------------

inline void same_line() { ImGui::SameLine(); }

// ----- File I/O ---------------------------------------------------------

inline std::pair<std::string, bool> file_read(const std::string& path) {
  std::ifstream f(path);
  if (!f) return {std::string{}, false};
  std::ostringstream ss;
  ss << f.rdbuf();
  return {ss.str(), true};
}

inline bool file_write(const std::string& path, const std::string& content) {
  std::ofstream f(path);
  if (!f) return false;
  f << content;
  return f.good();
}

// Rotate up to three numbered backups before writing a new save:
// <path>.bak.3 is deleted, <path>.bak.2 -> .bak.3, .bak.1 -> .bak.2,
// then <path> -> <path>.bak.1.  Missing files are silently skipped.
inline void rotate_bak(const std::string& path) {
  std::string b3 = path + ".bak.3";
  std::string b2 = path + ".bak.2";
  std::string b1 = path + ".bak.1";
  std::remove(b3.c_str());
  std::rename(b2.c_str(), b3.c_str());
  std::rename(b1.c_str(), b2.c_str());
  std::rename(path.c_str(), b1.c_str());
}

// Atomic save: write to <path>.tmp, fsync, rotate .bak.{1,2,3},
// rename <path>.tmp to <path>.  A crash between the open and the
// rename leaves the previous save intact.
inline bool file_save_atomic(const std::string& path,
                             const std::string& content) {
  std::string tmp_path = path + ".tmp";
  {
    std::ofstream f(tmp_path);
    if (!f) return false;
    f << content;
    if (!f.good()) return false;
  }
  // Best-effort fsync so the bytes are durable before we rename.
  int fd = ::open(tmp_path.c_str(), O_RDONLY);
  if (fd >= 0) {
    ::fsync(fd);
    ::close(fd);
  }
  rotate_bak(path);
  if (std::rename(tmp_path.c_str(), path.c_str()) != 0) {
    std::remove(tmp_path.c_str());
    return false;
  }
  return true;
}

// Document locks.  A document is locked through an advisory write lock
// on the side file <document>.lock, so locking never creates the
// document and saving, which renames the document into place, leaves
// the lock where it is.  Locks are keyed by the canonical path, so two
// spellings of one file share a lock, and held until [file_unlock] or
// process exit.
inline std::unordered_map<std::string, int>& lock_table() {
  static std::unordered_map<std::string, int> table;
  return table;
}

inline std::string lock_key(const std::string& path) {
  std::error_code ec;
  const std::filesystem::path abs = std::filesystem::absolute(path, ec);
  if (ec) return path;
  const std::filesystem::path canon = std::filesystem::weakly_canonical(abs, ec);
  return ec ? abs.string() : canon.string();
}

// True when this process holds the lock on [path], already or now;
// false when another process holds it.  When the side file cannot be
// created (a read-only directory, say) there is nothing to lock, and
// the call returns true.
inline bool file_lock(const std::string& path) {
  auto& table = lock_table();
  const std::string key = lock_key(path);
  if (table.count(key)) return true;
  const std::string side = key + ".lock";
  int fd = ::open(side.c_str(), O_RDWR | O_CREAT, 0644);
  if (fd < 0) return true;
  struct flock fl{};
  fl.l_type   = F_WRLCK;
  fl.l_whence = SEEK_SET;
  fl.l_start  = 0;
  fl.l_len    = 0;
  if (::fcntl(fd, F_SETLK, &fl) != 0) {
    ::close(fd);
    return false;
  }
  table.emplace(key, fd);
  return true;
}

inline void file_unlock(const std::string& path) {
  auto& table = lock_table();
  auto it = table.find(lock_key(path));
  if (it == table.end()) return;
  ::close(it->second);
  table.erase(it);
}

// ----- Status bar cache -------------------------------------------------
// The status bar's sheet aggregate for one sheet revision.

inline bool g_status_set = false;
inline int64_t g_status_rev = 0;
inline std::string g_status_text;

inline std::pair<bool, std::string> status_lookup(int64_t rev) {
  if (g_status_set && g_status_rev == rev) return {true, g_status_text};
  return {false, std::string{}};
}

inline void status_store(int64_t rev, const std::string& text) {
  g_status_set = true;
  g_status_rev = rev;
  g_status_text = text;
}

// ----- Clipboard --------------------------------------------------------
//
// OS clipboard interop: the GLFW ImGui backend's default
// clipboard handlers are `glfwGetClipboardString` / `glfwSetClipboardString`
// which sit directly on top of the OS clipboard (X11 selection / Wayland
// data device / macOS pasteboard / Win32 OpenClipboard).  So
// `do_copy` and `do_paste` already cross process boundaries — pasting
// into another application picks the cell text up, and pasting from
// another application drops its text into the formula bar.
//
// What's NOT yet done is the TSV-format half: when the
// selection is a multi-cell range, `do_copy` should emit tab-separated
// values so a paste into Excel / Numbers / LibreOffice unpacks into a
// matching range.  That work depends on range selection (replace `ls_selected`
// with a (TL, BR) range) and is deferred here.

inline std::string clipboard_get() {
  const char* s = ImGui::GetClipboardText();
  return s ? std::string(s) : std::string{};
}
inline void clipboard_set(const std::string& s) {
  ImGui::SetClipboardText(s.c_str());
}

// ----- Keyboard shortcuts -----------------------------------------------

// True while a text field (the formula bar or a prompt's field) has the
// keyboard or a modal prompt is open, so key presses belong there and
// not to the grid.
inline bool want_text_input() {
  return ImGui::GetIO().WantTextInput ||
         ImGui::IsPopupOpen("", ImGuiPopupFlags_AnyPopupId |
                                    ImGuiPopupFlags_AnyPopupLevel);
}

// The key of a one-character shortcut name: a letter, a digit, '`',
// '=', '-' or a space.
inline ImGuiKey shortcut_key(const std::string& k) {
  if (k.size() != 1) return ImGuiKey_None;
  char c = k[0];
  if (c >= 'a' && c <= 'z') c = static_cast<char>(c - 32);
  if (c >= 'A' && c <= 'Z') return static_cast<ImGuiKey>(ImGuiKey_A + (c - 'A'));
  if (c >= '0' && c <= '9') return static_cast<ImGuiKey>(ImGuiKey_0 + (c - '0'));
  if (c == '`') return ImGuiKey_GraveAccent;
  if (c == '=') return ImGuiKey_Equal;
  if (c == '-') return ImGuiKey_Minus;
  if (c == ' ') return ImGuiKey_Space;
  return ImGuiKey_None;
}

// The keypad key that stands for the same zoom shortcut.
inline ImGuiKey keypad_twin(ImGuiKey key) {
  switch (key) {
    case ImGuiKey_Equal: return ImGuiKey_KeypadAdd;
    case ImGuiKey_Minus: return ImGuiKey_KeypadSubtract;
    case ImGuiKey_0:     return ImGuiKey_Keypad0;
    default:             return ImGuiKey_None;
  }
}

inline bool shortcut_pressed(const std::string& k) {
  const ImGuiKey key = shortcut_key(k);
  if (key == ImGuiKey_None) return false;
  if (ImGui::IsKeyPressed(key)) return true;
  const ImGuiKey twin = keypad_twin(key);
  return twin != ImGuiKey_None && ImGui::IsKeyPressed(twin);
}

// Ctrl+<k> pressed this frame, with neither Shift nor Alt held.
inline bool ctrl_key_pressed(const std::string& k) {
  const ImGuiIO& io = ImGui::GetIO();
  if (!io.KeyCtrl || io.KeyShift || io.KeyAlt) return false;
  return shortcut_pressed(k);
}

// Ctrl+Shift+<k> pressed this frame, without Alt.
inline bool ctrl_shift_key_pressed(const std::string& k) {
  const ImGuiIO& io = ImGui::GetIO();
  if (!io.KeyCtrl || !io.KeyShift || io.KeyAlt) return false;
  return shortcut_pressed(k);
}

inline ImGuiKey named_key(const std::string& k) {
  if (k == "Up")        return ImGuiKey_UpArrow;
  if (k == "Down")      return ImGuiKey_DownArrow;
  if (k == "Left")      return ImGuiKey_LeftArrow;
  if (k == "Right")     return ImGuiKey_RightArrow;
  if (k == "Tab")       return ImGuiKey_Tab;
  if (k == "Home")      return ImGuiKey_Home;
  if (k == "End")       return ImGuiKey_End;
  if (k == "PageUp")    return ImGuiKey_PageUp;
  if (k == "PageDown")  return ImGuiKey_PageDown;
  if (k == "Delete")    return ImGuiKey_Delete;
  if (k == "Enter")     return ImGuiKey_Enter;
  if (k == "Space")     return ImGuiKey_Space;
  if (k == "F2")        return ImGuiKey_F2;
  if (k == "F3")        return ImGuiKey_F3;
  return ImGuiKey_None;
}

// A press of the named key with no Ctrl, Shift, Alt or Super held, so
// that Ctrl+arrow, Shift+arrow and the like reach only their own
// handlers.
inline bool key_pressed(const std::string& k) {
  const ImGuiIO& io = ImGui::GetIO();
  if (io.KeyCtrl || io.KeyShift || io.KeyAlt || io.KeySuper) return false;
  const ImGuiKey key = named_key(k);
  return key != ImGuiKey_None && ImGui::IsKeyPressed(key);
}

// A press of the named key with Shift held and no Ctrl, Alt or Super:
// the selection-extending keys.
inline bool shift_key_pressed(const std::string& k) {
  const ImGuiIO& io = ImGui::GetIO();
  if (!io.KeyShift || io.KeyCtrl || io.KeyAlt || io.KeySuper) return false;
  const ImGuiKey key = named_key(k);
  return key != ImGuiKey_None && ImGui::IsKeyPressed(key);
}

// ----- Clipboard origin -------------------------------------------------
// The text of the app's last copy and the cell it was copied from, so
// that pasting that text moves its formulas as a copy does.

inline std::string g_clip_text;
inline int64_t g_clip_col = 0;
inline int64_t g_clip_row = 0;
inline bool g_clip_set = false;

inline void clip_origin_set(const std::string& t, int64_t c, int64_t r) {
  g_clip_text = t;
  g_clip_col = c;
  g_clip_row = r;
  g_clip_set = true;
}

inline std::pair<bool, std::pair<int64_t, int64_t>> clip_origin(
    const std::string& t) {
  if (g_clip_set && t == g_clip_text) return {true, {g_clip_col, g_clip_row}};
  return {false, {0, 0}};
}

// A press of the named arrow key with Ctrl held and neither Shift nor
// Alt: the jump to the next non-empty cell.
inline bool ctrl_arrow_pressed(const std::string& k) {
  const ImGuiIO& io = ImGui::GetIO();
  if (!io.KeyCtrl || io.KeyShift || io.KeyAlt) return false;
  const ImGuiKey key = named_key(k);
  return key != ImGuiKey_None && ImGui::IsKeyPressed(key);
}

// ----- Formula bar reference label -------------------------------------
// Displays a small read-only label widget for the current selected
// cell ref (e.g. "A1") in the formula bar.

inline void fbar_ref_label(const std::string& s) {
  ImGui::SetNextItemWidth(80.0f * size_scale());
  std::string buf = s;
  buf.resize(buf.size() + 16);
  ImGui::InputText("##ref", buf.data(), buf.size() + 1,
                   ImGuiInputTextFlags_ReadOnly);
}

}  // namespace imgui_helpers

#endif  // INCLUDED_IMGUI_HELPERS
