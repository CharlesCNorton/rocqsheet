// Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License.

#include "pdf_helpers.h"
#include "rocqsheet.h"
#include "list_helpers.h"
#include "prefs_helpers.h"

#include <imgui.h>

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

namespace pdf_helpers {

namespace {

constexpr double FONT_SIZE = 9.0;

std::string pdf_escape(const std::string& s) {
  std::string out;
  out.reserve(s.size() + 4);
  for (char c : s) {
    if (c == '\\' || c == '(' || c == ')') {
      out.push_back('\\');
      out.push_back(c);
    } else if (static_cast<unsigned char>(c) >= 32 &&
               static_cast<unsigned char>(c) < 127) {
      out.push_back(c);
    }
  }
  return out;
}

std::string build_content_stream(const PdfPageEntries& page) {
  std::vector<PdfTextEntry> entries;
  list_helpers::list_to_vec(page, entries);
  std::ostringstream s;
  s << "BT\n/F1 " << FONT_SIZE << " Tf\n";
  double last_x = 0.0;
  double last_y = 0.0;
  bool first = true;
  for (const auto& e : entries) {
    int64_t x = e.first.first;
    int64_t y = e.first.second;
    const std::string& text = e.second;
    if (text.empty()) continue;
    double dx = static_cast<double>(x) - (first ? 0.0 : last_x);
    double dy = static_cast<double>(y) - (first ? 0.0 : last_y);
    s << dx << " " << dy << " Td\n("
      << pdf_escape(text) << ") Tj\n";
    last_x = static_cast<double>(x);
    last_y = static_cast<double>(y);
    first = false;
  }
  s << "ET\n";
  return s.str();
}

}  // namespace

bool emit_pdf(const List<PdfPageEntries>& pages_list, const std::string& path,
              int64_t page_w, int64_t page_h) {
  std::vector<PdfPageEntries> pages;
  list_helpers::list_to_vec(pages_list, pages);
  if (pages.empty()) return false;

  std::ofstream f(path, std::ios::binary);
  if (!f) return false;

  std::vector<std::string> content_streams;
  for (const auto& p : pages)
    content_streams.push_back(build_content_stream(p));

  std::vector<std::streampos> offsets;
  auto record = [&]() { offsets.push_back(f.tellp()); };

  f << "%PDF-1.4\n%\xE2\xE3\xCF\xD3\n";

  record();
  f << "1 0 obj\n<< /Type /Catalog /Pages 2 0 R >>\nendobj\n";

  record();
  f << "2 0 obj\n<< /Type /Pages /Kids [";
  for (size_t i = 0; i < pages.size(); ++i)
    f << (4 + 2 * i) << " 0 R ";
  f << "] /Count " << pages.size() << " >>\nendobj\n";

  record();
  f << "3 0 obj\n<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica "
       "/Encoding /WinAnsiEncoding >>\nendobj\n";

  for (size_t i = 0; i < pages.size(); ++i) {
    record();
    f << (4 + 2 * i)
      << " 0 obj\n<< /Type /Page /Parent 2 0 R /MediaBox [0 0 "
      << page_w << " " << page_h
      << "] /Resources << /Font << /F1 3 0 R >> >> /Contents "
      << (5 + 2 * i) << " 0 R >>\nendobj\n";

    record();
    const std::string& cs = content_streams[i];
    f << (5 + 2 * i) << " 0 obj\n<< /Length " << cs.size()
      << " >>\nstream\n" << cs << "endstream\nendobj\n";
  }

  std::streampos xref_offset = f.tellp();
  size_t total_objects = 3 + 2 * pages.size();
  f << "xref\n0 " << (total_objects + 1) << "\n";
  f << "0000000000 65535 f \n";
  for (auto off : offsets) {
    char buf[24];
    std::snprintf(buf, sizeof(buf), "%010lld 00000 n \n",
                  static_cast<long long>(off));
    f << buf;
  }

  f << "trailer\n<< /Size " << (total_objects + 1)
    << " /Root 1 0 R >>\nstartxref\n"
    << static_cast<long long>(xref_offset) << "\n%%EOF\n";

  return f.good();
}

namespace {
bool g_preview_open = false;
int g_preview_page = 0;
}  // namespace

bool preview_open() { return g_preview_open; }

void set_preview_open(bool open) {
  g_preview_open = open;
  if (open) g_preview_page = 0;
}

void print_preview(const List<PdfPageEntries>& pages_list, int64_t page_w,
                   int64_t page_h) {
  if (!g_preview_open) return;
  std::vector<PdfPageEntries> pages;
  list_helpers::list_to_vec(pages_list, pages);
  const float k = ImGui::GetFontSize() / 13.0f;
  ImGui::SetNextWindowSize(ImVec2(520.0f * k, 640.0f * k),
                           ImGuiCond_FirstUseEver);
  if (!ImGui::Begin("Print Preview", &g_preview_open)) {
    ImGui::End();
    return;
  }
  static const char* const papers[] = {"US Letter", "A4", "US Legal"};
  int paper = static_cast<int>(prefs_helpers::pref("paper"));
  ImGui::SetNextItemWidth(140.0f * k);
  if (ImGui::Combo("Paper", &paper, papers, 3))
    prefs_helpers::set_pref("paper", paper);
  const int count = std::max<int>(1, static_cast<int>(pages.size()));
  g_preview_page = std::clamp(g_preview_page, 0, count - 1);
  ImGui::SameLine();
  if (ImGui::Button("< Prev") && g_preview_page > 0) --g_preview_page;
  ImGui::SameLine();
  ImGui::Text("Page %d of %d", g_preview_page + 1, count);
  ImGui::SameLine();
  if (ImGui::Button("Next >") && g_preview_page + 1 < count) ++g_preview_page;

  // The page, scaled to fit what is left of the window, white with a
  // border, and each entry's text where the PDF puts its baseline.
  const ImVec2 avail = ImGui::GetContentRegionAvail();
  const float pw = static_cast<float>(page_w);
  const float ph = static_cast<float>(page_h);
  const float scale = std::max(0.05f, std::min(avail.x / pw, avail.y / ph));
  const ImVec2 o = ImGui::GetCursorScreenPos();
  ImDrawList* dl = ImGui::GetWindowDrawList();
  dl->AddRectFilled(o, {o.x + pw * scale, o.y + ph * scale},
                    IM_COL32(255, 255, 255, 255));
  dl->AddRect(o, {o.x + pw * scale, o.y + ph * scale},
              IM_COL32(120, 120, 120, 255));
  if (!pages.empty()) {
    std::vector<PdfTextEntry> entries;
    list_helpers::list_to_vec(pages[static_cast<size_t>(g_preview_page)],
                              entries);
    const float size = static_cast<float>(FONT_SIZE) * scale;
    for (const auto& e : entries) {
      if (e.second.empty()) continue;
      const float x = o.x + static_cast<float>(e.first.first) * scale;
      const float y = o.y + (ph - static_cast<float>(e.first.second)) * scale -
                      size;
      dl->AddText(ImGui::GetFont(), size, {x, y}, IM_COL32(0, 0, 0, 255),
                  e.second.c_str());
    }
  }
  ImGui::Dummy(ImVec2(pw * scale, ph * scale));
  ImGui::End();
}

}  // namespace pdf_helpers
