// Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License.

#include "chart_helpers.h"
#include "rocqsheet.h"
#include "list_helpers.h"

#include <imgui.h>

#include <algorithm>
#include <cmath>
#include <vector>

namespace chart_helpers {

std::vector<int64_t> histogram_counts(const std::vector<int64_t>& vs,
                                      int64_t bins) {
  if (vs.empty() || bins < 1) return {};
  const auto [lo_it, hi_it] = std::minmax_element(vs.begin(), vs.end());
  const int64_t lo = *lo_it;
  const int64_t hi = *hi_it;
  if (lo == hi) return {static_cast<int64_t>(vs.size())};
  std::vector<int64_t> counts(static_cast<size_t>(bins), 0);
  const double width = (static_cast<double>(hi) - static_cast<double>(lo)) /
                       static_cast<double>(bins);
  for (int64_t v : vs) {
    auto b = static_cast<int64_t>(
        (static_cast<double>(v) - static_cast<double>(lo)) / width);
    b = std::clamp<int64_t>(b, 0, bins - 1);
    ++counts[static_cast<size_t>(b)];
  }
  return counts;
}

namespace {

// The height of [v] in a plot [h] high whose scale runs from [lo] to
// [lo] + [range].
float plot_y(float top, float h, int64_t v, int64_t lo, float range) {
  return top + h * (1.0f - static_cast<float>(v - lo) / range);
}

}  // namespace

void chart_render(int64_t kind, const List<int64_t>& values,
                  const std::string& title, const std::string& xlabel,
                  const std::string& ylabel) {
  std::vector<int64_t> vs;
  list_helpers::list_to_vec(values, vs);

  // Sizes are chosen for the 13 px font and follow the font in use.
  const float k = ImGui::GetFontSize() / 13.0f;
  const ImU32 text_col = IM_COL32(220, 220, 220, 255);
  const ImVec2 pos = ImGui::GetCursorScreenPos();
  const ImVec2 size{320.0f * k, 160.0f * k};
  ImDrawList* dl = ImGui::GetWindowDrawList();
  dl->AddRectFilled(pos, {pos.x + size.x, pos.y + size.y},
                    IM_COL32(30, 30, 36, 255));
  dl->AddRect(pos, {pos.x + size.x, pos.y + size.y},
              IM_COL32(120, 120, 140, 255));

  // The title at the top left, the y-axis label at the top right and
  // the x-axis label centred under the plot.
  if (!title.empty())
    dl->AddText({pos.x + 6.0f * k, pos.y + 2.0f * k}, text_col, title.c_str());
  if (!ylabel.empty()) {
    const float w = ImGui::CalcTextSize(ylabel.c_str()).x;
    dl->AddText({pos.x + size.x - 6.0f * k - w, pos.y + 2.0f * k}, text_col,
                ylabel.c_str());
  }
  const float bottom = xlabel.empty() ? 6.0f * k : 20.0f * k;
  if (!xlabel.empty()) {
    const float w = ImGui::CalcTextSize(xlabel.c_str()).x;
    dl->AddText({pos.x + (size.x - w) / 2, pos.y + size.y - 18.0f * k},
                text_col, xlabel.c_str());
  }
  if (vs.empty()) {
    ImGui::Dummy(size);
    return;
  }

  const ImVec2 inner_pos{pos.x + 6.0f * k, pos.y + 18.0f * k};
  const ImVec2 inner_size{size.x - 12.0f * k, size.y - 18.0f * k - bottom};
  const float base = inner_pos.y + inner_size.y;

  // A histogram plots its counts as bars from zero.
  if (kind == 5) {
    const int64_t bins = std::min<int64_t>(
        10, std::max<int64_t>(1, static_cast<int64_t>(vs.size())));
    vs = histogram_counts(vs, bins);
  }
  int64_t lo = *std::min_element(vs.begin(), vs.end());
  int64_t hi = *std::max_element(vs.begin(), vs.end());
  if (kind == 1 || kind == 4 || kind == 5) lo = std::min<int64_t>(lo, 0);
  if (lo == hi) hi = lo + 1;
  const float range = static_cast<float>(hi - lo);
  const size_t n = vs.size();
  auto x_at = [&](size_t i) {
    return n < 2 ? inner_pos.x + inner_size.x / 2
                 : inner_pos.x + inner_size.x * static_cast<float>(i) /
                                     static_cast<float>(n - 1);
  };
  auto y_at = [&](size_t i) {
    return plot_y(inner_pos.y, inner_size.y, vs[i], lo, range);
  };

  switch (kind) {
    case 0:
    case 4: {
      if (n < 2) {
        dl->AddCircleFilled({x_at(0), y_at(0)}, 3.0f * k,
                            IM_COL32(120, 220, 120, 255));
        break;
      }
      const float zero_y =
          std::min(base, plot_y(inner_pos.y, inner_size.y, 0, lo, range));
      for (size_t i = 1; i < n; ++i) {
        const ImVec2 a{x_at(i - 1), y_at(i - 1)};
        const ImVec2 b{x_at(i), y_at(i)};
        if (kind == 4)
          dl->AddQuadFilled(a, b, {b.x, zero_y}, {a.x, zero_y},
                            IM_COL32(80, 200, 80, 110));
        dl->AddLine(a, b, IM_COL32(80, 200, 80, 255), 1.5f * k);
      }
      break;
    }
    case 1:
    case 5: {
      const float bw = inner_size.x / static_cast<float>(n);
      const float zero_y = plot_y(inner_pos.y, inner_size.y, 0, lo, range);
      for (size_t i = 0; i < n; ++i) {
        const float x0 = inner_pos.x + bw * static_cast<float>(i) + 1;
        const float x1 = inner_pos.x + bw * static_cast<float>(i + 1) - 1;
        const float y = y_at(i);
        dl->AddRectFilled({x0, std::min(y, zero_y)}, {x1, std::max(y, zero_y)},
                          kind == 5 ? IM_COL32(200, 140, 60, 255)
                                    : IM_COL32(80, 120, 220, 255));
      }
      break;
    }
    case 2: {
      double total = 0;
      for (auto v : vs) if (v > 0) total += static_cast<double>(v);
      if (total <= 0) break;
      double angle = -3.14159265 / 2;
      const ImVec2 c{inner_pos.x + inner_size.x / 2,
                     inner_pos.y + inner_size.y / 2};
      const float r = std::min(inner_size.x, inner_size.y) / 2 - 4.0f * k;
      for (size_t i = 0; i < n; ++i) {
        if (vs[i] <= 0) continue;
        const double a2 =
            angle + 2 * 3.14159265 * static_cast<double>(vs[i]) / total;
        const int steps = 24;
        const ImU32 col = IM_COL32(50 + (static_cast<int>(i) * 73) % 200,
                                   100 + (static_cast<int>(i) * 111) % 150,
                                   180 + (static_cast<int>(i) * 89) % 70, 255);
        for (int j = 0; j < steps; ++j) {
          const double t1 = angle + (a2 - angle) * j / steps;
          const double t2 = angle + (a2 - angle) * (j + 1) / steps;
          dl->AddTriangleFilled(
              c,
              {c.x + r * static_cast<float>(std::cos(t1)),
               c.y + r * static_cast<float>(std::sin(t1))},
              {c.x + r * static_cast<float>(std::cos(t2)),
               c.y + r * static_cast<float>(std::sin(t2))},
              col);
        }
        angle = a2;
      }
      break;
    }
    case 3: {
      for (size_t i = 0; i < n; ++i)
        dl->AddCircleFilled({x_at(i), y_at(i)}, 3.0f * k,
                            IM_COL32(220, 180, 60, 255));
      break;
    }
    default:
      break;
  }
  ImGui::Dummy(size);
}

}  // namespace chart_helpers
