// Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License.
//
// Implementation of [imgui_helpers::tab_bar_select].  Lives in its own
// .cpp so the full body of [List<std::string>] is visible (the header
// only forward-declares the List template to avoid the
// [Rocqsheet::Cell] forward-declaration tangle).

#include "imgui_helpers.h"
#include "rocqsheet.h"
#include "list_helpers.h"

#include <imgui.h>
#include <imgui_internal.h>

#include <algorithm>
#include <cstdio>
#include <string>
#include <vector>

namespace imgui_helpers {

std::pair<bool, std::pair<int64_t, int64_t>> single_move(
    const std::vector<int64_t>& order) {
  const int64_t n = static_cast<int64_t>(order.size());
  int64_t p = 0;
  while (p < n && order[static_cast<size_t>(p)] == p) ++p;
  if (p == n) return {false, {0, 0}};
  int64_t q = n - 1;
  while (order[static_cast<size_t>(q)] == q) --q;
  auto at = [&](int64_t k) { return order[static_cast<size_t>(k)]; };
  bool left = at(p) == q;
  for (int64_t k = p + 1; left && k <= q; ++k) left = at(k) == k - 1;
  if (left) return {true, {q, p}};
  bool right = at(q) == p;
  for (int64_t k = p; right && k < q; ++k) right = at(k) == k + 1;
  if (right) return {true, {p, q}};
  return {false, {0, 0}};
}

namespace {

// The order [bar] shows its tabs in, as the place each was submitted
// at, given the submitted tabs' [ids]; empty when the bar shows a tab
// that was not submitted or misses one that was.
std::vector<int64_t> shown_order(const ImGuiTabBar* bar,
                                 const std::vector<ImGuiID>& ids) {
  std::vector<int64_t> order;
  if (static_cast<size_t>(bar->Tabs.Size) != ids.size()) return order;
  for (const ImGuiTabItem& t : bar->Tabs) {
    const auto it = std::find(ids.begin(), ids.end(), t.ID);
    if (it == ids.end()) return {};
    order.push_back(it - ids.begin());
  }
  return order;
}

}  // namespace

// The selected tab, whether a tab was right-clicked with its index, and
// the move a finished drag made.  ImGui reorders the tabs it shows
// while a tab is dragged; once the mouse button is up, a changed order
// is reported as one move and the tabs are put back in the submitted
// order, which the app's next [names] give in the new order.  When
// [current] differs from the index returned the frame before, the
// workbook changed sheets by itself (a load, a startup, a move), so tab
// [current] is selected and returned; otherwise the tab the user
// selected is returned.
TabBarResult tab_bar_select(const std::string& id,
                            const List<std::string>& names, int64_t current) {
  static int64_t last_returned = -1;
  std::vector<std::string> name_vec;
  list_helpers::list_to_vec(names, name_vec);

  const bool follow_model = current != last_returned;
  int64_t result = current;
  bool context = false;
  int64_t context_tab = 0;
  std::pair<bool, std::pair<int64_t, int64_t>> moved{false, {0, 0}};
  if (ImGui::BeginTabBar(id.c_str(), ImGuiTabBarFlags_Reorderable)) {
    int64_t num_tabs = static_cast<int64_t>(name_vec.size());
    if (num_tabs == 0) num_tabs = 16;
    std::vector<ImGuiID> ids;
    for (int64_t i = 0; i < num_tabs; ++i) {
      std::string display = (i < static_cast<int64_t>(name_vec.size()) &&
                             !name_vec[static_cast<size_t>(i)].empty())
          ? name_vec[static_cast<size_t>(i)]
          : ("Sheet " + std::to_string(i + 1));
      char suffix[32];
      std::snprintf(suffix, sizeof(suffix), "###t%lld",
                    static_cast<long long>(i));
      std::string label = display + suffix;
      ids.push_back(ImGui::GetID(label.c_str()));
      const ImGuiTabItemFlags flags = (follow_model && i == current)
          ? ImGuiTabItemFlags_SetSelected : ImGuiTabItemFlags_None;
      const bool open = ImGui::BeginTabItem(label.c_str(), nullptr, flags);
      if (ImGui::IsItemClicked(ImGuiMouseButton_Right)) {
        context = true;
        context_tab = i;
      }
      if (open) {
        if (!follow_model) result = i;
        ImGui::EndTabItem();
      }
    }
    ImGuiTabBar* bar = ImGui::GetCurrentTabBar();
    ImGui::EndTabBar();
    if (!ImGui::IsMouseDown(ImGuiMouseButton_Left)) {
      const std::vector<int64_t> order = shown_order(bar, ids);
      moved = single_move(order);
      if (!order.empty() && !std::is_sorted(order.begin(), order.end())) {
        std::sort(bar->Tabs.begin(), bar->Tabs.end(),
                  [&](const ImGuiTabItem& a, const ImGuiTabItem& b) {
                    return std::find(ids.begin(), ids.end(), a.ID) <
                           std::find(ids.begin(), ids.end(), b.ID);
                  });
      }
    }
  }
  last_returned = result;
  return {{result, {context, context_tab}}, moved};
}

}  // namespace imgui_helpers
