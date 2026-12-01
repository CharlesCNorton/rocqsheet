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

#include <cstdio>
#include <string>
#include <vector>

namespace imgui_helpers {

// The selected tab, and whether a tab was right-clicked with its index.
// When [current] differs from the index returned the frame before, the
// workbook changed sheets by itself (a load, a startup), so tab
// [current] is selected and returned; otherwise the tab the user
// selected is returned.
std::pair<int64_t, std::pair<bool, int64_t>> tab_bar_select(
    const std::string& id, const List<std::string>& names, int64_t current) {
  static int64_t last_returned = -1;
  std::vector<std::string> name_vec;
  list_helpers::list_to_vec(names, name_vec);

  const bool follow_model = current != last_returned;
  int64_t result = current;
  bool context = false;
  int64_t context_tab = 0;
  if (ImGui::BeginTabBar(id.c_str(), ImGuiTabBarFlags_Reorderable)) {
    int64_t num_tabs = static_cast<int64_t>(name_vec.size());
    if (num_tabs == 0) num_tabs = 16;
    for (int64_t i = 0; i < num_tabs; ++i) {
      std::string display = (i < static_cast<int64_t>(name_vec.size()) &&
                             !name_vec[static_cast<size_t>(i)].empty())
          ? name_vec[static_cast<size_t>(i)]
          : ("Sheet " + std::to_string(i + 1));
      char suffix[32];
      std::snprintf(suffix, sizeof(suffix), "###t%lld",
                    static_cast<long long>(i));
      std::string label = display + suffix;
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
    ImGui::EndTabBar();
  }
  last_returned = result;
  return {result, {context, context_tab}};
}

}  // namespace imgui_helpers
