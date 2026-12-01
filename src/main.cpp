// Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License.
//
// Binary entry point: GLFW + ImGui setup and teardown around the
// Rocq-extracted per-frame procedure.  Also exposes a [--headless]
// mode with [--eval], [--print-csv], and [--exec] query paths that
// bypass GLFW entirely so CI and integration tests can run without a
// display server.

#include "rocqsheet.h"
#include "imgui_helpers.h"
#include "eval_iter.h"
#include "float_text_helpers.h"

#include <imgui.h>
#include <imgui_impl_glfw.h>
#include <imgui_impl_opengl3.h>
#include <GLFW/glfw3.h>

#include <cctype>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <sys/stat.h>
#include <sys/types.h>
#include <variant>

namespace {

void glfw_error(int err, const char* desc) {
  std::fprintf(stderr, "GLFW %d: %s\n", err, desc);
}

bool file_exists(const std::string& path) {
  struct stat st{};
  return stat(path.c_str(), &st) == 0;
}

bool slurp_file(const std::string& path, std::string& out) {
  std::ifstream f(path, std::ios::binary);
  if (!f) return false;
  std::ostringstream ss;
  ss << f.rdbuf();
  out = ss.str();
  return true;
}

// Path of the user config file that persists window size / position
// across sessions.  Format is a single line "<w>x<h>+<x>+<y>".  When
// missing or malformed the launch falls back to the default 1280x800
// geometry.
std::string window_config_path() {
  const char* xdg = std::getenv("XDG_CONFIG_HOME");
  std::string base;
  if (xdg && *xdg) {
    base = xdg;
  } else {
    const char* home = std::getenv("HOME");
    base = home ? std::string(home) + "/.config" : std::string(".");
  }
  return base + "/rocqsheet/window";
}

// Geometry record: width, height, x, y.  Negative values mean "not
// set" — used when the config file doesn't exist yet.
struct WindowGeom {
  int w = 1280, h = 800, x = -1, y = -1;
};

WindowGeom read_window_geom() {
  WindowGeom g;
  std::string content;
  if (!slurp_file(window_config_path(), content)) return g;
  if (std::sscanf(content.c_str(), "%dx%d+%d+%d",
                  &g.w, &g.h, &g.x, &g.y) < 2) {
    return WindowGeom{};
  }
  if (g.w < 320) g.w = 320;
  if (g.h < 240) g.h = 240;
  return g;
}

void write_window_geom(int w, int h, int x, int y) {
  std::string path = window_config_path();
  // Best-effort: create parent dir.
  size_t slash = path.find_last_of('/');
  if (slash != std::string::npos) {
    std::string dir = path.substr(0, slash);
    (void)::mkdir(dir.c_str(), 0755);
  }
  std::ofstream f(path);
  if (!f) return;
  f << w << "x" << h << "+" << x << "+" << y << '\n';
}

// Parse a spreadsheet-style cell reference like "A1", "B5", "AA10"
// into a Rocqsheet::CellRef.  Returns false on syntactically invalid
// input or on out-of-bounds row/col.
bool parse_cell_ref(const std::string& s, Rocqsheet::CellRef& out) {
  size_t i = 0;
  int64_t col = 0;
  int letters = 0;
  while (i < s.size() && std::isalpha(static_cast<unsigned char>(s[i]))) {
    char c = static_cast<char>(std::toupper(static_cast<unsigned char>(s[i])));
    col = col * 26 + (c - 'A' + 1);
    ++i;
    ++letters;
  }
  if (letters == 0) return false;
  col -= 1;  // shift from 1-based letter encoding to 0-based index
  int64_t row = 0;
  int digits = 0;
  while (i < s.size() && std::isdigit(static_cast<unsigned char>(s[i]))) {
    row = row * 10 + (s[i] - '0');
    ++i;
    ++digits;
  }
  if (digits == 0 || i != s.size()) return false;
  if (row < 1) return false;
  row -= 1;  // shift from 1-based row to 0-based index
  if (col < 0 || col >= Rocqsheet::NUM_COLS) return false;
  if (row < 0 || row >= Rocqsheet::NUM_ROWS) return false;
  out = Rocqsheet::CellRef{col, row};
  return true;
}

bool in_list(const List<Rocqsheet::CellRef>& xs, const Rocqsheet::CellRef& r) {
  using Cons = List<Rocqsheet::CellRef>::Cons;
  const List<Rocqsheet::CellRef>* cur = &xs;
  while (cur && std::holds_alternative<Cons>(cur->v())) {
    const auto& cell = std::get<Cons>(cur->v());
    if (cell.d_a0.ref_col == r.ref_col && cell.d_a0.ref_row == r.ref_row) {
      return true;
    }
    cur = cell.d_a1.get();
  }
  return false;
}

// The CSV text of cell [r], as [Csv.csv_value] gives it.  A formula in
// the iterative evaluator's fragment is evaluated there, which follows
// reference chains too deep for the extracted recursion; any other
// cell goes through the extracted [csv_value].
std::string csv_cell(const Rocqsheet::Sheet& sheet, const Rocqsheet::CellRef& r) {
  Rocqsheet::Cell c = Rocqsheet::get_cell(sheet, r);
  if (std::holds_alternative<Rocqsheet::Cell::CForm>(c.v())) {
    formula::IterResult v = formula::eval_iter_ext(sheet, r);
    if (v.kind == formula::IterResult::Kind::Int) return std::to_string(v.value);
    if (v.kind == formula::IterResult::Kind::Err) return "#ERR";
  }
  return Csv::csv_value(sheet, r);
}

// Headless --print-csv: [Csv.to_csv] of the active sheet on stdout,
// the used rectangle quoted as RFC 4180 asks.
void print_csv(const loop_state& ls) {
  auto extent = Csv::used_extent(ls.ls_sheet);
  const int64_t rows = extent.first;
  const int64_t cols = extent.second;
  for (int64_t r = 0; r < rows; ++r) {
    std::string line;
    for (int64_t c = 0; c < cols; ++c) {
      if (c > 0) line.push_back(',');
      line += Csv::csv_quote(csv_cell(ls.ls_sheet, Rocqsheet::CellRef{c, r}));
    }
    std::cout << line << '\n';
  }
}

// --eval: the value of one cell.  Exit 0 with the value, #ERR or
// #FUEL; exit 5 with #PARSE when the cell holds input that did not
// commit.
int eval_one(const loop_state& ls, const Rocqsheet::CellRef& r) {
  if (in_list(ls.ls_parse_errs, r)) {
    std::cout << "#PARSE\n";
    return 5;
  }
  formula::IterResult v = formula::eval_iter_ext(ls.ls_sheet, r);
  if (v.kind == formula::IterResult::Kind::Int) {
    std::cout << v.value << '\n';
    return 0;
  }
  if (v.kind == formula::IterResult::Kind::Err) {
    std::cout << "#ERR\n";
    return 0;
  }
  auto res = Rocqsheet::eval_cell(Rocqsheet::DEFAULT_FUEL, ls.ls_sheet, r);
  const auto& rv = res.v();
  if (std::holds_alternative<Rocqsheet::EvalResult::EVal>(rv)) {
    std::cout << std::get<Rocqsheet::EvalResult::EVal>(rv).d_a0 << '\n';
  } else if (std::holds_alternative<Rocqsheet::EvalResult::EFVal>(rv)) {
    std::cout << float_text_helpers::to_literal(
                     std::get<Rocqsheet::EvalResult::EFVal>(rv).d_a0)
              << '\n';
  } else if (std::holds_alternative<Rocqsheet::EvalResult::EValS>(rv)) {
    std::cout << std::get<Rocqsheet::EvalResult::EValS>(rv).d_a0 << '\n';
  } else if (std::holds_alternative<Rocqsheet::EvalResult::EValB>(rv)) {
    std::cout << (std::get<Rocqsheet::EvalResult::EValB>(rv).d_a0
                      ? "TRUE" : "FALSE")
              << '\n';
  } else if (std::holds_alternative<Rocqsheet::EvalResult::EFuel>(rv)) {
    std::cout << "#FUEL\n";
  } else {
    std::cout << "#ERR\n";
  }
  return 0;
}

int run_headless(const std::string& load_path, bool load_explicit,
                 const std::string& eval_ref, bool print_csv_flag,
                 const std::string& exec_macro) {
  // Headless queries read the file alone: with no file the workbook is
  // empty, not the GUI's demo.
  std::string content;
  if (file_exists(load_path)) {
    if (!slurp_file(load_path, content)) {
      std::fprintf(stderr, "headless: could not read %s\n", load_path.c_str());
      return 1;
    }
  } else if (load_explicit) {
    std::fprintf(stderr, "headless: could not read %s\n", load_path.c_str());
    return 1;
  }
  loop_state ls =
      SaveLoad::load_text(State::initial_loop_state, content, load_path);
  if (!eval_ref.empty()) {
    Rocqsheet::CellRef r;
    if (!parse_cell_ref(eval_ref, r)) {
      std::fprintf(stderr, "headless: invalid cell ref %s\n",
                   eval_ref.c_str());
      return 2;
    }
    return eval_one(ls, r);
  }
  if (print_csv_flag) {
    print_csv(ls);
    return 0;
  }
  if (!exec_macro.empty()) {
    std::fprintf(stderr,
                 "headless: --exec requires the macro engine, "
                 "which is not built yet\n");
    return 3;
  }
  // Plain --headless --load <path>: just verify the load.
  std::cout << "loaded ok\n";
  return 0;
}

}  // namespace

int main(int argc, char** argv) {
  // --- CLI flags ------------------------------------------------------
  // --headless         : skip GLFW/OpenGL bring-up and run a query path
  //                      instead of the GUI loop.
  // --load <path>      : the document to open (default rocqsheet.txt in
  //                      the working directory, when it exists).
  // --eval <CellRef>   : (headless) evaluate the named cell and print
  //                      its value, "#ERR" on an error.
  // --print-csv        : (headless) emit the active sheet as RFC 4180
  //                      CSV on stdout.
  // --exec <macro>     : (headless) execute a workbook macro by name;
  //                      requires the macro engine (TODO #96).
  std::string load_path;
  std::string eval_ref;
  std::string exec_macro;
  bool load_explicit = false;
  bool headless = false;
  bool print_csv_flag = false;
  for (int i = 1; i < argc; ++i) {
    if (std::strcmp(argv[i], "--headless") == 0) {
      headless = true;
    } else if (std::strcmp(argv[i], "--load") == 0 && i + 1 < argc) {
      load_path = argv[++i];
      load_explicit = true;
    } else if (std::strcmp(argv[i], "--eval") == 0 && i + 1 < argc) {
      eval_ref = argv[++i];
      headless = true;  // --eval implies headless
    } else if (std::strcmp(argv[i], "--print-csv") == 0) {
      print_csv_flag = true;
      headless = true;  // --print-csv implies headless
    } else if (std::strcmp(argv[i], "--exec") == 0 && i + 1 < argc) {
      exec_macro = argv[++i];
      headless = true;  // --exec implies headless
    }
  }
  if (!load_explicit) load_path = "rocqsheet.txt";

  if (headless) {
    return run_headless(load_path, load_explicit, eval_ref, print_csv_flag,
                        exec_macro);
  }

  // Refuse to start a second GUI on the same document: the second
  // process exits with a message instead of racing the first on save.
  // Headless mode only reads, so CI runs can share fixtures.
  if (!imgui_helpers::file_lock(load_path)) {
    std::fprintf(stderr,
        "rocqsheet: another instance is editing %s.  "
        "Close it before launching a new GUI.\n", load_path.c_str());
    return 4;
  }

  // The document replaces the demo workbook entirely; a document that
  // does not exist yet starts from the demo and is created by the
  // first save.
  loop_state ls = State::initial_loop_state;
  if (file_exists(load_path)) {
    std::string content;
    if (!slurp_file(load_path, content)) {
      std::fprintf(stderr, "rocqsheet: could not read %s\n", load_path.c_str());
      return 1;
    }
    ls = SaveLoad::load_text(std::move(ls), content, load_path);
    std::fprintf(stderr, "Loaded %s (%zu bytes)\n",
                 load_path.c_str(), content.size());
  } else {
    ls.ls_path = load_path;
  }

  glfwSetErrorCallback(glfw_error);
  if (!glfwInit()) return 1;

  glfwWindowHint(GLFW_CONTEXT_VERSION_MAJOR, 3);
  glfwWindowHint(GLFW_CONTEXT_VERSION_MINOR, 3);
  glfwWindowHint(GLFW_OPENGL_PROFILE, GLFW_OPENGL_CORE_PROFILE);

  WindowGeom geom = read_window_geom();
  GLFWwindow* win = glfwCreateWindow(geom.w, geom.h, "Rocqsheet", nullptr, nullptr);
  if (!win) { glfwTerminate(); return 1; }
  if (geom.x >= 0 && geom.y >= 0) {
    glfwSetWindowPos(win, geom.x, geom.y);
  }
  glfwMakeContextCurrent(win);
  glfwSwapInterval(1);

  IMGUI_CHECKVERSION();
  ImGui::CreateContext();
  ImGui::StyleColorsDark();
  ImGui_ImplGlfw_InitForOpenGL(win, true);
  ImGui_ImplOpenGL3_Init("#version 330 core");

  imgui_helpers::g_window = win;

  // An autosave newer than the document arms the recovery prompt.
  ls = SaveLoad::startup_check(std::move(ls));

  // Drag-and-drop opens the dropped file the way File > Open Recent
  // does, asking first when there are unsaved changes.  GLFW's drop
  // callback fires outside the frame loop, so the path waits in a
  // static until the top of the next frame.  Only the first file of a
  // multi-file drop is used.
  static std::string g_pending_drop;
  glfwSetDropCallback(win, [](GLFWwindow*, int count, const char** paths) {
    if (count >= 1 && paths && paths[0]) {
      g_pending_drop = paths[0];
    }
  });

  // The Coq-side [run_app] is a [cofix] guarded by [Tau]; Crane
  // extracts it as a recursive C++ function that grows the stack every
  // frame, so the loop over [process_frame] runs here.
  while (true) {
    if (!g_pending_drop.empty()) {
      std::string path = std::move(g_pending_drop);
      g_pending_drop.clear();
      ls = SaveLoad::request_open(std::move(ls), path);
    }
    auto step = process_frame(std::move(ls));
    if (step.first) break;
    ls = std::move(step.second);
  }
  int exit_code = 0;

  // Persist window geometry so the next launch starts where the
  // previous session ended.
  {
    int w = 0, h = 0, x = 0, y = 0;
    glfwGetWindowSize(win, &w, &h);
    glfwGetWindowPos(win, &x, &y);
    write_window_geom(w, h, x, y);
  }

  imgui_helpers::g_clipper.reset();
  ImGui_ImplOpenGL3_Shutdown();
  ImGui_ImplGlfw_Shutdown();
  ImGui::DestroyContext();
  glfwDestroyWindow(win);
  glfwTerminate();
  return exit_code;
}
