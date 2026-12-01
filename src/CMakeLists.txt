# Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License.
#
# C++ build for Rocqsheet.  Expects `make extract` (or equivalent) to
# have produced src/generated/rocqsheet.{h,cpp}.

cmake_minimum_required(VERSION 3.20)
project(rocqsheet CXX)

set(CMAKE_CXX_STANDARD 23)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)

get_filename_component(REPO_ROOT "${CMAKE_CURRENT_SOURCE_DIR}/.." ABSOLUTE)
set(CRANE_THEORIES_CPP "${REPO_ROOT}/crane/theories/cpp")
set(GEN_DIR "${CMAKE_CURRENT_SOURCE_DIR}/generated")

if(NOT EXISTS "${GEN_DIR}/rocqsheet.cpp")
  message(FATAL_ERROR
    "rocqsheet.cpp not found in ${GEN_DIR}.\n"
    "Run `make extract` from the repo root first.")
endif()

# Suppress -Wunused-variable on the generated translation unit only;
# extracted Z-to-nat conversions and discarded effect results bind
# locals that the surrounding code does not consume.  Hand-written
# files keep the warning enabled.
set_source_files_properties(${GEN_DIR}/rocqsheet.cpp PROPERTIES
  COMPILE_OPTIONS "-Wno-unused-variable;-Wno-unused-but-set-variable")

# --- Dependencies -----------------------------------------------------------

find_package(OpenGL REQUIRED)
find_package(PkgConfig REQUIRED)
pkg_check_modules(GLFW REQUIRED IMPORTED_TARGET glfw3)

include(FetchContent)
FetchContent_Declare(
  imgui
  GIT_REPOSITORY https://github.com/ocornut/imgui.git
  GIT_TAG        v1.91.5
  GIT_SHALLOW    TRUE)
FetchContent_MakeAvailable(imgui)

add_library(imgui STATIC
  ${imgui_SOURCE_DIR}/imgui.cpp
  ${imgui_SOURCE_DIR}/imgui_demo.cpp
  ${imgui_SOURCE_DIR}/imgui_draw.cpp
  ${imgui_SOURCE_DIR}/imgui_tables.cpp
  ${imgui_SOURCE_DIR}/imgui_widgets.cpp
  ${imgui_SOURCE_DIR}/backends/imgui_impl_glfw.cpp
  ${imgui_SOURCE_DIR}/backends/imgui_impl_opengl3.cpp)
target_include_directories(imgui PUBLIC
  ${imgui_SOURCE_DIR}
  ${imgui_SOURCE_DIR}/backends)
target_link_libraries(imgui PUBLIC PkgConfig::GLFW OpenGL::GL)

# --- Kernel library ---------------------------------------------------------

# The include paths every Rocqsheet source compiles with.  The
# generated rocqsheet.h pulls in imgui_helpers.h, and through it the
# imgui and GLFW headers.  The imgui directories are named here rather
# than taken from the imgui target, so that no compile waits for that
# library to be built.
add_library(rocqsheet_headers INTERFACE)
target_include_directories(rocqsheet_headers INTERFACE
  ${GEN_DIR}
  ${CMAKE_CURRENT_SOURCE_DIR}
  ${CRANE_THEORIES_CPP}
  ${imgui_SOURCE_DIR}
  ${imgui_SOURCE_DIR}/backends)
target_link_libraries(rocqsheet_headers INTERFACE PkgConfig::GLFW OpenGL::GL)

# The extracted kernel and the C++ helpers, compiled once and linked
# into the binary and every test.
add_library(rocqsheet_core STATIC
  eval_iter.cpp
  chart_helpers.cpp
  pdf_helpers.cpp
  tab_bar_helpers.cpp
  recent_helpers.cpp
  ${GEN_DIR}/rocqsheet.cpp)
target_link_libraries(rocqsheet_core PUBLIC rocqsheet_headers)
target_compile_options(rocqsheet_core PRIVATE
  -Wall -Wextra)

# An executable whose own source compiles as an object library.  The
# Makefile generator compiles a target's sources only after the
# targets it links are built, so the object library, which links only
# the headers, compiles alongside rocqsheet_core and imgui, and only
# the executable's link waits for them.
function(rocqsheet_executable name source)
  add_library(${name}_obj OBJECT ${source})
  target_link_libraries(${name}_obj PRIVATE rocqsheet_headers)
  target_compile_options(${name}_obj PRIVATE
    -Wall -Wextra)
  add_executable(${name} $<TARGET_OBJECTS:${name}_obj>)
  target_link_libraries(${name} PRIVATE rocqsheet_core imgui)
endfunction()

# --- Rocqsheet binary --------------------------------------------------------

rocqsheet_executable(rocqsheet main.cpp)

# --- Tests ------------------------------------------------------------------

enable_testing()

rocqsheet_executable(formula_test formula_test.cpp)
add_test(NAME formula_test COMMAND formula_test)

rocqsheet_executable(kernel_test ${REPO_ROOT}/tests/kernel_test.cpp)
add_test(NAME kernel_test COMMAND kernel_test)

rocqsheet_executable(torture_test ${REPO_ROOT}/tests/torture_test.cpp)
add_test(NAME torture_test COMMAND torture_test)
