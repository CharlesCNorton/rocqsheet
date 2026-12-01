// Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License.
//
// Iterative C++ evaluator for the integer fragment of the Rocq
// specification in theories/Rocqsheet.v.  Crane extracts [eval_expr]
// as native C++ recursion, which overflows the call stack on deep
// reference chains; this evaluator keeps its continuations in a
// std::vector instead.
//
// It evaluates integers, references, + - * / % ^, comparisons, IF,
// NOT, AND, OR, IFERROR, SUM, AVG, MIN, MAX and RANGE_SIZE.  A formula
// that reaches anything else (a float, string or boolean value, or any
// other function) is reported as Unsupported, and the caller evaluates
// the cell with the extracted [eval_cell] instead.  Where it answers, it
// agrees with [eval_cell] given enough fuel: the same visited-set cycle
// detection, saturating int64 arithmetic, floored division and
// modulo, and errors for division by zero, cycles and references off
// the grid.

#pragma once

#include "rocqsheet.h"

#include <cstdint>
#include <optional>

namespace formula {

struct IterResult {
  enum class Kind { Int, Err, Unsupported };
  Kind kind;
  int64_t value;  // meaningful for Kind::Int only
};

// Evaluate cell [ref] of [sheet].
IterResult eval_iter_ext(const Rocqsheet::Sheet& sheet,
                         const Rocqsheet::CellRef& ref);

// The integer value of cell [ref], or std::nullopt when the cell is an
// error or lies outside the fragment.
std::optional<int64_t> eval_iter(const Rocqsheet::Sheet& sheet,
                                 const Rocqsheet::CellRef& ref);

}  // namespace formula
