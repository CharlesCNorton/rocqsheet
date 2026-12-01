// Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License.

#include "eval_iter.h"

#include <climits>
#include <cstddef>
#include <functional>
#include <memory>
#include <unordered_set>
#include <utility>
#include <vector>

namespace formula {
namespace {

using Sheet = Rocqsheet::Sheet;
using Cell = Rocqsheet::Cell;
using Expr = Rocqsheet::Expr;
using CellRef = Rocqsheet::CellRef;
using Kind = IterResult::Kind;

struct CellRefHash {
  std::size_t operator()(const CellRef& r) const noexcept {
    return std::hash<int64_t>{}(r.ref_col * 1'000'003LL + r.ref_row);
  }
};
struct CellRefEq {
  bool operator()(const CellRef& a, const CellRef& b) const noexcept {
    return a.ref_col == b.ref_col && a.ref_row == b.ref_row;
  }
};
using VisitedSet = std::unordered_set<CellRef, CellRefHash, CellRefEq>;

IterResult ok(int64_t v) { return {Kind::Int, v}; }
IterResult err() { return {Kind::Err, 0}; }
IterResult unsupported() { return {Kind::Unsupported, 0}; }

bool in_grid(const CellRef& r) {
  return r.ref_col >= 0 && r.ref_col < Rocqsheet::NUM_COLS &&
         r.ref_row >= 0 && r.ref_row < Rocqsheet::NUM_ROWS;
}

// The extraction's int64 arithmetic (theories/Rocqsheet.v overrides):
// saturating +, -, *, ^ and floored / and %.
int64_t sat_add(int64_t a, int64_t b) {
  int64_t r;
  if (__builtin_add_overflow(a, b, &r)) return a < 0 ? INT64_MIN : INT64_MAX;
  return r;
}
int64_t sat_sub(int64_t a, int64_t b) {
  int64_t r;
  if (__builtin_sub_overflow(a, b, &r)) return a < 0 ? INT64_MIN : INT64_MAX;
  return r;
}
int64_t sat_mul(int64_t a, int64_t b) {
  int64_t r;
  if (__builtin_mul_overflow(a, b, &r)) {
    return ((a < 0) != (b < 0)) ? INT64_MIN : INT64_MAX;
  }
  return r;
}
int64_t sat_pow(int64_t x, int64_t y) {
  if (y < 0) return 0;
  if (y == 0 || x == 1) return 1;
  if (x == 0) return 0;
  if (x == -1) return (y & 1) ? -1 : 1;
  const bool neg = (x < 0) && (y & 1);
  int64_t r = 1;
  int64_t b = x;
  int64_t e = y;
  while (true) {
    if (e & 1) {
      if (__builtin_mul_overflow(r, b, &r)) return neg ? INT64_MIN : INT64_MAX;
    }
    e >>= 1;
    if (e == 0) return r;
    if (__builtin_mul_overflow(b, b, &b)) return neg ? INT64_MIN : INT64_MAX;
  }
}
int64_t floor_div(int64_t a, int64_t b) {
  if (a == INT64_MIN && b == -1) return INT64_MIN;
  int64_t q = a / b;
  int64_t r = a % b;
  return (r != 0 && ((r < 0) != (b < 0))) ? q - 1 : q;
}
int64_t floor_mod(int64_t a, int64_t b) {
  if (a == INT64_MIN && b == -1) return 0;
  int64_t r = a % b;
  return (r != 0 && ((r < 0) != (b < 0))) ? r + b : r;
}

enum class Op { Add, Sub, Mul, Div, Eq, Lt, Gt, Mod, Pow, And, Or };

IterResult apply_binop(Op op, int64_t l, int64_t r) {
  switch (op) {
    case Op::Add: return ok(sat_add(l, r));
    case Op::Sub: return ok(sat_sub(l, r));
    case Op::Mul: return ok(sat_mul(l, r));
    case Op::Div: return r == 0 ? err() : ok(floor_div(l, r));
    case Op::Mod: return r == 0 ? err() : ok(floor_mod(l, r));
    // A negative exponent gives the float reciprocal, outside the
    // fragment, or an error for base 0.
    case Op::Pow:
      if (r < 0) return l == 0 ? err() : unsupported();
      return ok(sat_pow(l, r));
    case Op::Eq:  return ok(l == r);
    case Op::Lt:  return ok(l < r);
    case Op::Gt:  return ok(l > r);
    case Op::And: return ok((l != 0) && (r != 0));
    case Op::Or:  return ok((l != 0) || (r != 0));
  }
  return unsupported();
}

IterResult eval_formula(const Sheet& sheet, Cell root, VisitedSet visited);

// The value cell [ref] reads as inside a range: empty is 0, a float,
// string or boolean cell is an error (the kernel's aggregates take
// integers only), and a formula is evaluated with [ref] on the path.
IterResult read_range_cell(const Sheet& sheet, const CellRef& ref,
                           const VisitedSet& visited) {
  if (!in_grid(ref) || visited.count(ref)) return err();
  Cell c = Rocqsheet::get_cell(sheet, ref);
  const auto& cv = c.v();
  if (std::holds_alternative<Cell::CEmpty>(cv)) return ok(0);
  if (std::holds_alternative<Cell::CLit>(cv)) {
    return ok(std::get<Cell::CLit>(cv).d_a0);
  }
  if (std::holds_alternative<Cell::CDate>(cv)) {
    return ok(std::get<Cell::CDate>(cv).d_a0);
  }
  if (std::holds_alternative<Cell::CForm>(cv)) {
    VisitedSet sub = visited;
    sub.insert(ref);
    return eval_formula(sheet, std::move(c), std::move(sub));
  }
  return err();
}

// Feed every cell of the rectangle, rows outer and columns inner as the
// kernel's walkers go, to [f]; the first cell that is not an integer
// ends the walk and is returned.
template <typename F>
IterResult walk(const Sheet& sheet, int64_t lc, int64_t hc, int64_t lr,
                int64_t hr, const VisitedSet& visited, F&& f) {
  for (int64_t r = lr; r <= hr; ++r) {
    for (int64_t c = lc; c <= hc; ++c) {
      IterResult v = read_range_cell(sheet, CellRef{c, r}, visited);
      if (v.kind != Kind::Int) return v;
      f(v.value);
    }
  }
  return ok(0);
}

enum class Agg { Sum, Avg, Count, Min, Max };

IterResult aggregate(Agg agg, const Sheet& sheet, const CellRef& tl,
                     const CellRef& br, const VisitedSet& visited) {
  if (!in_grid(tl) || !in_grid(br)) return unsupported();
  const int64_t lc = tl.ref_col, hc = br.ref_col;
  const int64_t lr = tl.ref_row, hr = br.ref_row;
  const bool inverted = hc < lc || hr < lr;
  switch (agg) {
    case Agg::Count:
      if (inverted) return ok(0);
      return ok((hc - lc + 1) * (hr - lr + 1));
    case Agg::Sum: {
      // An inverted rectangle has no cells, so its sum is 0.
      if (inverted) return ok(0);
      int64_t acc = 0;
      IterResult w = walk(sheet, lc, hc, lr, hr, visited,
                          [&](int64_t v) { acc = sat_add(acc, v); });
      return w.kind == Kind::Int ? ok(acc) : w;
    }
    case Agg::Avg: {
      if (inverted) return err();
      int64_t acc = 0;
      IterResult w = walk(sheet, lc, hc, lr, hr, visited,
                          [&](int64_t v) { acc = sat_add(acc, v); });
      if (w.kind != Kind::Int) return w;
      return ok(floor_div(acc, (hc - lc + 1) * (hr - lr + 1)));
    }
    case Agg::Min:
    case Agg::Max: {
      if (inverted) return err();
      bool any = false;
      int64_t best = 0;
      IterResult w = walk(sheet, lc, hc, lr, hr, visited, [&](int64_t v) {
        if (!any || (agg == Agg::Min ? v < best : v > best)) best = v;
        any = true;
      });
      return w.kind == Kind::Int ? ok(best) : w;
    }
  }
  return unsupported();
}

struct Cont {
  enum class Kind { EvalRight, CombineLeft, IfChoose, NotFinish, IfErrFallback };
  Kind kind;
  Op op = Op::Add;
  VisitedSet visited;
  const Expr* right_expr = nullptr;
  const Expr* else_expr = nullptr;
  int64_t val_left = 0;
};

// Evaluate the formula of cell [root] with [visited] holding the cells
// on the path to it, the root included.
IterResult eval_formula(const Sheet& sheet, Cell root, VisitedSet visited) {
  std::vector<std::unique_ptr<Cell>> owned;
  owned.push_back(std::make_unique<Cell>(std::move(root)));
  const Expr* cur_e = &std::get<Cell::CForm>(owned.back()->v()).d_a0;

  std::vector<Cont> stack;
  bool have_val = false;
  IterResult cur = ok(0);

  while (true) {
    if (!have_val) {
      const auto& v = cur_e->v();

      if (std::holds_alternative<Expr::EInt>(v)) {
        cur = ok(std::get<Expr::EInt>(v).d_a0);
        have_val = true;
        continue;
      }

      if (std::holds_alternative<Expr::ERef>(v)) {
        const auto& r = std::get<Expr::ERef>(v).d_a0;
        have_val = true;
        if (!in_grid(r) || visited.count(r)) {
          cur = err();
          continue;
        }
        auto target = Rocqsheet::get_cell(sheet, r);
        const auto& tv = target.v();
        if (std::holds_alternative<Cell::CEmpty>(tv)) {
          cur = ok(0);
        } else if (std::holds_alternative<Cell::CLit>(tv)) {
          cur = ok(std::get<Cell::CLit>(tv).d_a0);
        } else if (std::holds_alternative<Cell::CDate>(tv)) {
          cur = ok(std::get<Cell::CDate>(tv).d_a0);
        } else if (std::holds_alternative<Cell::CForm>(tv)) {
          owned.push_back(std::make_unique<Cell>(std::move(target)));
          visited.insert(r);
          cur_e = &std::get<Cell::CForm>(owned.back()->v()).d_a0;
          have_val = false;
        } else {
          cur = unsupported();
        }
        continue;
      }

      if (std::holds_alternative<Expr::EIf>(v)) {
        const auto& alt = std::get<Expr::EIf>(v);
        Cont k;
        k.kind = Cont::Kind::IfChoose;
        k.visited = visited;
        k.right_expr = alt.d_a1.get();
        k.else_expr = alt.d_a2.get();
        stack.push_back(std::move(k));
        cur_e = alt.d_a0.get();
        continue;
      }

      if (std::holds_alternative<Expr::ENot>(v)) {
        Cont k;
        k.kind = Cont::Kind::NotFinish;
        stack.push_back(std::move(k));
        cur_e = std::get<Expr::ENot>(v).d_a0.get();
        continue;
      }

      if (std::holds_alternative<Expr::EIfErr>(v)) {
        const auto& alt = std::get<Expr::EIfErr>(v);
        Cont k;
        k.kind = Cont::Kind::IfErrFallback;
        k.visited = visited;
        k.right_expr = alt.d_a1.get();
        stack.push_back(std::move(k));
        cur_e = alt.d_a0.get();
        continue;
      }

      if (std::holds_alternative<Expr::ESum>(v)) {
        const auto& alt = std::get<Expr::ESum>(v);
        cur = aggregate(Agg::Sum, sheet, alt.d_a0, alt.d_a1, visited);
        have_val = true;
        continue;
      }
      if (std::holds_alternative<Expr::EAvg>(v)) {
        const auto& alt = std::get<Expr::EAvg>(v);
        cur = aggregate(Agg::Avg, sheet, alt.d_a0, alt.d_a1, visited);
        have_val = true;
        continue;
      }
      if (std::holds_alternative<Expr::ECount>(v)) {
        const auto& alt = std::get<Expr::ECount>(v);
        cur = aggregate(Agg::Count, sheet, alt.d_a0, alt.d_a1, visited);
        have_val = true;
        continue;
      }
      if (std::holds_alternative<Expr::EMin>(v)) {
        const auto& alt = std::get<Expr::EMin>(v);
        cur = aggregate(Agg::Min, sheet, alt.d_a0, alt.d_a1, visited);
        have_val = true;
        continue;
      }
      if (std::holds_alternative<Expr::EMax>(v)) {
        const auto& alt = std::get<Expr::EMax>(v);
        cur = aggregate(Agg::Max, sheet, alt.d_a0, alt.d_a1, visited);
        have_val = true;
        continue;
      }

      Op op = Op::Add;
      const Expr* a = nullptr;
      const Expr* b = nullptr;
      bool matched = true;
      if      (std::holds_alternative<Expr::EAdd>(v)) { op = Op::Add; const auto& x = std::get<Expr::EAdd>(v); a = x.d_a0.get(); b = x.d_a1.get(); }
      else if (std::holds_alternative<Expr::ESub>(v)) { op = Op::Sub; const auto& x = std::get<Expr::ESub>(v); a = x.d_a0.get(); b = x.d_a1.get(); }
      else if (std::holds_alternative<Expr::EMul>(v)) { op = Op::Mul; const auto& x = std::get<Expr::EMul>(v); a = x.d_a0.get(); b = x.d_a1.get(); }
      else if (std::holds_alternative<Expr::EDiv>(v)) { op = Op::Div; const auto& x = std::get<Expr::EDiv>(v); a = x.d_a0.get(); b = x.d_a1.get(); }
      else if (std::holds_alternative<Expr::EEq>(v))  { op = Op::Eq;  const auto& x = std::get<Expr::EEq>(v);  a = x.d_a0.get(); b = x.d_a1.get(); }
      else if (std::holds_alternative<Expr::ELt>(v))  { op = Op::Lt;  const auto& x = std::get<Expr::ELt>(v);  a = x.d_a0.get(); b = x.d_a1.get(); }
      else if (std::holds_alternative<Expr::EGt>(v))  { op = Op::Gt;  const auto& x = std::get<Expr::EGt>(v);  a = x.d_a0.get(); b = x.d_a1.get(); }
      else if (std::holds_alternative<Expr::EMod>(v)) { op = Op::Mod; const auto& x = std::get<Expr::EMod>(v); a = x.d_a0.get(); b = x.d_a1.get(); }
      else if (std::holds_alternative<Expr::EPow>(v)) { op = Op::Pow; const auto& x = std::get<Expr::EPow>(v); a = x.d_a0.get(); b = x.d_a1.get(); }
      else if (std::holds_alternative<Expr::EAnd>(v)) { op = Op::And; const auto& x = std::get<Expr::EAnd>(v); a = x.d_a0.get(); b = x.d_a1.get(); }
      else if (std::holds_alternative<Expr::EOr>(v))  { op = Op::Or;  const auto& x = std::get<Expr::EOr>(v);  a = x.d_a0.get(); b = x.d_a1.get(); }
      else                                             { matched = false; }

      if (matched) {
        Cont k;
        k.kind = Cont::Kind::EvalRight;
        k.op = op;
        k.visited = visited;
        k.right_expr = b;
        stack.push_back(std::move(k));
        cur_e = a;
        continue;
      }

      // Every other constructor yields a float, string or boolean, or
      // is a function this evaluator does not carry.
      cur = unsupported();
      have_val = true;
    } else {
      if (cur.kind == Kind::Unsupported) return cur;
      if (cur.kind == Kind::Err) {
        // Unwind to the nearest IFERROR; its fallback runs next.
        bool caught = false;
        while (!stack.empty()) {
          Cont top = std::move(stack.back());
          stack.pop_back();
          if (top.kind == Cont::Kind::IfErrFallback) {
            visited = std::move(top.visited);
            cur_e = top.right_expr;
            have_val = false;
            caught = true;
            break;
          }
        }
        if (!caught) return cur;
        continue;
      }
      if (stack.empty()) return cur;
      Cont top = std::move(stack.back());
      stack.pop_back();
      switch (top.kind) {
        case Cont::Kind::EvalRight: {
          Cont next;
          next.kind = Cont::Kind::CombineLeft;
          next.op = top.op;
          next.val_left = cur.value;
          stack.push_back(std::move(next));
          visited = std::move(top.visited);
          cur_e = top.right_expr;
          have_val = false;
          break;
        }
        case Cont::Kind::CombineLeft:
          cur = apply_binop(top.op, top.val_left, cur.value);
          break;
        case Cont::Kind::IfChoose:
          cur_e = (cur.value != 0) ? top.right_expr : top.else_expr;
          visited = std::move(top.visited);
          have_val = false;
          break;
        case Cont::Kind::NotFinish:
          cur = ok(cur.value == 0 ? 1 : 0);
          break;
        case Cont::Kind::IfErrFallback:
          // The guarded expression succeeded; its value stands.
          break;
      }
    }
  }
}

}  // namespace

IterResult eval_iter_ext(const Sheet& sheet, const CellRef& ref) {
  Cell c = Rocqsheet::get_cell(sheet, ref);
  const auto& cv = c.v();
  if (std::holds_alternative<Cell::CEmpty>(cv)) return ok(0);
  if (std::holds_alternative<Cell::CLit>(cv)) {
    return ok(std::get<Cell::CLit>(cv).d_a0);
  }
  if (std::holds_alternative<Cell::CDate>(cv)) {
    return ok(std::get<Cell::CDate>(cv).d_a0);
  }
  if (std::holds_alternative<Cell::CForm>(cv)) {
    VisitedSet visited;
    visited.insert(ref);
    return eval_formula(sheet, std::move(c), std::move(visited));
  }
  return unsupported();
}

std::optional<int64_t> eval_iter(const Sheet& sheet, const CellRef& ref) {
  IterResult r = eval_iter_ext(sheet, ref);
  if (r.kind == Kind::Int) return r.value;
  return std::nullopt;
}

}  // namespace formula
