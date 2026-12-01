// Stress / edge-case test for the Rocqsheet extracted kernel.
// Exercises arithmetic boundaries, deep nesting, ref chains, cycles,
// string/float ops, range aggregations, parser corner cases, and
// spec-vs-impl correspondence with formula::eval_iter.

#include "rocqsheet.h"
#include "../src/chart_helpers.h"
#include "../src/eval_iter.h"
#include "../src/list_helpers.h"
#include "../src/load_helpers.h"
#include "../src/number_format_helpers.h"
#include "../src/sheet_helpers.h"
#include "../src/wall_clock_helpers.h"

#include <algorithm>
#include <climits>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <limits>
#include <optional>
#include <string>
#include <type_traits>
#include <utility>
#include <vector>

using S = Rocqsheet;

namespace {

int passes = 0;
int fails  = 0;

std::optional<int64_t> as_int(const S::EvalResult& r) {
  if (std::holds_alternative<S::EvalResult::EVal>(r.v()))
    return std::get<S::EvalResult::EVal>(r.v()).d_a0;
  return std::nullopt;
}

bool is_err(const S::EvalResult& r) {
  return std::holds_alternative<S::EvalResult::EErr>(r.v());
}
bool is_fuel(const S::EvalResult& r) {
  return std::holds_alternative<S::EvalResult::EFuel>(r.v());
}

void check(const char* tag, bool cond) {
  if (cond) { ++passes; }
  else { ++fails; std::printf("FAIL %s\n", tag); }
}

void check_int(const char* tag, std::optional<int64_t> got, int64_t want) {
  bool ok = got.has_value() && *got == want;
  if (!ok) {
    std::printf("FAIL %s: got %s, want %lld\n", tag,
                got ? std::to_string(*got).c_str() : "None", (long long)want);
    ++fails;
  } else { ++passes; }
}

// [S::set_cell] copies the whole sheet; the rvalue [set] at the same
// index sets the cell in place when [s] is the array's only owner.
S::Sheet put(S::Sheet s, int c, int r, S::Cell cell) {
  return std::move(s).set(S::cell_index(S::CellRef{(int64_t)c, (int64_t)r}),
                          std::move(cell));
}
S::Sheet lit(S::Sheet s, int c, int r, int64_t n) {
  return put(std::move(s), c, r, S::Cell::clit(n));
}
S::Sheet form(S::Sheet s, int c, int r, S::Expr e) {
  return put(std::move(s), c, r, S::Cell::cform(std::move(e)));
}

// Pretty-print an EvalResult for failure messages.
std::string show(const S::EvalResult& r) {
  if (auto v = as_int(r)) return std::to_string(*v);
  if (is_err(r)) return "EErr";
  if (is_fuel(r)) return "EFuel";
  return "<other>";
}

// Compare the iterative evaluator with the extracted spec: where the
// spec finishes within fuel, an integer from the iterative evaluator
// must be the spec's integer and an error the spec's error, and a
// formula it does not carry is reported as such, never as an error.
void agree_iter_vs_spec(const char* tag, const S::Sheet& sh,
                         const S::CellRef& r) {
  using K = formula::IterResult::Kind;
  auto spec = S::eval_cell(S::DEFAULT_FUEL, sh, r);
  auto impl = formula::eval_iter_ext(sh, r);
  bool ok = true;
  if (is_fuel(spec)) {
    ok = true;
  } else if (impl.kind == K::Int) {
    auto v = as_int(spec);
    ok = v.has_value() && *v == impl.value;
  } else if (impl.kind == K::Err) {
    ok = is_err(spec);
  }
  if (!ok) {
    std::printf("FAIL agree/%s: spec=%s impl kind=%d value=%lld\n", tag,
                show(spec).c_str(), static_cast<int>(impl.kind),
                (long long)impl.value);
    ++fails;
  } else {
    ++passes;
  }
}

// ----------------------------------------------------------------------
// Tests
// ----------------------------------------------------------------------

void test_literals_and_empties() {
  // Empty cells fall through to 0.
  check_int("empty/A1", as_int(S::eval_cell(S::DEFAULT_FUEL, S::new_sheet,
                                            S::CellRef{0, 0})), 0);
  check_int("empty/last", as_int(S::eval_cell(S::DEFAULT_FUEL, S::new_sheet,
                                              S::CellRef{259, 199})), 0);

  auto s = lit(S::new_sheet, 0, 0, 0);
  s = lit(s, 1, 0, 1);
  s = lit(s, 2, 0, -1);
  s = lit(s, 3, 0, INT64_MAX);
  s = lit(s, 4, 0, INT64_MIN);
  s = lit(s, 5, 0, 9223372036854775807LL);  // INT64_MAX
  check_int("lit/0",   as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{0,0})), 0);
  check_int("lit/1",   as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{1,0})), 1);
  check_int("lit/-1",  as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{2,0})), -1);
  check_int("lit/max", as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{3,0})), INT64_MAX);
  check_int("lit/min", as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{4,0})), INT64_MIN);
}

void test_arith_basic() {
  auto s = lit(S::new_sheet, 0, 0, 7);
  s = lit(s, 1, 0, 3);
  auto a = S::Expr::eref(S::CellRef{0, 0});
  auto b = S::Expr::eref(S::CellRef{1, 0});

  s = form(s, 2, 0, S::Expr::eadd(a.clone(), b.clone()));
  check_int("add", as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{2, 0})), 10);
  s = form(s, 3, 0, S::Expr::esub(a.clone(), b.clone()));
  check_int("sub", as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{3, 0})), 4);
  s = form(s, 4, 0, S::Expr::emul(a.clone(), b.clone()));
  check_int("mul", as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{4, 0})), 21);
  s = form(s, 5, 0, S::Expr::ediv(a.clone(), b.clone()));
  check_int("div", as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{5, 0})), 2);
  s = form(s, 6, 0, S::Expr::emod(a.clone(), b.clone()));
  check_int("mod", as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{6, 0})), 1);
  s = form(s, 7, 0, S::Expr::epow(a.clone(), S::Expr::eint(2)));
  check_int("pow", as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{7, 0})), 49);
}

void test_div_mod_zero_neg_pow() {
  auto s = lit(S::new_sheet, 0, 0, 100);
  s = form(s, 1, 0, S::Expr::ediv(S::Expr::eref(S::CellRef{0, 0}),
                                   S::Expr::eint(0)));
  check("div-by-0 → EErr", is_err(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{1, 0})));
  s = form(s, 2, 0, S::Expr::emod(S::Expr::eref(S::CellRef{0, 0}),
                                   S::Expr::eint(0)));
  check("mod-by-0 → EErr", is_err(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{2, 0})));
  // 2^-3 = 1/8 as a float (EFVal 0.125); 0^-3 stays EErr.
  s = form(s, 3, 0, S::Expr::epow(S::Expr::eint(2), S::Expr::eint(-3)));
  {
    auto r = S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{3, 0});
    bool ok = std::holds_alternative<S::EvalResult::EFVal>(r.v()) &&
              std::get<S::EvalResult::EFVal>(r.v()).d_a0 == 0.125;
    check("neg-pow → EFVal 1/8", ok);
  }
  s = form(s, 5, 0, S::Expr::epow(S::Expr::eint(0), S::Expr::eint(-3)));
  check("0^neg → EErr", is_err(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{5, 0})));
  // Pow with 0 exponent is 1.
  s = form(s, 4, 0, S::Expr::epow(S::Expr::eint(0), S::Expr::eint(0)));
  check_int("pow 0^0", as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{4, 0})), 1);
}

void test_comparisons_and_if() {
  auto s = lit(S::new_sheet, 0, 0, 5);
  s = lit(s, 1, 0, 5);
  s = lit(s, 2, 0, 7);
  auto A = S::Expr::eref(S::CellRef{0, 0});
  auto B = S::Expr::eref(S::CellRef{1, 0});
  auto C = S::Expr::eref(S::CellRef{2, 0});
  s = form(s, 3, 0, S::Expr::eeq(A.clone(), B.clone()));
  check_int("eq true",  as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{3, 0})), 1);
  s = form(s, 4, 0, S::Expr::eeq(A.clone(), C.clone()));
  check_int("eq false", as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{4, 0})), 0);
  s = form(s, 5, 0, S::Expr::elt(A.clone(), C.clone()));
  check_int("lt true",  as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{5, 0})), 1);
  s = form(s, 6, 0, S::Expr::egt(C.clone(), A.clone()));
  check_int("gt true",  as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{6, 0})), 1);
  // IF(true_branch_picked, then=99, else=-1)
  s = form(s, 7, 0, S::Expr::eif(
                          S::Expr::eeq(A.clone(), B.clone()),
                          S::Expr::eint(99), S::Expr::eint(-1)));
  check_int("if-then", as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{7, 0})), 99);
  // Nested IF chain
  s = form(s, 8, 0, S::Expr::eif(
                          S::Expr::elt(A.clone(), C.clone()),
                          S::Expr::eif(S::Expr::egt(C.clone(), A.clone()),
                                       S::Expr::eint(42), S::Expr::eint(-2)),
                          S::Expr::eint(-3)));
  check_int("if-nested", as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{8, 0})), 42);
}

void test_iferr() {
  auto s = lit(S::new_sheet, 0, 0, 10);
  // IFERR( 10 / 0 + 1, -7 ) -> -7
  s = form(s, 1, 0, S::Expr::eiferr(
                       S::Expr::eadd(
                          S::Expr::ediv(S::Expr::eref(S::CellRef{0, 0}),
                                        S::Expr::eint(0)),
                          S::Expr::eint(1)),
                       S::Expr::eint(-7)));
  check_int("iferr trap", as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{1, 0})), -7);
  // IFERR( safe, fallback ) -> safe
  s = form(s, 2, 0, S::Expr::eiferr(S::Expr::eint(33), S::Expr::eint(-7)));
  check_int("iferr passthrough", as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{2, 0})), 33);
}

void test_deep_nesting() {
  // ((((1 + 1) + 1) + ... ) + 1) at depth 1000 should evaluate to 1000.
  S::Expr e = S::Expr::eint(0);
  for (int i = 0; i < 1000; ++i) {
    e = S::Expr::eadd(std::move(e), S::Expr::eint(1));
  }
  auto s = form(S::new_sheet, 0, 0, std::move(e));
  // eval_cell may run out of fuel at depth 1000; eval_iter should not.
  auto v = formula::eval_iter(s, S::CellRef{0, 0});
  check_int("deep 1000", v, 1000);

  // 5000-deep gauss
  S::Expr g = S::Expr::eint(0);
  for (int i = 1; i <= 100; ++i) {
    g = S::Expr::eadd(std::move(g), S::Expr::eint(i));
  }
  auto s2 = form(S::new_sheet, 0, 0, std::move(g));
  auto v2 = formula::eval_iter(s2, S::CellRef{0, 0});
  check_int("gauss(100)", v2, 5050);
}

void test_long_ref_chain() {
  // A1 = 1; A2 = A1 + 1; ...; A_n = A_{n-1} + 1.
  // For n = 8000 (within sheet limits: 260 cols × 200 rows = 52000 cells).
  auto s = lit(S::new_sheet, 0, 0, 1);
  const int N = 8000;
  for (int i = 1; i < N; ++i) {
    int r = i % 200;
    int c = i / 200;
    if (c >= 260) break;
    auto e = S::Expr::eadd(
        S::Expr::eref(S::CellRef{(int64_t)((i - 1) / 200),
                                  (int64_t)((i - 1) % 200)}),
        S::Expr::eint(1));
    s = form(std::move(s), c, r, std::move(e));
  }
  int last_c = (N - 1) / 200;
  int last_r = (N - 1) % 200;
  auto v = formula::eval_iter(s, S::CellRef{(int64_t)last_c, (int64_t)last_r});
  check_int("8000-chain", v, N);
}

void test_cycles() {
  // Self cycle: A1 = A1
  auto s = form(S::new_sheet, 0, 0, S::Expr::eref(S::CellRef{0, 0}));
  check("self-cycle/iter",  !formula::eval_iter(s, S::CellRef{0, 0}).has_value());
  check("self-cycle/spec",  is_err(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{0, 0}))
                          || is_fuel(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{0, 0})));

  // Two-cell cycle: A1 = B1; B1 = A1
  auto s2 = form(S::new_sheet, 0, 0, S::Expr::eref(S::CellRef{1, 0}));
  s2 = form(s2, 1, 0, S::Expr::eref(S::CellRef{0, 0}));
  check("2cycle/iter@A1", !formula::eval_iter(s2, S::CellRef{0, 0}).has_value());
  check("2cycle/iter@B1", !formula::eval_iter(s2, S::CellRef{1, 0}).has_value());

  // 5-cell cycle.
  auto s5 = form(S::new_sheet, 0, 0, S::Expr::eref(S::CellRef{1, 0}));
  s5 = form(s5, 1, 0, S::Expr::eref(S::CellRef{2, 0}));
  s5 = form(s5, 2, 0, S::Expr::eref(S::CellRef{3, 0}));
  s5 = form(s5, 3, 0, S::Expr::eref(S::CellRef{4, 0}));
  s5 = form(s5, 4, 0, S::Expr::eref(S::CellRef{0, 0}));
  for (int i = 0; i < 5; ++i)
    check("5cycle/iter", !formula::eval_iter(s5, S::CellRef{(int64_t)i, 0}).has_value());

  // Cycle entered from outside: Z1 = A1 = B1 = A1
  auto s3 = form(S::new_sheet, 25, 0, S::Expr::eref(S::CellRef{0, 0}));
  s3 = form(s3, 0, 0, S::Expr::eref(S::CellRef{1, 0}));
  s3 = form(s3, 1, 0, S::Expr::eref(S::CellRef{0, 0}));
  check("entered-cycle/iter", !formula::eval_iter(s3, S::CellRef{25, 0}).has_value());
}

void test_saturation() {
  // INT64_MAX + 1 should saturate to INT64_MAX (not wrap).
  auto s = form(S::new_sheet, 0, 0, S::Expr::eadd(
                                        S::Expr::eint(INT64_MAX),
                                        S::Expr::eint(1)));
  auto v = formula::eval_iter(s, S::CellRef{0, 0});
  check_int("sat add overflow", v, INT64_MAX);
  // INT64_MIN - 1 should saturate to INT64_MIN.
  s = form(s, 1, 0, S::Expr::esub(S::Expr::eint(INT64_MIN), S::Expr::eint(1)));
  check_int("sat sub underflow", formula::eval_iter(s, S::CellRef{1, 0}), INT64_MIN);
  // INT64_MAX * 2.
  s = form(s, 2, 0, S::Expr::emul(S::Expr::eint(INT64_MAX), S::Expr::eint(2)));
  check_int("sat mul overflow", formula::eval_iter(s, S::CellRef{2, 0}), INT64_MAX);
  // Negative * positive overflow → INT64_MIN.
  s = form(s, 3, 0, S::Expr::emul(S::Expr::eint(INT64_MIN), S::Expr::eint(2)));
  check_int("sat mul neg overflow", formula::eval_iter(s, S::CellRef{3, 0}), INT64_MIN);
}

void test_aggregations() {
  // Build a 5x5 block at (0,0)..(4,4) with cells = row*5 + col + 1
  // (so 1..25; sum = 325, min = 1, max = 25, count = 25, avg = 13).
  // Use eval_cell only — formula::eval_iter does not handle SUM/AVG/MIN/MAX.
  auto s = S::new_sheet;
  for (int r = 0; r < 5; ++r)
    for (int c = 0; c < 5; ++c)
      s = lit(s, c, r, (int64_t)(r * 5 + c + 1));

  S::CellRef tl{0, 0}, br{4, 4};
  auto eval_at = [](const S::Sheet& sh, int c, int r) {
    return as_int(S::eval_cell(S::DEFAULT_FUEL, sh, S::CellRef{(int64_t)c, (int64_t)r}));
  };

  s = form(s, 5, 0, S::Expr::esum(tl, br));
  check_int("SUM 5x5", eval_at(s, 5, 0), 325);
  s = form(s, 5, 1, S::Expr::eavg(tl, br));
  check_int("AVG 5x5", eval_at(s, 5, 1), 13);
  s = form(s, 5, 2, S::Expr::ecount(tl, br));
  check_int("COUNT 5x5", eval_at(s, 5, 2), 25);
  s = form(s, 5, 3, S::Expr::emin(tl, br));
  check_int("MIN 5x5", eval_at(s, 5, 3), 1);
  s = form(s, 5, 4, S::Expr::emax(tl, br));
  check_int("MAX 5x5", eval_at(s, 5, 4), 25);

  // Inverted range: br before tl. SUM/MIN/MAX should error or be 0/COUNT 0.
  s = form(s, 6, 0, S::Expr::ecount(br, tl));
  check_int("COUNT inverted", eval_at(s, 6, 0), 0);

  // Single-cell range.
  s = form(s, 5, 5, S::Expr::esum(S::CellRef{2, 2}, S::CellRef{2, 2}));
  check_int("SUM 1x1", eval_at(s, 5, 5), 13);
}

void test_aggregation_with_holes() {
  auto s = S::new_sheet;
  for (int r = 0; r < 5; ++r)
    for (int c = 0; c < 5; ++c)
      s = lit(s, c, r, (int64_t)(r * 5 + c + 1));
  s = put(s, 2, 2, S::Cell::cempty());
  S::CellRef tl{0, 0}, br{4, 4};
  s = form(s, 5, 0, S::Expr::esum(tl, br));
  check_int("SUM with hole",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{5, 0})),
            325 - 13);
}

// COUNT counts numeric cells, COUNTA counts non-empty
// cells, RANGE_SIZE keeps the original rectangle cardinality.
void test_count_counta() {
  // A1=1, B1=2.5f, C1="x", D1=TRUE, E1 empty, F1==A1+1, G1==1/0.
  auto s = lit(S::new_sheet, 0, 0, 1);
  s = put(s, 1, 0, S::Cell::cfloat(2.5));
  s = put(s, 2, 0, S::Cell::cstr("x"));
  s = put(s, 3, 0, S::Cell::cbool(true));
  s = form(s, 5, 0, S::Expr::eadd(S::Expr::eref(S::CellRef{0, 0}),
                                  S::Expr::eint(1)));
  s = form(s, 6, 0, S::Expr::ediv(S::Expr::eint(1), S::Expr::eint(0)));
  S::CellRef tl{0, 0}, br{6, 0};
  // Numeric: A1 lit, B1 float, F1 numeric formula.
  s = form(s, 0, 1, S::Expr::ecountn(tl, br));
  check_int("COUNT numeric",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{0, 1})), 3);
  // Non-empty: everything but E1 (errors count as occupied).
  s = form(s, 1, 1, S::Expr::ecounta(tl, br));
  check_int("COUNTA non-empty",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{1, 1})), 6);
  // Rectangle cardinality is unchanged under the RANGE_SIZE spelling.
  s = form(s, 2, 1, S::Expr::ecount(tl, br));
  check_int("RANGE_SIZE",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{2, 1})), 7);
  // The Excel-mismatch the TODO called out: COUNT over an
  // empty 5x6 range is 0, not 30.
  S::CellRef etl{0, 19}, ebr{4, 24};
  s = form(s, 3, 1, S::Expr::ecountn(etl, ebr));
  check_int("COUNT empty-range",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{3, 1})), 0);
  s = form(s, 4, 1, S::Expr::ecount(etl, ebr));
  check_int("RANGE_SIZE 5x6",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{4, 1})), 30);
  // COUNTA sees through to formula cells that reference the counted
  // range without double-counting: inverted rectangle is 0.
  s = form(s, 5, 1, S::Expr::ecounta(br, tl));
  check_int("COUNTA inverted",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{5, 1})), 0);
}

// SUMIF / COUNTIF / AVERAGEIF with a CmpOp-against-literal
// predicate and an offset aggregation range.
void test_if_aggregates() {
  // Criteria column A rows 1-5; data column C rows 1-5.
  auto s = S::new_sheet;
  const int64_t crit[5] = {1, 5, 10, -3, 7};
  const int64_t data[5] = {100, 200, 300, 400, 500};
  for (int r = 0; r < 5; ++r) {
    s = lit(s, 0, r, crit[r]);
    s = lit(s, 2, r, data[r]);
  }
  S::CellRef tl{0, 0}, br{0, 4}, sumtl{2, 0};
  s = form(s, 4, 0, S::Expr::ecountif(tl, br, S::CmpOp::e_CMPGT, 4));
  check_int("COUNTIF >4",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{4, 0})), 3);
  s = form(s, 4, 1, S::Expr::esumif(tl, br, S::CmpOp::e_CMPGT, 4, sumtl));
  check_int("SUMIF >4",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{4, 1})), 1000);
  s = form(s, 4, 2, S::Expr::eavgif(tl, br, S::CmpOp::e_CMPLT, 8, sumtl));
  check_int("AVERAGEIF <8",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{4, 2})), 300);
  s = form(s, 4, 3, S::Expr::ecountif(tl, br, S::CmpOp::e_CMPEQ, -3));
  check_int("COUNTIF =-3",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{4, 3})), 1);
  // No criteria match: AVERAGEIF divides by zero matches → EErr.
  s = form(s, 4, 4, S::Expr::eavgif(tl, br, S::CmpOp::e_CMPGT, 1000, sumtl));
  check("AVERAGEIF no-match → EErr",
        is_err(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{4, 4})));
}

// VAR / VARP / STDEV / STDEVP over integer cells.  The
// classic dataset 2,4,4,4,5,5,7,9: n=8, mean 5, population variance
// 4, population stdev 2.  Sample variance 32/7 truncates to 4.
void test_var_stdev() {
  auto s = S::new_sheet;
  const int64_t xs[8] = {2, 4, 4, 4, 5, 5, 7, 9};
  for (int r = 0; r < 8; ++r) s = lit(s, 0, r, xs[r]);
  // A string and an empty cell inside the rectangle are skipped.
  s = put(s, 1, 0, S::Cell::cstr("note"));
  S::CellRef tl{0, 0}, br{1, 7};
  s = form(s, 3, 0, S::Expr::evarpop(tl, br));
  check_int("VARP", as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{3, 0})), 4);
  s = form(s, 3, 1, S::Expr::estdevpop(tl, br));
  check_int("STDEVP", as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{3, 1})), 2);
  s = form(s, 3, 2, S::Expr::evarsamp(tl, br));
  check_int("VAR", as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{3, 2})), 4);
  s = form(s, 3, 3, S::Expr::estdevsamp(tl, br));
  check_int("STDEV", as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{3, 3})), 2);
  // Sample variance over a single cell divides by zero -> EErr.
  s = form(s, 3, 4, S::Expr::evarsamp(S::CellRef{0, 0}, S::CellRef{0, 0}));
  check("VAR single-cell → EErr",
        is_err(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{3, 4})));
  // Population variance over an empty range -> EErr.
  s = form(s, 3, 5, S::Expr::evarpop(S::CellRef{0, 19}, S::CellRef{4, 24}));
  check("VARP empty-range → EErr",
        is_err(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{3, 5})));
}

// CSV import through the extracted scanner and its iterative
// C++ driver.
void test_csv_import() {
  auto sh = Csv::csv_import("7,hi\n\"a,b\",-3\n", S::new_sheet,
                            S::CellRef{1, 1});
  auto c00 = S::get_cell(sh, S::CellRef{1, 1});
  check("csv lit", std::holds_alternative<S::Cell::CLit>(c00.v()) &&
                       std::get<S::Cell::CLit>(c00.v()).d_a0 == 7);
  auto c10 = S::get_cell(sh, S::CellRef{2, 1});
  check("csv str", std::holds_alternative<S::Cell::CStr>(c10.v()) &&
                       std::get<S::Cell::CStr>(c10.v()).d_a0 == "hi");
  auto c01 = S::get_cell(sh, S::CellRef{1, 2});
  check("csv quoted comma",
        std::holds_alternative<S::Cell::CStr>(c01.v()) &&
            std::get<S::Cell::CStr>(c01.v()).d_a0 == "a,b");
  auto c11 = S::get_cell(sh, S::CellRef{2, 2});
  check("csv negative",
        std::holds_alternative<S::Cell::CLit>(c11.v()) &&
            std::get<S::Cell::CLit>(c11.v()).d_a0 == -3);
  // CRLF rows and the trailing field without a final newline.
  auto crlf = Csv::csv_import("1\r\n2", S::new_sheet, S::CellRef{0, 0});
  auto r1 = S::get_cell(crlf, S::CellRef{0, 1});
  check("csv crlf + trailing",
        std::holds_alternative<S::Cell::CLit>(r1.v()) &&
            std::get<S::Cell::CLit>(r1.v()).d_a0 == 2);
  // A ~120KB input exercises the iterative driver; per-character
  // extracted recursion would overflow the stack here.
  std::string big;
  for (int i = 0; i < 60000; ++i) big += "1,";
  big += "9\n";
  auto wide = Csv::csv_import(big, S::new_sheet, S::CellRef{0, 0});
  auto last = S::get_cell(wide, S::CellRef{259, 0});
  check("csv 120KB survives",
        std::holds_alternative<S::Cell::CLit>(last.v()));
}

// UPPER / LOWER / TRIM / FIND / REPLACE.
void test_string_funcs() {
  auto s = put(S::new_sheet, 0, 0, S::Cell::cstr("  Hello, World  "));
  auto str_at = [&](const S::Sheet& sh, int c, int r) {
    auto v = S::eval_cell(S::DEFAULT_FUEL, sh, S::CellRef{c, r});
    return std::holds_alternative<S::EvalResult::EValS>(v.v())
               ? std::get<S::EvalResult::EValS>(v.v()).d_a0
               : std::string("<not-a-string>");
  };
  s = form(s, 1, 0, S::Expr::eupper(S::Expr::estr("aB3z")));
  check("UPPER", str_at(s, 1, 0) == "AB3Z");
  s = form(s, 2, 0, S::Expr::elower(S::Expr::estr("AbC!")));
  check("LOWER", str_at(s, 2, 0) == "abc!");
  s = form(s, 3, 0, S::Expr::etrim(S::Expr::eref(S::CellRef{0, 0})));
  check("TRIM", str_at(s, 3, 0) == "Hello, World");
  s = form(s, 4, 0, S::Expr::efind(S::Expr::estr("lo"),
                                   S::Expr::estr("hello")));
  check_int("FIND hit",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{4, 0})), 4);
  s = form(s, 5, 0, S::Expr::efind(S::Expr::estr("xy"),
                                   S::Expr::estr("hello")));
  check("FIND miss → EErr",
        is_err(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{5, 0})));
  s = form(s, 6, 0, S::Expr::ereplaces(S::Expr::estr("abcdef"),
                                       S::Expr::eint(2), S::Expr::eint(3),
                                       S::Expr::estr("XY")));
  check("REPLACE", str_at(s, 6, 0) == "aXYef");
  // Regression: an out-of-range SUBSTR must clamp (the raw substr
  // mapping threw std::out_of_range and aborted the process).
  s = form(s, 7, 0, S::Expr::esubstr(S::Expr::estr("x"), S::Expr::eint(5),
                                     S::Expr::eint(1)));
  check("SUBSTR OOB clamps", str_at(s, 7, 0) == "");
}

// MEDIAN / MODE / RANK / PERCENTILE / NPV.
void test_order_stats_npv() {
  auto s = S::new_sheet;
  const int64_t xs[5] = {9, 1, 5, 7, 5};
  for (int r = 0; r < 5; ++r) s = lit(s, 0, r, xs[r]);
  // A skipped string cell inside the rectangle.
  s = put(s, 1, 0, S::Cell::cstr("n/a"));
  S::CellRef tl{0, 0}, br{1, 4};
  s = form(s, 3, 0, S::Expr::emedian(tl, br));
  check_int("MEDIAN", as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{3, 0})), 5);
  s = form(s, 3, 1, S::Expr::emodev(tl, br));
  check_int("MODE", as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{3, 1})), 5);
  s = form(s, 3, 2, S::Expr::erank(S::Expr::eint(5), tl, br));
  check_int("RANK", as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{3, 2})), 3);
  s = form(s, 3, 3, S::Expr::epercentile(S::Expr::eint(100), tl, br));
  check_int("PERCENTILE 100",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{3, 3})), 9);
  s = form(s, 3, 4, S::Expr::enpvz(S::Expr::eint(1), tl, br));
  check_int("NPV d=1 sums",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{3, 4})), 27);
  // Empty range -> EErr; NPV with d < 1 -> EErr.
  s = form(s, 4, 0, S::Expr::emedian(S::CellRef{0, 19}, S::CellRef{4, 24}));
  check("MEDIAN empty → EErr",
        is_err(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{4, 0})));
  s = form(s, 4, 1, S::Expr::enpvz(S::Expr::eint(0), tl, br));
  check("NPV d=0 → EErr",
        is_err(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{4, 1})));
}

// VLOOKUP / HLOOKUP / MATCH / INDEX (exact match).
void test_lookups() {
  // Key column A: 10, 20, 30; value column B: 100, 200, 300; C: text.
  auto s = S::new_sheet;
  for (int r = 0; r < 3; ++r) {
    s = lit(s, 0, r, 10 * (r + 1));
    s = lit(s, 1, r, 100 * (r + 1));
  }
  s = put(s, 2, 1, S::Cell::cstr("twenty"));
  S::CellRef tl{0, 0}, br{2, 2};
  s = form(s, 4, 0, S::Expr::evlookup(S::Expr::eint(20), tl, br,
                                      S::Expr::eint(2)));
  check_int("VLOOKUP hit",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{4, 0})), 200);
  s = form(s, 4, 1, S::Expr::evlookup(S::Expr::eint(99), tl, br,
                                      S::Expr::eint(2)));
  check("VLOOKUP miss → EErr",
        is_err(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{4, 1})));
  s = form(s, 4, 2, S::Expr::evlookup(S::Expr::eint(20), tl, br,
                                      S::Expr::eint(9)));
  check("VLOOKUP col OOB → EErr",
        is_err(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{4, 2})));
  // VLOOKUP returning a string cell passes the type through.
  s = form(s, 4, 3, S::Expr::evlookup(S::Expr::eint(20), tl, br,
                                      S::Expr::eint(3)));
  {
    auto v = S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{4, 3});
    check("VLOOKUP string result",
          std::holds_alternative<S::EvalResult::EValS>(v.v()) &&
              std::get<S::EvalResult::EValS>(v.v()).d_a0 == "twenty");
  }
  s = form(s, 4, 4, S::Expr::ematchv(S::Expr::eint(30), tl, br));
  check_int("MATCH",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{4, 4})), 3);
  s = form(s, 4, 5, S::Expr::eindex(tl, br, S::Expr::eint(2),
                                    S::Expr::eint(2)));
  check_int("INDEX",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{4, 5})), 200);
  // HLOOKUP over the transposed layout: keys in row 5.
  for (int c = 0; c < 3; ++c) {
    s = lit(s, c, 5, 10 * (c + 1));
    s = lit(s, c, 6, 1000 * (c + 1));
  }
  s = form(s, 4, 6, S::Expr::ehlookup(S::Expr::eint(30),
                                      S::CellRef{0, 5}, S::CellRef{2, 6},
                                      S::Expr::eint(2)));
  check_int("HLOOKUP",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{4, 6})), 3000);
  // Approximate (sorted-range) mode: key 25 selects the row of 20.
  s = form(s, 5, 0, S::Expr::evlookupa(S::Expr::eint(25), tl, br,
                                       S::Expr::eint(2)));
  check_int("VLOOKUP approx",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{5, 0})), 200);
  // An exact key still hits its own row.
  s = form(s, 5, 1, S::Expr::evlookupa(S::Expr::eint(30), tl, br,
                                       S::Expr::eint(2)));
  check_int("VLOOKUP approx exact key",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{5, 1})), 300);
  // Every key above x misses.
  s = form(s, 5, 2, S::Expr::evlookupa(S::Expr::eint(5), tl, br,
                                       S::Expr::eint(2)));
  check("VLOOKUP approx all-above → EErr",
        is_err(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{5, 2})));
  s = form(s, 5, 3, S::Expr::ematcha(S::Expr::eint(25), tl,
                                     S::CellRef{0, 2}));
  check_int("MATCH approx",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{5, 3})), 2);
  s = form(s, 5, 4, S::Expr::ehlookupa(S::Expr::eint(25),
                                       S::CellRef{0, 5}, S::CellRef{2, 6},
                                       S::Expr::eint(2)));
  check_int("HLOOKUP approx",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{5, 4})), 2000);
}

// numeric strings coerce in integer contexts.
void test_string_coercion() {
  auto s = put(S::new_sheet, 0, 0, S::Cell::cstr("5"));
  s = put(s, 1, 0, S::Cell::cstr("x"));
  s = form(s, 2, 0, S::Expr::eadd(S::Expr::eref(S::CellRef{0, 0}),
                                  S::Expr::eint(2)));
  check_int("\"5\"+2",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{2, 0})), 7);
  s = form(s, 3, 0, S::Expr::emul(S::Expr::estr("-3"), S::Expr::estr("4")));
  check_int("\"-3\"*\"4\"",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{3, 0})), -12);
  s = form(s, 4, 0, S::Expr::eadd(S::Expr::eref(S::CellRef{1, 0}),
                                  S::Expr::eint(2)));
  check("\"x\"+2 → EErr",
        is_err(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{4, 0})));
}

// CDate cells, DATE / WEEKDAY / EDATE / EOMONTH, and
// the floored-division extraction fix.
void test_dates() {
  auto s = put(S::new_sheet, 0, 0, S::Cell::cdate(20608));  // 2026-06-04
  s = form(s, 1, 0, S::Expr::eadd(S::Expr::eref(S::CellRef{0, 0}),
                                  S::Expr::eint(1)));
  check_int("date + 1",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{1, 0})), 20609);
  s = form(s, 2, 0, S::Expr::edate3(S::Expr::eint(2026), S::Expr::eint(6),
                                    S::Expr::eint(4)));
  check_int("DATE(2026,6,4)",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{2, 0})), 20608);
  s = form(s, 3, 0, S::Expr::eweekdayf(S::Expr::eint(20608)));
  check_int("WEEKDAY",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{3, 0})), 4);
  s = form(s, 4, 0, S::Expr::eedatef(S::Expr::eint(20608),
                                     S::Expr::eint(-2)));
  check_int("EDATE -2",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{4, 0})), 20547);
  s = form(s, 5, 0, S::Expr::eeomonthf(S::Expr::eint(20608),
                                       S::Expr::eint(0)));
  check_int("EOMONTH",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{5, 0})), 20634);
  // Floored division now matches the Coq spec on negatives.
  s = form(s, 6, 0, S::Expr::ediv(S::Expr::eint(-7), S::Expr::eint(2)));
  check_int("floored div",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{6, 0})), -4);
  s = form(s, 7, 0, S::Expr::emod(S::Expr::eint(-7), S::Expr::eint(2)));
  check_int("floored mod",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{7, 0})), 1);
  agree_iter_vs_spec("floored-div", s, S::CellRef{6, 0});
  agree_iter_vs_spec("floored-mod", s, S::CellRef{7, 0});
  // DATEDIF in days, months, years; reversed interval errors.
  auto d0 = S::Expr::edate3(S::Expr::eint(2000), S::Expr::eint(6),
                            S::Expr::eint(4));
  auto d1 = S::Expr::edate3(S::Expr::eint(2026), S::Expr::eint(6),
                            S::Expr::eint(4));
  s = form(s, 8, 0, S::Expr::edatedif(d0, d1, S::Expr::eint(2)));
  check_int("DATEDIF years",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{8, 0})), 26);
  s = form(s, 9, 0, S::Expr::edatedif(d0, d1, S::Expr::eint(1)));
  check_int("DATEDIF months",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{9, 0})), 312);
  s = form(s, 10, 0, S::Expr::edatedif(S::Expr::eint(0), S::Expr::eint(45),
                                       S::Expr::eint(0)));
  check_int("DATEDIF days",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{10, 0})), 45);
  s = form(s, 11, 0, S::Expr::edatedif(d1, d0, S::Expr::eint(0)));
  check("DATEDIF reversed → EErr",
        is_err(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{11, 0})));
  s = form(s, 12, 0, S::Expr::edatedif(d0, d1, S::Expr::eint(7)));
  check("DATEDIF bad unit → EErr",
        is_err(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{12, 0})));
}

void test_boolean_ops() {
  auto s = put(S::new_sheet, 0, 0, S::Cell::cbool(true));
  s = put(s, 1, 0, S::Cell::cbool(false));
  // BAND/BOR/BNOT
  s = form(s, 2, 0, S::Expr::ebnot(S::Expr::eref(S::CellRef{0, 0})));
  // BNOT returns EValB; via eval_cell this is a bool not an int. Spec
  // returns EValB(false). We just check it's *not* an EErr.
  auto r = S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{2, 0});
  check("BNOT is not EErr", !is_err(r) && !is_fuel(r));
  s = form(s, 3, 0, S::Expr::eband(S::Expr::eref(S::CellRef{0, 0}),
                                    S::Expr::eref(S::CellRef{1, 0})));
  check("BAND ok", !is_err(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{3, 0})));
  s = form(s, 4, 0, S::Expr::ebor(S::Expr::eref(S::CellRef{0, 0}),
                                    S::Expr::eref(S::CellRef{1, 0})));
  check("BOR ok",  !is_err(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{4, 0})));

  // Integer logical AND/OR (truthy = nonzero).
  s = form(s, 5, 0, S::Expr::eand(S::Expr::eint(7), S::Expr::eint(0)));
  check_int("AND(7,0) = 0", as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{5, 0})), 0);
  s = form(s, 6, 0, S::Expr::eor(S::Expr::eint(7), S::Expr::eint(0)));
  check_int("OR(7,0) = 1", as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{6, 0})), 1);
  s = form(s, 7, 0, S::Expr::enot(S::Expr::eint(0)));
  check_int("NOT(0) = 1", as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{7, 0})), 1);
  s = form(s, 8, 0, S::Expr::enot(S::Expr::eint(42)));
  check_int("NOT(42) = 0", as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{8, 0})), 0);
}

void test_string_ops() {
  // Concat two strings.
  auto s = put(S::new_sheet, 0, 0, S::Cell::cstr("Hello "));
  s = put(s, 1, 0, S::Cell::cstr("Rocq"));
  s = form(s, 2, 0, S::Expr::econcat(S::Expr::eref(S::CellRef{0, 0}),
                                      S::Expr::eref(S::CellRef{1, 0})));
  auto r = S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{2, 0});
  bool concat_ok = std::holds_alternative<S::EvalResult::EValS>(r.v())
       && std::get<S::EvalResult::EValS>(r.v()).d_a0 == "Hello Rocq";
  check("string concat", concat_ok);

  // LEN of "Rocqsheet" = 9.
  s = put(s, 3, 0, S::Cell::cstr("Rocqsheet"));
  s = form(s, 4, 0, S::Expr::elen(S::Expr::eref(S::CellRef{3, 0})));
  check_int("LEN", as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{4, 0})), 9);

  // SUBSTR("Rocqsheet", 4, 5) = "sheet"
  s = form(s, 5, 0, S::Expr::esubstr(S::Expr::eref(S::CellRef{3, 0}),
                                      S::Expr::eint(4), S::Expr::eint(5)));
  auto sr = S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{5, 0});
  bool substr_ok = std::holds_alternative<S::EvalResult::EValS>(sr.v())
       && std::get<S::EvalResult::EValS>(sr.v()).d_a0 == "sheet";
  check("SUBSTR", substr_ok);
}

void test_correspondence_corpus() {
  // Several hundred pseudo-random small expressions, comparing
  // eval_cell (spec) to formula::eval_iter (impl).
  uint32_t rng = 0xC0FFEEu;
  auto next = [&]() {
    rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
    return rng;
  };
  auto rand_int = [&](int lo, int hi) {
    return lo + (int)(next() % (uint32_t)(hi - lo + 1));
  };

  for (int trial = 0; trial < 250; ++trial) {
    auto s = S::new_sheet;
    // Fill a 6×6 block of literals (mostly 0..20, sometimes 0).
    for (int r = 0; r < 6; ++r)
      for (int c = 0; c < 6; ++c)
        s = lit(std::move(s), c, r, rand_int(0, 20));
    // Build a random small expression using cells from the block.
    std::function<S::Expr(int)> mk;
    mk = [&](int depth) -> S::Expr {
      if (depth == 0) {
        int kind = next() % 3;
        if (kind == 0) {
          int v = rand_int(-100, 100);
          return S::Expr::eint(v);
        }
        if (kind == 1) return S::Expr::eref(
            S::CellRef{(int64_t)rand_int(0, 5), (int64_t)rand_int(0, 5)});
        return S::Expr::eint(0);
      }
      int op = next() % 8;
      switch (op) {
        case 0: return S::Expr::eadd(mk(depth - 1), mk(depth - 1));
        case 1: return S::Expr::esub(mk(depth - 1), mk(depth - 1));
        case 2: return S::Expr::emul(mk(depth - 1), mk(depth - 1));
        case 3: return S::Expr::ediv(mk(depth - 1), mk(depth - 1));
        case 4: return S::Expr::eif(mk(depth - 1), mk(depth - 1),
                                     mk(depth - 1));
        case 5: return S::Expr::eeq(mk(depth - 1), mk(depth - 1));
        case 6: return S::Expr::elt(mk(depth - 1), mk(depth - 1));
        default: return S::Expr::egt(mk(depth - 1), mk(depth - 1));
      }
    };
    auto e = mk(4);
    auto target = S::CellRef{6, 0};
    s = form(std::move(s), 6, 0, std::move(e));
    char tag[32];
    std::snprintf(tag, sizeof(tag), "rand/%d", trial);
    agree_iter_vs_spec(tag, s, target);
  }
}

void test_parser_extra() {
  // Things not covered by formula_test.cpp.
  auto p = [](const std::string& src) {
    return Parser::parse_formula(src).has_value();
  };
  check("parser/sum-range",  p("SUM(A1:E5)"));
  check("parser/avg-range",  p("AVG(A1:E5)"));
  check("parser/count-range",p("COUNT(A1:A1)"));
  check("parser/min-range",  p("MIN(A1:E5)"));
  check("parser/max-range",  p("MAX(A1:E5)"));
  check("parser/iferror",    p("IFERROR(A1/0,-1)"));
  check("parser/deep-paren", p("(((((1+1)+1)+1)+1)+1)"));
  check("parser/and-or-mix", p("AND(OR(A1=1,A1=2),NOT(A1=3))"));
  check("parser/mixed-prec", p("1+2*3-4/2+5%3^2"));

  // Errors
  check("parser/range-no-colon", !p("SUM(A1 E5)"));
  check("parser/range-rev",      p("SUM(E5:A1)"));   // syntactically OK
  check("parser/missing-comma",  !p("IF(A1=B1 1 0)"));
  check("parser/iferror-1arg",   !p("IFERROR(A1)"));
}

void test_workbook_invariants() {
  // Boundary cell (col 259, row 199) is the last addressable.
  auto s = lit(S::new_sheet, 259, 199, 42);
  check_int("max-cell write/read", as_int(S::eval_cell(S::DEFAULT_FUEL, s,
                                            S::CellRef{259, 199})), 42);
  // Truly OOB index: row 200 (one past last). cell_index = 200*260+0 = 52000
  // which equals GRID_SIZE; PrimArray.set on >= length is documented as a no-op.
  auto s2 = lit(s, 0, 200, 99);
  check_int("OOB row write doesn't appear",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s2, S::CellRef{0, 200})), 0);
  check_int("max-cell still 42 after OOB write",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s2, S::CellRef{259, 199})), 42);

  // get_set_eq / get_set_neq smoke at neighbouring rows.
  auto s3 = S::new_sheet;
  s3 = lit(s3, 5, 5, 100);
  s3 = lit(s3, 5, 6, 200);
  check_int("setget@(5,5)",   as_int(S::eval_cell(S::DEFAULT_FUEL, s3, S::CellRef{5, 5})), 100);
  check_int("setget@(5,6)",   as_int(S::eval_cell(S::DEFAULT_FUEL, s3, S::CellRef{5, 6})), 200);
  check_int("untouched@(5,7)",as_int(S::eval_cell(S::DEFAULT_FUEL, s3, S::CellRef{5, 7})), 0);

  // Overwrite preserves length: write 1000 random cells and read each back.
  auto s4 = S::new_sheet;
  for (int i = 0; i < 1000; ++i) {
    int c = (i * 7) % 260;
    int r = (i * 11) % 200;
    s4 = lit(s4, c, r, (int64_t)(i + 1));
  }
  // Last write per (c, r) pair wins; check the very last entry.
  int last = 999;
  int lc = (last * 7) % 260;
  int lr = (last * 11) % 200;
  check_int("1000-write final cell",
            as_int(S::eval_cell(S::DEFAULT_FUEL, s4,
                                 S::CellRef{(int64_t)lc, (int64_t)lr})),
            (int64_t)(last + 1));
}

// The NFDate display branch mirrors the proven Coq renderer: the
// helper's hand-transcribed civil-from-days must agree with the
// extracted date_to_string everywhere we probe, including the epoch
// and pre-epoch days.
void test_nfdate_format() {
  const NumberFormat date_fmt{NumberFormat::NFDate{}};
  for (int64_t z : {int64_t(20608), int64_t(0), int64_t(-1),
                    int64_t(-719162), int64_t(11111), int64_t(45000)}) {
    const std::string tag =
        "NFDate matches date_to_string @" + std::to_string(z);
    check(tag.c_str(),
          number_format_helpers::format_z(z, date_fmt) ==
              S::date_to_string(z));
  }
  check("NFDate literal render",
        number_format_helpers::format_z(int64_t(20608), date_fmt) ==
            "2026-06-04");
  check("NFDate float truncates",
        number_format_helpers::format_float(20608.7, date_fmt) ==
            "2026-06-04");
}

// Explicit coercions through the evaluator, including the
// float-truncation FFI the Coq smokes cannot reduce.
void test_coercions() {
  auto ev = [](S::Expr e) {
    auto s = form(S::new_sheet, 0, 0, std::move(e));
    return S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{0, 0});
  };
  check_int("to_int/str", as_int(ev(S::Expr::etoint(S::Expr::estr("42")))), 42);
  check_int("to_int/neg-str",
            as_int(ev(S::Expr::etoint(S::Expr::estr("-7")))), -7);
  check_int("to_int/bool", as_int(ev(S::Expr::etoint(S::Expr::ebool(true)))), 1);
  check_int("to_int/float-trunc",
            as_int(ev(S::Expr::etoint(S::Expr::efloat(2.9)))), 2);
  check_int("to_int/float-trunc-neg",
            as_int(ev(S::Expr::etoint(S::Expr::efloat(-2.9)))), -2);
  check_int("to_int/float-nan",
            as_int(ev(S::Expr::etoint(S::Expr::efloat(
                std::numeric_limits<double>::quiet_NaN())))), 0);
  check("to_int/bad-str",
        is_err(ev(S::Expr::etoint(S::Expr::estr("4x")))));
  check_int("to_date/str",
            as_int(ev(S::Expr::etodate(S::Expr::estr("2026-06-04")))), 20608);
  check("to_date/bad-str",
        is_err(ev(S::Expr::etodate(S::Expr::estr("soon")))));
  check_int("to_bool/int→int",
            as_int(ev(S::Expr::etoint(
                S::Expr::etobool(S::Expr::eint(5))))), 1);
  {
    auto r = ev(S::Expr::etostr(S::Expr::eint(-7)));
    bool ok = std::holds_alternative<S::EvalResult::EValS>(r.v()) &&
              std::get<S::EvalResult::EValS>(r.v()).d_a0 == "-7";
    check("to_str/int", ok);
  }
  {
    auto r = ev(S::Expr::etofloat(S::Expr::eint(9)));
    bool ok = std::holds_alternative<S::EvalResult::EFVal>(r.v()) &&
              std::get<S::EvalResult::EFVal>(r.v()).d_a0 == 9.0;
    check("to_float/int", ok);
  }
  // The extracted str_to_date agrees with the proven Coq smokes.
  check("str_to_date/extracted",
        S::str_to_date("1970-01-01").has_value() &&
            *S::str_to_date("1970-01-01") == 0);
  check("str_to_date/rejects", !S::str_to_date("2026-02-29").has_value());
}

// NaN containment: NaN-producing float math is EErr; overflow
// saturates to infinity and stays a value.
void test_nan_policy() {
  auto ev = [](S::Expr e) {
    auto s = form(S::new_sheet, 0, 0, std::move(e));
    return S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{0, 0});
  };
  check("nan/0div0",
        is_err(ev(S::Expr::efdiv(S::Expr::efloat(0.0),
                                 S::Expr::efloat(0.0)))));
  check("nan/inf-minus-inf",
        is_err(ev(S::Expr::efsub(
            S::Expr::efdiv(S::Expr::efloat(1.0), S::Expr::efloat(0.0)),
            S::Expr::efdiv(S::Expr::efloat(1.0), S::Expr::efloat(0.0))))));
  {
    auto r = ev(S::Expr::efdiv(S::Expr::efloat(1.0), S::Expr::efloat(0.0)));
    bool ok = std::holds_alternative<S::EvalResult::EFVal>(r.v()) &&
              std::isinf(std::get<S::EvalResult::EFVal>(r.v()).d_a0);
    check("nan/1div0-is-inf", ok);
  }
  {
    auto r = ev(S::Expr::efmul(S::Expr::efloat(1e308),
                               S::Expr::efloat(1e308)));
    bool ok = std::holds_alternative<S::EvalResult::EFVal>(r.v()) &&
              std::isinf(std::get<S::EvalResult::EFVal>(r.v()).d_a0);
    check("nan/overflow-saturates-inf", ok);
  }
}

// Wall clock plumbing: the extracted TODAY / NOW read the same
// helper this test calls directly.
void test_wall_clock() {
  auto ev = [](S::Expr e) {
    auto s = form(S::new_sheet, 0, 0, std::move(e));
    return as_int(S::eval_cell(S::DEFAULT_FUEL, s, S::CellRef{0, 0}));
  };
  auto today = ev(S::Expr::etodayf());
  auto now = ev(S::Expr::enowf());
  check("today/plumbed",
        today.has_value() && *today == wall_clock_helpers::today_days());
  check("today/sane", today.has_value() && *today > 20000 && *today < 40000);
  // NOW lands on TODAY's calendar day modulo the UTC/local offset.
  check("now/consistent-with-today",
        now.has_value() && today.has_value() &&
            std::llabs(*now / 86400 - *today) <= 1);
}

// Commit-level randomness: deterministic per (seed, cell), distinct
// across cells and across draws inside one formula, in range, and
// reproduced bit-identically by a save/load round trip.
void test_rand_determinism() {
  const S::CellRef a{0, 0}, b{1, 0};
  auto ls1 = Edit::commit_to(State::initial_loop_state, a,
                             "=RANDBETWEEN(1,1000000)");
  auto v1 = as_int(S::eval_cell(S::DEFAULT_FUEL, ls1.ls_sheet, a));
  auto ls2 = Edit::commit_to(State::initial_loop_state, a,
                             "=RANDBETWEEN(1,1000000)");
  auto v2 = as_int(S::eval_cell(S::DEFAULT_FUEL, ls2.ls_sheet, a));
  check("rand/deterministic", v1.has_value() && v2.has_value() && *v1 == *v2);
  check("rand/in-range", v1.has_value() && *v1 >= 1 && *v1 <= 1000000);
  auto ls3 = Edit::commit_to(ls1, b, "=RANDBETWEEN(1,1000000)");
  auto v3 = as_int(S::eval_cell(S::DEFAULT_FUEL, ls3.ls_sheet, b));
  check("rand/distinct-cells",
        v1.has_value() && v3.has_value() && *v1 != *v3);
  // Two draws inside one formula differ.
  auto ls4 = Edit::commit_to(State::initial_loop_state, a,
                             "=RANDBETWEEN(1,1000000)-RANDBETWEEN(1,1000000)");
  auto v4 = as_int(S::eval_cell(S::DEFAULT_FUEL, ls4.ls_sheet, a));
  check("rand/distinct-draws", v4.has_value() && *v4 != 0);
  // RAND() collapses to a float literal in [0, 1).
  auto ls5 = Edit::commit_to(State::initial_loop_state, a, "=RAND()");
  {
    auto r = S::eval_cell(S::DEFAULT_FUEL, ls5.ls_sheet, a);
    bool ok = std::holds_alternative<S::EvalResult::EFVal>(r.v());
    double f = ok ? std::get<S::EvalResult::EFVal>(r.v()).d_a0 : -1.0;
    check("rand/unit-float", ok && f >= 0.0 && f < 1.0);
  }
  // Save → load reproduces the draw: the cell line commits again under
  // the same persisted seed and cell.
  auto saved = SaveLoad::build_save_string(ls1);
  auto reloaded = SaveLoad::load_text(State::initial_loop_state, saved,
                                      "rocqsheet.txt");
  auto v6 = as_int(S::eval_cell(S::DEFAULT_FUEL, reloaded.ls_sheet, a));
  check("rand/save-load-reproduces",
        v1.has_value() && v6.has_value() && *v1 == *v6);
}

// Validation rules at commit time plus their save-directive loaders.
void test_validation_rules() {
  const S::CellRef a{0, 0};
  // D= loader installs an integer range on A1; W=/Z=/R= land too.
  const std::string directives =
      "R=777\nW=3,120\nZ=2,1\nD=0,0,B,1,5\n";
  auto ls = SaveLoad::load_text(State::initial_loop_state, directives,
                                "rocqsheet.txt");
  check("directives/seed", ls.ls_seed == 777);
  check("directives/freeze",
        ls.ls_freeze.first == 2 && ls.ls_freeze.second == 1);
  {
    auto w = State::lookup_col_width(ls.ls_col_widths, 3);
    check("directives/width", w.has_value() && *w == 120);
  }
  // In-range commit lands; out-of-range and non-integer are rejected
  // with the sheet untouched.
  auto ok_ls = Edit::commit_to(ls, a, "3");
  check_int("validation/accepts",
            as_int(S::eval_cell(S::DEFAULT_FUEL, ok_ls.ls_sheet, a)), 3);
  auto bad_ls = Edit::commit_to(ok_ls, a, "9");
  check_int("validation/rejects-keeps-cell",
            as_int(S::eval_cell(S::DEFAULT_FUEL, bad_ls.ls_sheet, a)), 3);
  auto txt_ls = Edit::commit_to(ok_ls, a, "abc");
  check_int("validation/rejects-text",
            as_int(S::eval_cell(S::DEFAULT_FUEL, txt_ls.ls_sheet, a)), 3);
  // Clearing a validated cell always passes.
  auto clr_ls = Edit::commit_to(ok_ls, a, "");
  check_int("validation/clear-passes",
            as_int(S::eval_cell(S::DEFAULT_FUEL, clr_ls.ls_sheet, a)), 0);
  // Enumeration rules through the kernel-level checker.
  {
    auto rule = Validation::rule_of_text("Yes|No");
    check("validation/enum-parses", rule.has_value());
    if (rule.has_value()) {
      check("validation/enum-hit",
            Validation::check_rule(*rule, "Yes"));
      check("validation/enum-miss",
            !Validation::check_rule(*rule, "Maybe"));
    }
  }
  // The validated workbook's save emits a D= line that re-loads.
  auto saved = SaveLoad::build_save_string(ok_ls);
  check("validation/saved-directive",
        saved.find("D=0,0,B,1,5") != std::string::npos);
  check("widths/saved-directive",
        saved.find("W=3,120") != std::string::npos);
  check("freeze/saved-directive",
        saved.find("Z=2,1") != std::string::npos);
  check("seed/saved-directive",
        saved.find("R=777") != std::string::npos);
  // A refused entry stays as the cell's pending input, not its content.
  check("validation/refused-is-pending",
        State::lookup_edit(bad_ls.ls_edit_buf, a).has_value() &&
            *State::lookup_edit(bad_ls.ls_edit_buf, a) == "9");
  check("validation/accepted-is-not-pending",
        !State::lookup_edit(ok_ls.ls_edit_buf, a).has_value());
}

loop_state empty_book() {
  return SaveLoad::load_text(State::initial_loop_state, "", "t.txt");
}

std::string src_at(const loop_state& ls, int c, int r) {
  return State::show_cell(
      S::get_cell(ls.ls_sheet, S::CellRef{(int64_t)c, (int64_t)r}));
}

// The formula bar's text for a cell commits back to the same cell:
// printing the re-committed cell gives the same text and the same
// value.
void test_print_round_trip() {
  const S::CellRef at{0, 4};
  auto base = empty_book();
  base = Edit::commit_to(base, S::CellRef{0, 0}, "3");
  base = Edit::commit_to(base, S::CellRef{1, 0}, "4");
  base = Edit::commit_to(base, S::CellRef{2, 0}, "1");
  const char* inputs[] = {
      "=(A1=B1)=C1", "=A1-(B1-C1)", "=-A1*B1", "=-(A1*B1)", "=2^3^2",
      "=A1<>B1", "=IF(A1>0,\"a\"\"b\",1.5)", "=SUM(A1:C1)+COUNT(A1:C1)",
      "=VLOOKUP(3,A1:C1,2,1)", "=#REF!+1", "=CONCAT(\"x\",TO_STR(A1))",
      "=A1/B1", "=-2.5*A1", "=IFERROR(1/0,-1)", "42", "-7", "2.5", "1e+21",
      "TRUE", "hello", "  spaced  ", "2026-06-04", "=\"123\"", "=\"=x\"",
      "=TRUE", "=0.1+0.2", "-9223372036854775808",
      "Docs <https://example.com/a>", "https://example.com", "<mailto:a@b.org>",
      "=\"https://example.com\""};
  for (const char* in : inputs) {
    auto ls1 = Edit::commit_to(base, at, in);
    if (State::lookup_edit(ls1.ls_edit_buf, at).has_value()) {
      std::printf("FAIL print-round-trip: %s did not commit\n", in);
      ++fails;
      continue;
    }
    const std::string text = src_at(ls1, 0, 4);
    auto ls2 = Edit::commit_to(base, at, text);
    const std::string again = src_at(ls2, 0, 4);
    const std::string v1 = show(S::eval_cell(S::DEFAULT_FUEL, ls1.ls_sheet, at));
    const std::string v2 = show(S::eval_cell(S::DEFAULT_FUEL, ls2.ls_sheet, at));
    const bool same_kind =
        S::get_cell(ls1.ls_sheet, at).v().index() ==
        S::get_cell(ls2.ls_sheet, at).v().index();
    if (text != again || v1 != v2 || !same_kind) {
      std::printf("FAIL print-round-trip: %s -> [%s] -> [%s]\n", in,
                  text.c_str(), again.c_str());
      ++fails;
    } else {
      ++passes;
    }
  }
  // Text that reads as another literal is kept as text.
  {
    auto ls1 = Edit::commit_to(base, at, "=\"123\"");
    check("text-123 stays text",
          std::holds_alternative<S::Cell::CStr>(S::get_cell(ls1.ls_sheet, at).v()));
  }
  // Plain input classifies like the CSV importer.
  {
    auto ls1 = Edit::commit_to(base, at, "2.5");
    check("plain float",
          std::holds_alternative<S::Cell::CFloat>(S::get_cell(ls1.ls_sheet, at).v()));
    auto ls2 = Edit::commit_to(base, at, "true");
    check("plain bool",
          std::holds_alternative<S::Cell::CBool>(S::get_cell(ls2.ls_sheet, at).v()));
    auto ls3 = Edit::commit_to(base, at, "hello world");
    check("plain text",
          std::holds_alternative<S::Cell::CStr>(S::get_cell(ls3.ls_sheet, at).v()));
  }
  // Mixed arithmetic promotes to float; IF on 0.0 takes the else branch;
  // NOT of TRUE is 0.
  {
    auto ls1 = Edit::commit_to(base, at, "=1.5+1");
    auto r = S::eval_cell(S::DEFAULT_FUEL, ls1.ls_sheet, at);
    check("mixed add is float 2.5",
          std::holds_alternative<S::EvalResult::EFVal>(r.v()) &&
              std::get<S::EvalResult::EFVal>(r.v()).d_a0 == 2.5);
    auto ls2 = Edit::commit_to(base, at, "=IF(0.0,1,2)");
    check_int("IF on 0.0", as_int(S::eval_cell(S::DEFAULT_FUEL, ls2.ls_sheet, at)), 2);
    auto ls3 = Edit::commit_to(base, at, "=NOT(TRUE)");
    check_int("NOT(TRUE)", as_int(S::eval_cell(S::DEFAULT_FUEL, ls3.ls_sheet, at)), 0);
  }
}

// Row and column edits move formulas, formats, validation rules and
// merges with the cells, and undo puts all of them back.
void test_grid_edits() {
  auto ls = SaveLoad::load_text(
      State::initial_loop_state,
      "1,0,=A3*2\n0,2,21\n2,0,=SUM(A1:A5)\n"
      "F=0,2,1,0,0,0,I\nD=0,2,B,0,100\nM=0,4,1,4\n",
      "t.txt");
  const S::CellRef b1{1, 0}, a3{0, 2}, a4{0, 3};
  check_int("grid/before", as_int(S::eval_cell(S::DEFAULT_FUEL, ls.ls_sheet, b1)), 42);
  auto ins = Edit::do_insert_row(State::select_cell(ls, S::CellRef{0, 1}));
  check("grid/insert moves ref", src_at(ins, 1, 0) == "=A4*2");
  check_int("grid/insert keeps value",
            as_int(S::eval_cell(S::DEFAULT_FUEL, ins.ls_sheet, b1)), 42);
  check("grid/insert widens range", src_at(ins, 2, 0) == "=SUM(A1:A6)");
  check("grid/insert moves format",
        Formatting::lookup_format(ins.ls_formats, a4).fmt_bold &&
            !Formatting::lookup_format(ins.ls_formats, a3).fmt_bold);
  check("grid/insert moves rule",
        Validation::lookup_validation(ins.ls_validation, a4).has_value() &&
            !Validation::lookup_validation(ins.ls_validation, a3).has_value());
  {
    using Cons = std::remove_reference_t<decltype(ins.ls_merges)>::Cons;
    bool ok = std::holds_alternative<Cons>(ins.ls_merges.v());
    if (ok) {
      const auto& m = std::get<Cons>(ins.ls_merges.v()).d_a0;
      ok = m.first.ref_row == 5 && m.second.ref_row == 5;
    }
    check("grid/insert moves merge", ok);
  }
  auto undone = Edit::do_undo(ins);
  check("grid/undo restores ref", src_at(undone, 1, 0) == "=A3*2");
  check("grid/undo restores format",
        Formatting::lookup_format(undone.ls_formats, a3).fmt_bold);
  auto redone = Edit::do_redo(undone);
  check("grid/redo", src_at(redone, 1, 0) == "=A4*2");
  // Deleting the referenced row leaves #REF!, an error.
  auto del = Edit::do_delete_row(State::select_cell(ls, a3));
  check("grid/delete breaks ref", src_at(del, 1, 0) == "=#REF!*2");
  check("grid/delete ref is error",
        is_err(S::eval_cell(S::DEFAULT_FUEL, del.ls_sheet, b1)));
  check("grid/delete drops rule",
        !Validation::lookup_validation(del.ls_validation, a3).has_value());
  // A column insert before column A moves every reference right.
  auto col = Edit::do_insert_col(State::select_cell(ls, S::CellRef{0, 0}));
  check("grid/insert col", src_at(col, 2, 0) == "=B3*2");
  // Swap moves a row's format with it.
  auto sw = Edit::do_swap_with_next_row(State::select_cell(ls, a3));
  check("grid/swap moves format",
        Formatting::lookup_format(sw.ls_formats, a4).fmt_bold);
}

// A save holds every sheet, name, cell, setting and pending entry, and
// loading it gives a workbook that saves to the same text.
void test_save_load_round_trip() {
  auto ls = empty_book();
  ls.ls_sheet = S::set_cell(ls.ls_sheet, S::CellRef{0, 0},
                            S::Cell::cstr("a\nb\\c\r"));
  ls = Edit::commit_to(ls, S::CellRef{1, 0}, "=\"123\"");
  ls = Edit::commit_to(ls, S::CellRef{2, 0}, "=\"=x\"");
  ls = Edit::commit_to(ls, S::CellRef{3, 0}, "0.1");
  ls = Edit::commit_to(ls, S::CellRef{4, 0}, "TRUE");
  ls = Edit::commit_to(ls, S::CellRef{5, 0}, "2026-06-04");
  ls = Edit::commit_to(ls, S::CellRef{6, 0}, "=CONCAT(\"a\"\"b\",\"c\")");
  ls = Edit::commit_to(ls, S::CellRef{7, 0}, "-9223372036854775808");
  // An empty sheet with a name of its own, then sheet 2 active.
  ls = Edit::switch_to_sheet(ls, 3);
  ls = State::do_rename_sheet(ls, "Notes");
  ls = Edit::switch_to_sheet(ls, 2);
  ls = Edit::commit_to(ls, S::CellRef{0, 0}, "7");
  ls = Edit::commit_to(ls, S::CellRef{1, 1}, "=1+");
  const std::string text = SaveLoad::build_save_string(ls);
  auto back = SaveLoad::load_text(State::initial_loop_state, text, "t.txt");
  check("save/active sheet", back.ls_active == 2);
  check("save/renamed empty sheet",
        State::list_nth_string(back.ls_sheet_names, 3u, "") == "Notes");
  check("save/pending input",
        State::lookup_edit(back.ls_edit_buf, S::CellRef{1, 1}).has_value() &&
            *State::lookup_edit(back.ls_edit_buf, S::CellRef{1, 1}) == "=1+");
  check("save/clean after load", !back.ls_dirty);
  check("save/no undo after load",
        std::holds_alternative<std::remove_reference_t<decltype(back.ls_undo)>::Nil>(
            back.ls_undo.v()));
  check("save/idempotent", SaveLoad::build_save_string(back) == text);
  auto sheet0 = Edit::switch_to_sheet(back, 0);
  check("save/newline text",
        std::holds_alternative<S::Cell::CStr>(
            S::get_cell(sheet0.ls_sheet, S::CellRef{0, 0}).v()) &&
            std::get<S::Cell::CStr>(
                S::get_cell(sheet0.ls_sheet, S::CellRef{0, 0}).v()).d_a0 ==
                "a\nb\\c\r");
  for (int c = 1; c <= 7; ++c) {
    const std::string tag = "save/cell " + std::to_string(c);
    check(tag.c_str(), src_at(sheet0, c, 0) == src_at(Edit::switch_to_sheet(ls, 0), c, 0));
  }
  // Loading replaces the workbook: the demo's second sheet is gone.
  auto demo_sheet1 = Edit::lookup_sheet_or_new(back.ls_other_sheets, 1);
  check("load/replaces demo", sheet_helpers::all_empty(demo_sheet1, S::GRID_SIZE));
  check("load/escape round trip",
        load_helpers::unescape(load_helpers::escape("x\\n\n\r\\")) == "x\\n\n\r\\");
}

// CSV export writes values with formulas evaluated and quotes fields;
// HTML export builds a document.
void test_exports() {
  auto ls = empty_book();
  ls = Edit::commit_to(ls, S::CellRef{0, 0}, "1.5");
  ls = Edit::commit_to(ls, S::CellRef{1, 0}, "a,b");
  ls = Edit::commit_to(ls, S::CellRef{0, 1}, "=A1*2");
  ls = Edit::commit_to(ls, S::CellRef{1, 1}, "=1/0");
  check("csv/export", Csv::to_csv(ls.ls_sheet) == "1.5,\"a,b\"\n3.0,#ERR\n");
  const std::string html = Html::to_html(ls);
  check("html/export",
        html.find("<td>1.5</td>") != std::string::npos &&
            html.find("<td>a,b</td>") != std::string::npos &&
            html.find("#ERR") != std::string::npos);
}

// A range selection: extending moves the far corner while the active
// cell stays, and a plain move collapses the range.
void test_range_selection() {
  auto ls = State::select_cell(empty_book(), S::CellRef{2, 3});
  ls = State::extend_selection(ls, S::CellRef{4, 1});
  auto rect = State::selection_rect(ls);
  check("select/rect",
        rect.has_value() && rect->first.ref_col == 2 &&
            rect->first.ref_row == 1 && rect->second.ref_col == 4 &&
            rect->second.ref_row == 3);
  check("select/active stays",
        ls.ls_selected.has_value() && ls.ls_selected->ref_col == 2 &&
            ls.ls_selected->ref_row == 3);
  check("select/inside", State::in_selection(ls, S::CellRef{3, 2}));
  check("select/outside", !State::in_selection(ls, S::CellRef{5, 2}));
  ls = Shortcuts::extend_by(1, 0, ls);
  rect = State::selection_rect(ls);
  check("select/shift+right",
        rect.has_value() && rect->second.ref_col == 5);
  auto moved = Shortcuts::do_down(ls);
  check("select/move collapses",
        !moved.ls_sel_extent.has_value() && moved.ls_selected->ref_row == 4);
  auto top = Shortcuts::do_up(State::select_cell(empty_book(), S::CellRef{0, 0}));
  check("select/up at row 1", top.ls_selected->ref_row == 0);
  auto left = Shortcuts::do_left(State::select_cell(empty_book(), S::CellRef{0, 5}));
  check("select/left at column A", left.ls_selected->ref_col == 0);
  auto col = State::select_column(State::select_cell(empty_book(), S::CellRef{2, 5}));
  rect = State::selection_rect(col);
  check("select/column",
        rect.has_value() && rect->first.ref_col == 2 &&
            rect->first.ref_row == 0 && rect->second.ref_col == 2 &&
            rect->second.ref_row == 199);
  auto all = State::select_all(State::select_cell(empty_book(), S::CellRef{2, 5}));
  rect = State::selection_rect(all);
  check("select/all",
        rect.has_value() && rect->first.ref_col == 0 &&
            rect->first.ref_row == 0 && rect->second.ref_col == 259 &&
            rect->second.ref_row == 199);
}

// Clearing, filling, sorting and bolding the selected range.
void test_range_ops() {
  auto ls = empty_book();
  ls = Edit::commit_to(ls, S::CellRef{0, 0}, "3");
  ls = Edit::commit_to(ls, S::CellRef{0, 1}, "1");
  ls = Edit::commit_to(ls, S::CellRef{0, 2}, "2");
  ls = Edit::commit_to(ls, S::CellRef{1, 0}, "=A1*10");
  ls = Edit::commit_to(ls, S::CellRef{1, 1}, "=A2*10");
  ls = Edit::commit_to(ls, S::CellRef{1, 2}, "=A3*10");
  auto sel = [](auto l, int64_t c0, int64_t r0, int64_t c1, int64_t r1) {
    return State::extend_selection(
        State::select_cell(std::move(l), S::CellRef{c0, r0}),
        S::CellRef{c1, r1});
  };
  auto asc = RangeOps::do_sort(false, sel(ls, 0, 0, 1, 2));
  check("range/sort ascending",
        src_at(asc, 0, 0) == "1" && src_at(asc, 0, 1) == "2" &&
            src_at(asc, 0, 2) == "3");
  check("range/sort moves formulas",
        src_at(asc, 1, 0) == "=A1*10" &&
            as_int(S::eval_cell(S::DEFAULT_FUEL, asc.ls_sheet,
                                S::CellRef{1, 2})) == 30);
  auto desc = RangeOps::do_sort(true, sel(ls, 0, 0, 1, 2));
  check("range/sort descending",
        src_at(desc, 0, 0) == "3" && src_at(desc, 0, 2) == "1");
  auto down = RangeOps::do_fill_down(sel(ls, 1, 0, 1, 4));
  check("range/fill down", src_at(down, 1, 4) == "=A5*10");
  auto right = RangeOps::do_fill_right(sel(ls, 0, 0, 2, 0));
  check("range/fill right",
        src_at(right, 1, 0) == "3" && src_at(right, 2, 0) == "3");
  auto cleared = RangeOps::do_clear_selection(sel(ls, 0, 0, 1, 1));
  check("range/clear",
        src_at(cleared, 0, 0) == "" && src_at(cleared, 1, 1) == "" &&
            src_at(cleared, 0, 2) == "2");
  check("range/clear undo", src_at(Edit::do_undo(cleared), 0, 0) == "3");
  auto bold = RangeOps::do_toggle_bold(sel(ls, 0, 0, 1, 1));
  check("range/bold",
        Formatting::lookup_format(bold.ls_formats, S::CellRef{1, 1}).fmt_bold &&
            !Formatting::lookup_format(bold.ls_formats, S::CellRef{1, 2}).fmt_bold);
  auto plain = RangeOps::do_toggle_bold(bold);
  check("range/bold off",
        !Formatting::lookup_format(plain.ls_formats, S::CellRef{0, 0}).fmt_bold);
}

// A copied range is tab-separated text, and pasting the app's own copy
// moves its formulas.
void test_clipboard_blocks() {
  auto ls = empty_book();
  ls = Edit::commit_to(ls, S::CellRef{0, 0}, "1");
  ls = Edit::commit_to(ls, S::CellRef{1, 0}, "=A1*2");
  ls = Edit::commit_to(ls, S::CellRef{0, 1}, "a\tb");
  ls = Edit::commit_to(ls, S::CellRef{1, 1}, "x");
  const std::string txt =
      RangeOps::copy_text(ls, S::CellRef{0, 0}, S::CellRef{1, 1});
  check("clip/tsv", txt.rfind("1\t=A1*2\n", 0) == 0 && txt.back() == '\n');
  check("clip/block", RangeOps::is_block(txt) && !RangeOps::is_block("42") &&
                          !RangeOps::is_block("42\n"));
  auto at = State::select_cell(ls, S::CellRef{2, 3});
  auto moved = RangeOps::paste_block(at, S::CellRef{2, 3}, txt, true, 2, 3);
  check("clip/paste moves formula", src_at(moved, 3, 3) == "=C4*2");
  check("clip/paste quoted tab", src_at(moved, 2, 4) == src_at(ls, 0, 1));
  check("clip/paste text", src_at(moved, 3, 4) == "x");
  auto rect = State::selection_rect(moved);
  check("clip/paste selects block",
        rect.has_value() && rect->second.ref_col == 3 &&
            rect->second.ref_row == 4);
  auto foreign = RangeOps::paste_block(at, S::CellRef{2, 3}, txt, false, 0, 0);
  check("clip/paste foreign text", src_at(foreign, 3, 3) == "=A1*2");
  check("clip/moved value",
        RangeOps::moved_text(0, S::CellRef{1, 2}, "=A1*2", 0, 2) == "=A3*2");
}

// The display preferences round-trip through the config text, which
// ignores unknown keys and out-of-range values; accessibility mode
// raises the text size and scale in effect to at least 18 px and 125%.
void test_prefs() {
  namespace P = prefs_helpers;
  auto p = P::parse("theme=3\nunknown=9\n");
  check("prefs/theme", p.theme == 3);
  check("prefs/round trip", P::parse(P::serialize(p)).theme == 3);
  check("prefs/out of range", P::parse("theme=7\n").theme == 1);

  auto q = P::parse("font_px=22\nui_scale=150\naccessible=1\n");
  check("prefs/text size", q.font_px == 22);
  check("prefs/ui scale", q.ui_scale == 150);
  check("prefs/accessible", q.accessible == 1);
  check("prefs/round trip all", P::parse(P::serialize(q)) == q);
  check("prefs/text size range",
        P::parse("font_px=7\n").font_px == 13 &&
        P::parse("font_px=41\n").font_px == 13);
  check("prefs/scale range",
        P::parse("ui_scale=49\n").ui_scale == 100 &&
        P::parse("ui_scale=301\n").ui_scale == 100);
  check("prefs/malformed", P::parse("font_px=\nui_scale=x\n") == P::Prefs{});

  P::Prefs d;
  check("prefs/default font", P::font_px(d) == 13.0f);
  d.font_px = 15;
  d.ui_scale = 125;
  check("prefs/scaled font rounds", P::font_px(d) == 19.0f);
  P::Prefs a;
  a.accessible = 1;
  check("prefs/accessible floor",
        P::base_font_px(a) == 18 && P::scale_pct(a) == 125 &&
        P::font_px(a) == 23.0f);
  a.font_px = 22;
  a.ui_scale = 150;
  check("prefs/accessible keeps larger",
        P::base_font_px(a) == 22 && P::scale_pct(a) == 150);
  a.accessible = 0;
  a.font_px = 10;
  a.ui_scale = 100;
  check("prefs/accessible off",
        P::base_font_px(a) == 10 && P::scale_pct(a) == 100);
}

// A backend-less ImGui context for widget tests, at the default font.
void begin_widget_context() {
  ImGui::CreateContext();
  ImGuiIO& io = ImGui::GetIO();
  io.IniFilename = nullptr;
  io.DisplaySize = ImVec2(1280, 800);
  prefs_helpers::g_prefs = prefs_helpers::Prefs{};
  prefs_helpers::build_font_atlas();
}

// One frame of [body] inside a full-screen window.
template <typename F>
void widget_frame(F&& body) {
  ImGui::GetIO().DeltaTime = 1.0f / 60.0f;
  ImGui::NewFrame();
  ImGui::SetNextWindowPos(ImVec2(0, 0));
  ImGui::SetNextWindowSize(ImVec2(1280, 800));
  ImGui::Begin("host");
  body();
  ImGui::End();
  ImGui::Render();
}

// One frame of a two-column table through the app's table helpers;
// [user_width], when positive, is a width set on the first column the
// way a drag of its border sets it.  Returns the width the first
// column then asks for.
float table_frame(int64_t width, float user_width) {
  float got = -1.0f;
  widget_frame([&] {
    if (imgui_helpers::begin_table("t", 2)) {
      imgui_helpers::table_setup_column("A", width);
      imgui_helpers::table_setup_column("B", 80);
      if (user_width > 0.0f) ImGui::TableSetColumnWidth(0, user_width);
      ImGui::TableNextRow();
      ImGui::TableSetColumnIndex(0);
      got = ImGui::GetCurrentTable()->Columns[0].WidthRequest;
      imgui_helpers::end_table();
    }
  });
  return got;
}

// A column width the app gives reaches the table after the table
// exists, scaled with the font; a width the user set stands until the
// app gives the column another.
void test_column_widths() {
  begin_widget_context();
  check("widths/initial", table_frame(100, 0) == 100.0f);
  check("widths/unchanged", table_frame(100, 0) == 100.0f);
  check("widths/given later", table_frame(150, 0) == 150.0f);
  check("widths/user set", table_frame(150, 120.0f) == 120.0f);
  check("widths/user width stands", table_frame(150, 0) == 120.0f);
  check("widths/given again", table_frame(90, 0) == 90.0f);
  prefs_helpers::g_prefs.font_px = 26;
  prefs_helpers::build_font_atlas();
  check("widths/font size", ImGui::GetIO().Fonts->Fonts[0]->FontSize == 26.0f);
  check("widths/follow font", table_frame(90, 0) == 180.0f);
  prefs_helpers::g_prefs = prefs_helpers::Prefs{};
  ImGui::DestroyContext();
}

// A drag of a column border is reported once, when the button comes
// up, as the grid column and its new width; the width the app then
// gives the column holds.
void test_column_drag() {
  begin_widget_context();
  ImGuiIO& io = ImGui::GetIO();
  int64_t a_width = 80;
  std::pair<bool, std::pair<int64_t, int64_t>> rz{};
  float shown = 0.0f;
  auto grid = [&] {
    if (imgui_helpers::begin_table("grid", 3)) {
      imgui_helpers::table_setup_freeze(1, 1);
      imgui_helpers::table_setup_column("", 32);
      imgui_helpers::table_setup_column("A", a_width);
      imgui_helpers::table_setup_column("B", 80);
      imgui_helpers::table_headers_row();
      ImGui::TableNextRow();
      ImGui::TableSetColumnIndex(1);
      ImGui::TextUnformatted("x");
      rz = imgui_helpers::table_column_resized();
      shown = ImGui::GetCurrentTable()->Columns[1].WidthRequest;
      imgui_helpers::end_table();
    }
  };
  widget_frame(grid);
  widget_frame(grid);
  ImGuiTable* t = ImGui::GetCurrentContext()->Tables.GetByIndex(0);
  const float x = t->Columns[1].MaxX;
  const float y = t->OuterRect.Min.y + 4.0f;
  io.AddMousePosEvent(x, y);
  widget_frame(grid);
  io.AddMouseButtonEvent(ImGuiMouseButton_Left, true);
  widget_frame(grid);
  bool reported_while_held = false;
  for (int k = 1; k <= 4; ++k) {
    io.AddMousePosEvent(x + 10.0f * static_cast<float>(k), y);
    widget_frame(grid);
    reported_while_held = reported_while_held || rz.first;
  }
  check("column drag/not while held", !reported_while_held);
  io.AddMouseButtonEvent(ImGuiMouseButton_Left, false);
  widget_frame(grid);
  check("column drag/reported", rz.first && rz.second.first == 0 &&
                                    rz.second.second >= 115 &&
                                    rz.second.second <= 125);
  a_width = rz.second.second;
  widget_frame(grid);
  check("column drag/once", !rz.first);
  widget_frame(grid);
  check("column drag/width holds",
        shown == static_cast<float>(a_width));
  ImGui::DestroyContext();
}

// Every function the Insert Function dialog lists comes with an
// example that parses and calls it, and a chosen function opens a call
// at the formula bar's cursor.
void test_function_catalogue() {
  const std::string cat = Functions::catalogue;
  int lines = 0, parsed = 0, named = 0;
  size_t at = 0;
  while (at < cat.size()) {
    const size_t end = cat.find('\n', at);
    const std::string line = cat.substr(at, end - at);
    at = end + 1;
    ++lines;
    const size_t t1 = line.find('\t');
    const size_t t2 = line.find('\t', t1 + 1);
    const std::string call = line.substr(0, t1);
    const std::string example = line.substr(t2 + 1);
    const std::string opening = call.substr(0, call.find('(') + 1);
    if (Parser::parse_formula(example).has_value()) {
      ++parsed;
    } else {
      std::fprintf(stderr, "catalogue example does not parse: %s\n",
                   example.c_str());
    }
    if (example.rfind(opening, 0) == 0) ++named;
  }
  check("functions/listed", lines >= 55);
  check("functions/examples parse", parsed == lines);
  check("functions/examples call their function", named == lines);
  const auto r = Functions::insert_call("=1+", 3, "SUM");
  check("functions/insert at cursor", r.first == "=1+SUM(" && r.second == 7);
}

// The Insert Function dialog narrows its list to the search text and
// chooses the highlighted function on Enter; the formula bar then
// takes the keyboard with its cursor where the app put it.
void test_function_picker() {
  begin_widget_context();
  ImGuiIO& io = ImGui::GetIO();
  const std::string cat = Functions::catalogue;
  modal_helpers::open("Insert Function");
  std::pair<bool, std::string> got{false, ""};
  for (int f = 0; f < 8; ++f) {
    if (f == 2) io.AddInputCharactersUTF8("vlook");
    if (f == 4) io.AddKeyEvent(ImGuiKey_Enter, true);
    if (f == 5) io.AddKeyEvent(ImGuiKey_Enter, false);
    widget_frame([&] {
      const auto p = modal_helpers::function_picker(cat);
      if (p.first) got = p;
    });
  }
  check("picker/search and Enter", got.first && got.second == "VLOOKUP");

  imgui_helpers::fbar_focus(4);
  for (int f = 0; f < 4; ++f) {
    widget_frame([&] { imgui_helpers::fbar_input("=1+SUM(", ""); });
  }
  check("fbar/takes the keyboard", io.WantTextInput);
  check("fbar/cursor placed", imgui_helpers::fbar_cursor("=1+SUM(") == 4);
  check("fbar/cursor in other text", imgui_helpers::fbar_cursor("=2") == 2);
  ImGui::DestroyContext();
}

// The formula bar suggests the functions whose names begin with the
// name typed before its cursor; Tab replaces the name with the
// highlighted function's opening, and Down moves the highlight.
void test_fbar_completion() {
  using imgui_helpers::word_before;
  check("completion/name", word_before("=A1+SU", 6, 6) == "SU");
  check("completion/not a formula", word_before("SU", 2, 2).empty());
  check("completion/exponent", word_before("=1E", 3, 3).empty());
  check("completion/after a call", word_before("=SUM(", 5, 5).empty());

  auto type_then_tab = [](const std::string& start, int downs) {
    begin_widget_context();
    ImGuiIO& io = ImGui::GetIO();
    std::string text = start;
    auto frame = [&] {
      widget_frame([&] {
        const std::string word = imgui_helpers::fbar_word();
        text = imgui_helpers::fbar_input(text, Functions::completions(word)).first;
      });
    };
    imgui_helpers::fbar_focus(static_cast<int64_t>(start.size()));
    for (int f = 0; f < 4; ++f) frame();
    for (int k = 0; k < downs; ++k) {
      io.AddKeyEvent(ImGuiKey_DownArrow, true);
      frame();
      io.AddKeyEvent(ImGuiKey_DownArrow, false);
      frame();
    }
    io.AddKeyEvent(ImGuiKey_Tab, true);
    frame();
    io.AddKeyEvent(ImGuiKey_Tab, false);
    frame();
    ImGui::DestroyContext();
    return text;
  };
  check("completion/Tab inserts the first", type_then_tab("=vl", 0) == "=VLOOKUP(");
  check("completion/Down then Tab", type_then_tab("=1+CO", 1) == "=1+COUNT(");
}

// Goal Seek writes the value that brings the formula to the goal, as an
// integer when one reaches it exactly and a float otherwise, as one
// undo step, and reports what it did or why it did nothing.
void test_goal_seek() {
  auto ls = empty_book();
  ls = Edit::commit_to(ls, S::CellRef{0, 0}, "3");
  ls = Edit::commit_to(ls, S::CellRef{1, 0}, "=A1*A1+1");
  const auto hit = GoalSeek::do_goal_seek(ls, "b1", " 50 ", "A1");
  check("goal seek/integer", src_at(hit.first, 0, 0) == "7");
  check("goal seek/message",
        hit.second == "A1 is now 7, which makes B1 50.");
  check("goal seek/undo",
        src_at(Edit::do_undo(hit.first), 0, 0) == "3");
  const auto near = GoalSeek::do_goal_seek(ls, "B1", "3", "A1");
  const S::Cell c = S::get_cell(near.first.ls_sheet, S::CellRef{0, 0});
  check("goal seek/float",
        std::holds_alternative<S::Cell::CFloat>(c.v()) &&
            std::fabs(std::get<S::Cell::CFloat>(c.v()).d_a0 - std::sqrt(2.0)) <
                1e-9);
  const auto miss = GoalSeek::do_goal_seek(ls, "B1", "0", "A1");
  check("goal seek/unreachable",
        src_at(miss.first, 0, 0) == "3" &&
            miss.second == "No value of A1 brings B1 to 0.");
  check("goal seek/needs a formula",
        GoalSeek::do_goal_seek(ls, "A1", "5", "B1").second ==
            "The cell to set must hold a formula.");
  check("goal seek/bad reference",
        GoalSeek::do_goal_seek(ls, "B", "5", "A1").first.ls_rev == ls.ls_rev);
}

// The tooltip over a cell showing #ERR traces the failure to its
// cause through the cells it passes; #PARSE and #FUEL cells say what
// the marker means, and a cell showing a value has none.
void test_cell_tips() {
  auto ls = empty_book();
  ls = Edit::commit_to(ls, S::CellRef{0, 0}, "=1/0");
  ls = Edit::commit_to(ls, S::CellRef{1, 0}, "=A1+1");
  ls = Edit::commit_to(ls, S::CellRef{2, 0}, "=SUM(A1:A3)");
  ls = Edit::commit_to(ls, S::CellRef{3, 0}, "=E1");
  ls = Edit::commit_to(ls, S::CellRef{4, 0}, "=D1");
  ls = Edit::commit_to(ls, S::CellRef{5, 0}, "=1+");
  ls = Edit::commit_to(ls, S::CellRef{6, 0}, "5");
  ls = Edit::commit_to(ls, S::CellRef{7, 0}, "=INDEX(A1:A3, 9, 1)");
  auto tip = [&](int64_t c) { return Render::cell_tip(ls, S::CellRef{c, 0}); };
  check("tips/division", tip(0) == "#ERR: division by zero in 1/0");
  check("tips/through a cell",
        tip(1) == "#ERR: via A1, division by zero in 1/0");
  check("tips/through a range",
        tip(2) == "#ERR: via A1, division by zero in 1/0");
  check("tips/cycle",
        tip(3) == "#ERR: via E1, a circular reference back to D1");
  check("tips/parse", tip(5).rfind("#PARSE: ", 0) == 0);
  check("tips/value", tip(6).empty());
  check("tips/outside",
        tip(7).rfind("#ERR: an argument outside its range in INDEX(", 0) == 0);
}

// The cell under the mouse is recorded as the grid draws it.
void test_hovered_cell() {
  begin_widget_context();
  ImGuiIO& io = ImGui::GetIO();
  ImVec2 at{0, 0};
  auto cells = [&] {
    imgui_helpers::selectable_cell(4, 7, false, false, "x");
    at = ImGui::GetItemRectMin();
  };
  widget_frame(cells);
  imgui_helpers::g_hover_set = false;
  io.AddMousePosEvent(at.x + 2.0f, at.y + 2.0f);
  widget_frame(cells);
  widget_frame(cells);
  const auto h = imgui_helpers::hovered_cell();
  check("hover/cell under the mouse",
        h.first && h.second.first == 4 && h.second.second == 7);
  ImGui::DestroyContext();
}

// The New Chart dialog's answers make a chart whose title and axis
// labels a save and load keep; a range is read in either corner order;
// a histogram counts the values in equal bins.
void test_new_chart() {
  using chart_helpers::histogram_counts;
  check("histogram/bins",
        histogram_counts({1, 2, 2, 3, 9}, 4) == std::vector<int64_t>{3, 1, 0, 1});
  check("histogram/equal values",
        histogram_counts({5, 5}, 3) == std::vector<int64_t>{2});

  const auto r = Parser::parse_range_text(" c5:a1 ");
  check("range text/corners",
        r.has_value() && S::cell_col_of(r->first) == 0 &&
            S::cell_row_of(r->first) == 0 && S::cell_col_of(r->second) == 2 &&
            S::cell_row_of(r->second) == 4);
  check("range text/one cell", Parser::parse_range_text("B2").has_value());
  check("range text/malformed",
        !Parser::parse_range_text("A1:").has_value() &&
            !Parser::parse_range_text("zz").has_value());

  auto ls = empty_book();
  const auto made = Edit::do_add_chart(ls, "A1:A3", Charts::chart_kind_of_z(5),
                                       "Sales\\n", "Month", "Units");
  check("chart/added", made.has_value());
  if (!made.has_value()) return;
  auto back = SaveLoad::load_text(State::initial_loop_state,
                                  SaveLoad::build_save_string(*made), "t.txt");
  std::vector<Chart> cs;
  list_helpers::list_to_vec(back.ls_charts, cs);
  check("chart/kept by a save",
        !cs.empty() && cs[0].chart_kind == ChartKind::e_CHARTHISTOGRAM &&
            cs[0].chart_title == "Sales\\n" && cs[0].chart_xlabel == "Month" &&
            cs[0].chart_ylabel == "Units");
  std::vector<Chart> before, undone;
  list_helpers::list_to_vec(ls.ls_charts, before);
  list_helpers::list_to_vec(Edit::do_undo(*made).ls_charts, undone);
  check("chart/undo", undone.size() == before.size());
  check("chart/bad range",
        !Edit::do_add_chart(ls, "nowhere", Charts::chart_kind_of_z(0), "", "", "")
             .has_value());
}

// The pages follow the paper: 100 rows take three US Letter or A4
// pages and two US Legal ones; the Print Preview window draws them.
void test_print_preview() {
  namespace P = prefs_helpers;
  check("paper/pref", P::parse("paper=1\n").paper == 1 &&
                          P::parse("paper=3\n").paper == 0);
  auto ls = empty_book();
  for (int64_t r = 0; r < 100; ++r)
    ls = Edit::commit_to(ls, S::CellRef{0, r}, std::to_string(r));
  auto pages = [&](int64_t w, int64_t h) {
    std::vector<pdf_helpers::PdfPageEntries> ps;
    list_helpers::list_to_vec(Render::pdf_pages_on(w, h, ls), ps);
    return ps.size();
  };
  check("pages/letter", pages(612, 792) == 3);
  check("pages/a4", pages(595, 842) == 3);
  check("pages/legal", pages(612, 1008) == 2);

  begin_widget_context();
  pdf_helpers::set_preview_open(true);
  const auto all = Render::pdf_pages_on(612, 792, ls);
  widget_frame([&] {});
  ImGui::GetIO().DeltaTime = 1.0f / 60.0f;
  ImGui::NewFrame();
  pdf_helpers::print_preview(all, 612, 792);
  ImGui::Render();
  check("preview/window", pdf_helpers::preview_open() &&
                              ImGui::FindWindowByName("Print Preview") != nullptr);
  pdf_helpers::set_preview_open(false);
  ImGui::DestroyContext();
}

// A comment joins the active cell's thread as one undo step, keeps its
// author, time and text through a save and load, moves with an
// inserted row, shows in the cell's tooltip, and goes with Delete
// Comments.
void test_comments() {
  using Entry = std::pair<std::pair<std::string, int64_t>, std::string>;
  auto thread = [](const loop_state& l, int64_t c, int64_t r) {
    std::vector<Entry> v;
    list_helpers::list_to_vec(Comments::thread_of(l.ls_comments, S::CellRef{c, r}), v);
    return v;
  };
  auto ls = State::select_cell(empty_book(), S::CellRef{1, 1});
  ls = Edit::do_add_comment(ls, "alice", 93840, "first\nline two");
  ls = Edit::do_add_comment(ls, "bob", 93900, "re:\tok in C:\\data\\n");
  ls = Edit::do_add_comment(ls, "carol", 93960, "   ");
  const auto t = thread(ls, 1, 1);
  check("comments/thread", t.size() == 2 && t[0].first.first == "alice" &&
                               t[1].first.second == 93900);
  check("comments/tooltip",
        Render::cell_tip(ls, S::CellRef{1, 1}) ==
            "alice, 1970-01-02 02:04 UTC: first\nline two\n"
            "bob, 1970-01-02 02:05 UTC: re:\tok in C:\\data\\n");
  auto back = SaveLoad::load_text(State::initial_loop_state,
                                  SaveLoad::build_save_string(ls), "t.txt");
  check("comments/kept by a save", thread(back, 1, 1) == t);
  check("comments/undo", thread(Edit::do_undo(ls), 1, 1).size() == 1);
  auto moved = Edit::do_insert_row(State::select_cell(ls, S::CellRef{0, 0}));
  check("comments/move with a row",
        thread(moved, 1, 2) == t && thread(moved, 1, 1).empty());
  check("comments/delete",
        thread(Edit::do_delete_comments(ls), 1, 1).empty());
}

// A column filter hides the rows whose cell in the column shows a
// hidden text; the filter popup lists the column's distinct texts in
// order; switching sheets clears the filters.
void test_column_filters() {
  auto ls = empty_book();
  const char* texts[] = {"x", "y", "x", "z"};
  for (int64_t r = 0; r < 4; ++r)
    ls = Edit::commit_to(ls, S::CellRef{0, r}, texts[r]);
  ls = Edit::commit_to(ls, S::CellRef{1, 5}, "1");
  std::vector<std::string> vals;
  list_helpers::list_to_vec(Render::column_values(ls, 0), vals);
  check("filter/values", vals == std::vector<std::string>{"", "x", "y", "z"});
  auto hide = List<std::string>::cons("x", List<std::string>::nil());
  auto filtered = State::set_filters(ls, Filter::set_filter(ls.ls_filters, 0, hide));
  std::vector<unsigned int> rows;
  list_helpers::list_to_vec(Render::visible_rows(filtered, 200), rows);
  check("filter/rows",
        rows.size() == 198 && rows[0] == 1 && rows[1] == 3 && rows[2] == 4);
  check("filter/marked", Filter::filtered(filtered.ls_filters, 0) &&
                             !Filter::filtered(filtered.ls_filters, 1));
  std::vector<unsigned int> all;
  list_helpers::list_to_vec(Render::visible_rows(ls, 200), all);
  check("filter/none", all.size() == 200);
  check("filter/cleared by a sheet switch",
        !Filter::filtered(Edit::switch_to_sheet(filtered, 3).ls_filters, 0));
  check("filter/split", imgui_helpers::split_unit("a\x1f\x1f" "b\x1f") ==
                            std::vector<std::string>{"a", "", "b"});
}

// Dragging the fill handle onto a cell below the selection fills down
// to it, continuing a series; the drop is reported as the cell under
// the mouse when the button comes up.
void test_autofill() {
  auto ls = empty_book();
  ls = Edit::commit_to(ls, S::CellRef{0, 2}, "5");
  ls = Edit::commit_to(ls, S::CellRef{0, 3}, "7");
  ls = State::select_rect(ls, S::CellRef{0, 2}, S::CellRef{0, 3});
  const auto filled = RangeOps::do_autofill(ls, S::CellRef{0, 5});
  check("autofill/series", src_at(filled, 0, 4) == "9" && src_at(filled, 0, 5) == "11");
  check("autofill/undo", src_at(Edit::do_undo(filled), 0, 4).empty());

  begin_widget_context();
  ImGuiIO& io = ImGui::GetIO();
  ImVec2 handle{0, 0}, below{0, 0};
  std::pair<bool, std::pair<int64_t, int64_t>> drop{};
  auto cells = [&] {
    imgui_helpers::selectable_cell(0, 0, true, false, "5");
    imgui_helpers::fill_handle();
    handle = ImVec2(imgui_helpers::g_last_cell_max.x - 2.0f,
                    imgui_helpers::g_last_cell_max.y - 2.0f);
    imgui_helpers::selectable_cell(0, 1, false, false, "");
    below = ImVec2((imgui_helpers::g_last_cell_min.x + imgui_helpers::g_last_cell_max.x) / 2,
                   (imgui_helpers::g_last_cell_min.y + imgui_helpers::g_last_cell_max.y) / 2);
    drop = imgui_helpers::fill_drop();
  };
  widget_frame(cells);
  io.AddMousePosEvent(handle.x, handle.y);
  widget_frame(cells);
  io.AddMouseButtonEvent(ImGuiMouseButton_Left, true);
  widget_frame(cells);
  check("autofill/drag started", imgui_helpers::g_fill_drag);
  io.AddMousePosEvent(below.x, below.y);
  widget_frame(cells);
  io.AddMouseButtonEvent(ImGuiMouseButton_Left, false);
  imgui_helpers::g_hover_set = false;
  widget_frame(cells);
  check("autofill/drop on the cell below",
        drop.first && drop.second.first == 0 && drop.second.second == 1);
  ImGui::DestroyContext();
}

// LEN, SUBSTR, FIND and REPLACE count UTF-8 characters, and SUBSTR
// never cuts a character in two.
void test_utf8_text() {
  auto ls = empty_book();
  ls = Edit::commit_to(ls, S::CellRef{0, 0}, "h\xC3\xA9llo \xE2\x82\xAC");
  auto value = [&](const std::string& f) {
    auto l = Edit::commit_to(ls, S::CellRef{1, 0}, f);
    return Render::shown_at(l, 1, 0);
  };
  check("utf8/len", value("=LEN(A1)") == "7");
  check("utf8/substr", value("=SUBSTR(A1, 1, 4)") == "\xC3\xA9llo");
  check("utf8/substr past a multibyte", value("=SUBSTR(A1, 6, 1)") == "\xE2\x82\xAC");
  check("utf8/find", value("=FIND(\"l\", A1)") == "3");
  check("utf8/replace", value("=REPLACE(A1, 2, 1, \"e\")") == "hello \xE2\x82\xAC");
}

// PV, FV and PMT match the standard annuity formulas, IRR finds the
// rate at which the cashflows' net present value is zero, and the
// formulas print back as written, with IRR's guess shown.
void test_financial() {
  auto ls = empty_book();
  const char* flows[] = {"-100", "30", "40", "50"};
  for (int64_t r = 0; r < 4; ++r)
    ls = Edit::commit_to(ls, S::CellRef{0, r}, flows[r]);
  auto number = [&](const std::string& f) {
    auto l = Edit::commit_to(ls, S::CellRef{2, 0}, f);
    const auto r = S::eval_cell(S::DEFAULT_FUEL, l.ls_sheet, S::CellRef{2, 0});
    return std::holds_alternative<S::EvalResult::EFVal>(r.v())
               ? std::get<S::EvalResult::EFVal>(r.v()).d_a0
               : std::nan("");
  };
  auto near = [](double a, double b) { return std::fabs(a - b) < 1e-6; };
  check("finance/pmt", near(number("=PMT(0.05, 10, 1000)"), -129.5045749654567));
  check("finance/pmt due", near(number("=PMT(0.05, 10, 1000, 0, 1)"), -123.3376904432921));
  check("finance/pv", near(number("=PV(0.05, 10, -100)"), 772.1734929184818));
  check("finance/fv", near(number("=FV(0.05, 10, -100)"), 1257.789253554884));
  check("finance/zero rate", near(number("=PMT(0, 12, 1200)"), -100.0));
  const double r = number("=IRR(A1:A4)");
  const double npv = -100 + 30 / (1 + r) + 40 / std::pow(1 + r, 2) + 50 / std::pow(1 + r, 3);
  check("finance/irr", !std::isnan(r) && std::fabs(npv) < 1e-6);
  check("finance/periods whole", std::isnan(number("=PMT(0.05, 2.5, 1000)")));
  auto printed = [&](const std::string& f) {
    return src_at(Edit::commit_to(ls, S::CellRef{2, 0}, f), 2, 0);
  };
  check("finance/print", printed("=PMT(0.05,10,1000)") == "=PMT(0.05,10,1000)" &&
                             printed("=FV(0.05,10,-100,0,1)") == "=FV(0.05,10,-100,0,1)" &&
                             printed("=IRR(A1:A4)") == "=IRR(A1:A4,0.1)");
  auto flat = Edit::commit_to(ls, S::CellRef{0, 0}, "100");
  flat = Edit::commit_to(flat, S::CellRef{2, 0}, "=IRR(A1:A4)");
  check("finance/irr without a rate",
        Render::cell_tip(flat, S::CellRef{2, 0}) ==
            "#ERR: no rate found for IRR(A1:A4,0.1)");
}

// Format Cells gives every selected cell the format chosen, as one
// undo step; the dialog opens holding a format and gives it back on
// Enter; a right-click on a grid cell is reported for the dialog.
void test_format_cells() {
  auto ls = empty_book();
  ls = Edit::commit_to(ls, S::CellRef{1, 1}, "2.5");
  ls = State::select_rect(ls, S::CellRef{0, 0}, S::CellRef{1, 1});
  auto done = RangeOps::do_format_cells(ls, true, 0xFF0000, true, 2, 1, 3);
  const auto f = Formatting::lookup_format(done.ls_formats, S::CellRef{1, 1});
  check("format cells/fields", f.fmt_bold && f.fmt_color_rgb == 0xFF0000 && f.fmt_border);
  check("format cells/digits", Render::shown_at(done, 1, 1) == "2.500");
  check("format cells/undo",
        !Formatting::lookup_format(Edit::do_undo(done).ls_formats, S::CellRef{1, 1}).fmt_bold);

  begin_widget_context();
  ImGuiIO& io = ImGui::GetIO();
  modal_helpers::format_cells_open(true, 0x00FF00, false, 1, 3, 2);
  std::pair<bool, std::pair<bool, std::pair<int64_t, std::pair<bool,
      std::pair<int64_t, std::pair<int64_t, int64_t>>>>>> got{};
  for (int k = 0; k < 6; ++k) {
    if (k == 3) io.AddKeyEvent(ImGuiKey_Enter, true);
    if (k == 4) io.AddKeyEvent(ImGuiKey_Enter, false);
    widget_frame([&] {
      const auto r = modal_helpers::format_cells();
      if (r.first) got = r;
    });
  }
  check("format cells/dialog",
        got.first && got.second.first && got.second.second.first == 0x00FF00 &&
            !got.second.second.second.first &&
            got.second.second.second.second.first == 1 &&
            got.second.second.second.second.second.first == 3);
  ImVec2 at{0, 0};
  auto cells = [&] {
    imgui_helpers::selectable_cell(6, 9, false, false, "x");
    at = ImGui::GetItemRectMin();
  };
  widget_frame(cells);
  io.AddMousePosEvent(at.x + 2.0f, at.y + 2.0f);
  widget_frame(cells);
  io.AddMouseButtonEvent(ImGuiMouseButton_Right, true);
  widget_frame(cells);
  io.AddMouseButtonEvent(ImGuiMouseButton_Right, false);
  const auto ctx = imgui_helpers::cell_context();
  check("format cells/right-click",
        ctx.first && ctx.second.first == 6 && ctx.second.second == 9);
  ImGui::DestroyContext();
}

// On a protected sheet the unlocked cells take new contents and the
// locked ones refuse them with a notice, as do format, row and sort
// edits; protection is per sheet, lifted by the same toggle, and kept
// with the unlocked cells by a save and load.
void test_protection() {
  const S::CellRef a1{0, 0}, b1{1, 0}, c1{2, 0};
  auto ls = empty_book();
  ls = Edit::commit_to(ls, a1, "5");
  ls = Edit::commit_to(ls, b1, "=A1*2");
  ls = RangeOps::do_set_locked(false, State::select_cell(ls, a1));
  check("protect/unlocked",
        !Formatting::lookup_format(ls.ls_formats, a1).fmt_locked &&
            Formatting::lookup_format(ls.ls_formats, b1).fmt_locked);
  ls = State::do_toggle_protect(ls);
  check("protect/on", State::sheet_protected(ls) &&
                          std::holds_alternative<std::remove_reference_t<
                              decltype(ls.ls_undo)>::Nil>(ls.ls_undo.v()));
  const auto typed = Edit::commit_to(ls, a1, "7");
  check("protect/unlocked cell takes input",
        src_at(typed, 0, 0) == "7" && Render::shown_at(typed, 1, 0) == "14" &&
            typed.ls_notice.empty());
  const auto refused = Edit::commit_to(ls, b1, "9");
  check("protect/locked cell refuses",
        src_at(refused, 1, 0) == "=A1*2" && !refused.ls_notice.empty());
  const auto bad = Edit::commit_to(ls, b1, "=1+");
  check("protect/no pending input on a locked cell",
        !State::lookup_edit(bad.ls_edit_buf, b1).has_value());
  const auto both = RangeOps::do_clear_selection(State::select_rect(ls, a1, b1));
  check("protect/clear over a locked cell",
        src_at(both, 0, 0) == "5" && src_at(both, 1, 0) == "=A1*2");
  const auto one = State::select_cell(ls, a1);
  check("protect/clear an unlocked cell",
        src_at(RangeOps::do_clear_selection(one), 0, 0).empty());
  const auto empty_locked =
      RangeOps::do_clear_selection(State::select_rect(ls, a1, S::CellRef{0, 3}));
  check("protect/empty locked cells may stay empty",
        src_at(empty_locked, 0, 0).empty());
  check("protect/format refused",
        !Formatting::lookup_format(RangeOps::do_toggle_bold(one).ls_formats, a1).fmt_bold &&
            !RangeOps::do_toggle_bold(one).ls_notice.empty());
  check("protect/insert row refused", src_at(Edit::do_insert_row(one), 0, 0) == "5");
  check("protect/unlock refused",
        Formatting::lookup_format(
            RangeOps::do_set_locked(false, State::select_cell(ls, c1)).ls_formats, c1)
            .fmt_locked);
  check("protect/per sheet", !State::sheet_protected(Edit::switch_to_sheet(ls, 2)));
  check("protect/notice cleared", SaveLoad::clear_notice(refused).ls_notice.empty());
  const auto back = SaveLoad::load_text(State::initial_loop_state,
                                        SaveLoad::build_save_string(ls), "t.txt");
  check("protect/save and load",
        State::sheet_protected(back) &&
            !Formatting::lookup_format(back.ls_formats, a1).fmt_locked &&
            Formatting::lookup_format(back.ls_formats, b1).fmt_locked);
  const auto off = State::do_toggle_protect(ls);
  check("protect/off", !State::sheet_protected(off) &&
                           src_at(Edit::commit_to(off, b1, "9"), 1, 0) == "9");
}

// A conditional formatting rule styles the cells of its range on its
// own sheet whose value meets its condition, numbers as numbers and
// text in either case, the first rule met winning; rules move with an
// inserted row, survive a save and load, go with Delete and come back
// with undo, reach the HTML export, and are added from the dialog.
void test_conditional_formats() {
  auto ls = empty_book();
  ls = Edit::commit_to(ls, S::CellRef{0, 0}, "150");
  ls = Edit::commit_to(ls, S::CellRef{0, 1}, "50");
  ls = Edit::commit_to(ls, S::CellRef{0, 2}, "Overdue");
  ls = Edit::commit_to(ls, S::CellRef{0, 3}, "=A1/0");
  ls = Edit::commit_to(ls, S::CellRef{0, 5}, "1.5");
  ls = Edit::do_add_cond(ls, "A1:A6", 0, "100", 0xC00000, 0, true);
  ls = Edit::do_add_cond(ls, "A1:A6", 6, " DUE ", 0, 0xFFE080, false);
  ls = Edit::do_add_cond(ls, "A6", 1, "1.5", 0x0000FF, 0, false);
  auto style = [](const loop_state& l, int64_t r) {
    return State::cell_style_at(l, S::CellRef{0, r}, Render::shown_at(l, 0, r), 0,
                                false);
  };
  check("cond/number above",
        style(ls, 0).st_color == 0xC00000 && style(ls, 0).st_bold);
  check("cond/number below", style(ls, 1).st_color == 0 && !style(ls, 1).st_bold &&
                                 style(ls, 1).st_fill == 0);
  check("cond/text contains",
        style(ls, 2).st_fill == 0xFFE080 && style(ls, 2).st_color == 0);
  check("cond/error and empty meet nothing",
        style(ls, 3).st_color == 0 && style(ls, 3).st_fill == 0 &&
            style(ls, 4).st_color == 0);
  check("cond/float at least", style(ls, 5).st_color == 0x0000FF);
  check("cond/own sheet only",
        State::cell_style_at(Edit::switch_to_sheet(ls, 2), S::CellRef{0, 0}, "150", 0,
                             false)
                .st_color == 0);
  const std::string listed =
      "A1:A6 > 100, text #c00000, bold\nA1:A6 contains  DUE , fill #ffe080\n"
      "A6:A6 >= 1.5, text #0000ff";
  check("cond/listed",
        Html::rules_text(Conditional::rules_of_sheet(ls.ls_cond, 0)) == listed);
  const auto moved = Edit::do_insert_row(State::select_cell(ls, S::CellRef{0, 0}));
  check("cond/moves with a row", style(moved, 1).st_color == 0xC00000 &&
                                     style(moved, 0).st_color == 0);
  const auto back = SaveLoad::load_text(State::initial_loop_state,
                                        SaveLoad::build_save_string(ls), "t.txt");
  check("cond/saved",
        Html::rules_text(Conditional::rules_of_sheet(back.ls_cond, 0)) == listed);
  const auto del = Edit::do_delete_cond(ls, 0);
  check("cond/delete", style(del, 0).st_color == 0 && style(del, 2).st_fill == 0xFFE080);
  check("cond/undo", style(Edit::do_undo(del), 0).st_color == 0xC00000);
  check("cond/bad range",
        !Edit::do_add_cond(ls, "nowhere", 0, "1", 1, 0, false).ls_notice.empty());
  check("cond/html", Html::to_html(ls).find("background-color:#ffe080;") !=
                         std::string::npos);

  begin_widget_context();
  ImGuiIO& io = ImGui::GetIO();
  modal_helpers::open_with("Conditional Formatting", "B2:B9");
  std::pair<int64_t, modal_helpers::CondRuleFields> got{0, {}};
  bool open = false;
  for (int f = 0; f < 6; ++f) {
    if (f == 2) {
      std::snprintf(modal_helpers::g_cond.value, sizeof modal_helpers::g_cond.value,
                    "%s", "7");
      modal_helpers::g_cond.op = 4;
    }
    if (f == 3) io.AddKeyEvent(ImGuiKey_Enter, true);
    if (f == 4) io.AddKeyEvent(ImGuiKey_Enter, false);
    widget_frame([&] {
      const auto r = modal_helpers::cond_editor("A1:A6 > 100");
      if (r.first != 0) got = r;
      open = open || ImGui::IsPopupOpen("Conditional Formatting");
    });
  }
  check("cond/dialog opens", open);
  check("cond/dialog adds",
        got.first == 1 && got.second.first == "B2:B9" &&
            got.second.second.first == 4 && got.second.second.second.first == "7");
  ImGui::DestroyContext();
}

// The opener the link tests put in place of the system's: it records
// the URL it is given.
std::string g_opened;
bool record_open(const std::string& url) {
  g_opened = url;
  return true;
}

// Text that spells a link commits as a link cell: the cell shows its
// label, reads as that text in formulas, prints back to the text that
// makes it, survives a save and load, exports its label to CSV and an
// anchor to HTML, and hands its URL to the opener on a Ctrl+click.
void test_links() {
  const std::string url = "https://example.com/?a=1&b=2";
  auto ls = empty_book();
  ls = Edit::commit_to(ls, S::CellRef{0, 0}, "Docs <" + url + ">");
  ls = Edit::commit_to(ls, S::CellRef{1, 0}, " https://example.com ");
  ls = Edit::commit_to(ls, S::CellRef{2, 0}, "=CONCAT(A1, \"!\")");
  ls = Edit::commit_to(ls, S::CellRef{3, 0}, "=LEN(B1)");
  ls = Edit::commit_to(ls, S::CellRef{4, 0}, "javascript:alert(1)");
  const S::Cell a1 = S::get_cell(ls.ls_sheet, S::CellRef{0, 0});
  check("links/labelled",
        std::holds_alternative<S::Cell::CHyperlink>(a1.v()) &&
            std::get<S::Cell::CHyperlink>(a1.v()).d_a0 == "Docs" &&
            std::get<S::Cell::CHyperlink>(a1.v()).d_a1 == url);
  check("links/bare", src_at(ls, 1, 0) == "https://example.com");
  check("links/source", src_at(ls, 0, 0) == "Docs <" + url + ">");
  check("links/shows label", Render::shown_at(ls, 0, 0) == "Docs");
  check("links/reads as text", Render::shown_at(ls, 2, 0) == "Docs!" &&
                                   Render::shown_at(ls, 3, 0) == "19");
  check("links/other schemes are text",
        std::holds_alternative<S::Cell::CStr>(
            S::get_cell(ls.ls_sheet, S::CellRef{4, 0}).v()));
  check("links/label no text makes",
        State::show_cell(S::Cell::chyperlink("=x", "https://example.com")) ==
            "=\"=x\"");
  check("links/tip", Render::cell_tip(ls, S::CellRef{0, 0}) ==
                         url + "\nCtrl+click to open");
  check("links/csv", Csv::to_csv(ls.ls_sheet) ==
                         "Docs,https://example.com,Docs!,19,javascript:alert(1)\n");
  check("links/html",
        Html::to_html(ls).find(
            "<td><a href=\"https://example.com/?a=1&amp;b=2\">Docs</a></td>") !=
            std::string::npos);
  const auto back = SaveLoad::load_text(State::initial_loop_state,
                                        SaveLoad::build_save_string(ls), "t.txt");
  check("links/save and load", src_at(back, 0, 0) == "Docs <" + url + ">" &&
                                   src_at(back, 1, 0) == "https://example.com");

  using imgui_helpers::url_openable;
  check("links/openable", url_openable("https://a.b") &&
                              url_openable("HTTP://a") &&
                              url_openable("mailto:x@y.z"));
  check("links/not openable",
        !url_openable("https://") && !url_openable("javascript:x") &&
            !url_openable("file:///etc/passwd") &&
            !url_openable("https://a b") && !url_openable("-https://a") &&
            !url_openable("https://a\n") && !url_openable("https://a>"));

  imgui_helpers::g_open_url_hook = record_open;
  check("links/opener", imgui_helpers::open_url(url) && g_opened == url);
  check("links/refused URL not opened",
        !imgui_helpers::open_url("javascript:alert(1)") && g_opened == url);
  imgui_helpers::g_open_url_hook = nullptr;

  begin_widget_context();
  ImGuiIO& io = ImGui::GetIO();
  ImVec2 at{0, 0};
  bool hit = false;
  auto cells = [&] {
    imgui_helpers::selectable_cell_formatted(0, 0, false, false, "Docs",
                                             false, 0x3366CC, false, 0);
    at = imgui_helpers::g_last_cell_min;
    if (imgui_helpers::cell_link()) hit = true;
  };
  widget_frame(cells);
  check("links/text placed",
        imgui_helpers::g_last_text_max.x > imgui_helpers::g_last_text_min.x);
  io.AddMousePosEvent(at.x + 4.0f, at.y + 4.0f);
  widget_frame(cells);
  io.AddMouseButtonEvent(ImGuiMouseButton_Left, true);
  widget_frame(cells);
  io.AddMouseButtonEvent(ImGuiMouseButton_Left, false);
  widget_frame(cells);
  check("links/plain click", !hit);
  io.AddKeyEvent(ImGuiMod_Ctrl, true);
  widget_frame(cells);
  check("links/hand", ImGui::GetMouseCursor() == ImGuiMouseCursor_Hand);
  io.AddMouseButtonEvent(ImGuiMouseButton_Left, true);
  widget_frame(cells);
  check("links/ctrl+click", hit);
  io.AddMouseButtonEvent(ImGuiMouseButton_Left, false);
  io.AddKeyEvent(ImGuiMod_Ctrl, false);
  widget_frame(cells);
  ImGui::DestroyContext();
}

// The centre of tab [k] of the first tab bar, as laid out last frame;
// a new tab bar has its tabs laid out from its second frame on.
ImVec2 tab_centre(int k) {
  ImGuiTabBar* tb = ImGui::GetCurrentContext()->TabBars.GetByIndex(0);
  const ImGuiTabItem& t = tb->Tabs[k];
  return ImVec2(tb->BarRect.Min.x + t.Offset + t.Width / 2,
                (tb->BarRect.Min.y + tb->BarRect.Max.y) / 2);
}

// A right-click on a sheet tab is reported with the tab's index, and
// a prompt opened with text starts with it and commits it on Enter.
void test_tab_context_and_prompt() {
  begin_widget_context();
  ImGuiIO& io = ImGui::GetIO();
  imgui_helpers::TabBarResult r{};
  auto tabs = [&] {
    r = imgui_helpers::tab_bar_select("sheets", State::default_sheet_names, 0);
  };
  widget_frame(tabs);
  widget_frame(tabs);
  check("tabs/selected", r.first.first == 0 && !r.first.second.first);
  io.AddMousePosEvent(tab_centre(2).x, tab_centre(2).y);
  widget_frame(tabs);
  io.AddMouseButtonEvent(ImGuiMouseButton_Right, true);
  widget_frame(tabs);
  check("tabs/right-click", r.first.first == 0 && r.first.second.first &&
                                r.first.second.second == 2);
  io.AddMouseButtonEvent(ImGuiMouseButton_Right, false);
  widget_frame(tabs);
  check("tabs/right-click once", !r.first.second.first);

  modal_helpers::open_with("Rename Sheet", "Budget");
  std::pair<bool, std::string> got{false, ""};
  for (int f = 0; f < 6; ++f) {
    if (f == 3) io.AddKeyEvent(ImGuiKey_Enter, true);
    if (f == 4) io.AddKeyEvent(ImGuiKey_Enter, false);
    widget_frame([&] {
      auto p = modal_helpers::text_prompt("Rename Sheet", "New name");
      if (p.first) got = p;
    });
  }
  check("prompt/prefilled text committed on Enter",
        got.first && got.second == "Budget");
  ImGui::DestroyContext();
}

// A tab order is read as the one move that made it; a drag of a tab
// is reported as that move once the button is up, and the tab bar
// then shows its tabs in the submitted order again.
void test_tab_drag() {
  using imgui_helpers::single_move;
  using Move = std::pair<bool, std::pair<int64_t, int64_t>>;
  check("tab order/unmoved", !single_move({0, 1, 2, 3}).first);
  check("tab order/right", single_move({1, 2, 0, 3}) == Move{true, {0, 2}});
  check("tab order/left", single_move({0, 3, 1, 2}) == Move{true, {3, 1}});
  check("tab order/swap", single_move({1, 0}) == Move{true, {1, 0}});
  check("tab order/not one move", !single_move({2, 1, 0}).first);

  begin_widget_context();
  ImGuiIO& io = ImGui::GetIO();
  imgui_helpers::TabBarResult r{};
  auto tabs = [&] {
    r = imgui_helpers::tab_bar_select("sheets", State::default_sheet_names, 0);
  };
  widget_frame(tabs);
  widget_frame(tabs);
  ImGuiTabBar* tb = ImGui::GetCurrentContext()->TabBars.GetByIndex(0);
  std::vector<ImGuiID> before;
  for (const ImGuiTabItem& t : tb->Tabs) before.push_back(t.ID);
  const ImVec2 start = tab_centre(0);
  const ImVec2 end = tab_centre(2);
  io.AddMousePosEvent(start.x, start.y);
  widget_frame(tabs);
  io.AddMouseButtonEvent(ImGuiMouseButton_Left, true);
  widget_frame(tabs);
  bool moved_while_held = false;
  for (float x = start.x + 20.0f; x < end.x + 20.0f; x += 20.0f) {
    io.AddMousePosEvent(std::min(x, end.x), start.y);
    widget_frame(tabs);
    moved_while_held = moved_while_held || r.second.first;
  }
  check("tab drag/shown moved while held", tb->Tabs[2].ID == before[0]);
  check("tab drag/no move while held", !moved_while_held);
  io.AddMouseButtonEvent(ImGuiMouseButton_Left, false);
  widget_frame(tabs);
  check("tab drag/move reported", r.second == Move{true, {0, 2}});
  bool restored = true;
  for (int k = 0; k < tb->Tabs.Size; ++k)
    restored = restored && tb->Tabs[k].ID == before[static_cast<size_t>(k)];
  check("tab drag/order restored", restored);
  widget_frame(tabs);
  check("tab drag/reported once", !r.second.first);
  ImGui::DestroyContext();
}

}  // namespace

int main() {
  test_literals_and_empties();
  test_arith_basic();
  test_div_mod_zero_neg_pow();
  test_comparisons_and_if();
  test_iferr();
  test_deep_nesting();
  test_long_ref_chain();
  test_cycles();
  test_saturation();
  test_aggregations();
  test_aggregation_with_holes();
  test_count_counta();
  test_if_aggregates();
  test_var_stdev();
  test_csv_import();
  test_string_funcs();
  test_order_stats_npv();
  test_lookups();
  test_string_coercion();
  test_dates();
  test_nfdate_format();
  test_boolean_ops();
  test_string_ops();
  test_correspondence_corpus();
  test_parser_extra();
  test_workbook_invariants();
  test_coercions();
  test_nan_policy();
  test_wall_clock();
  test_rand_determinism();
  test_validation_rules();
  test_print_round_trip();
  test_grid_edits();
  test_save_load_round_trip();
  test_exports();
  test_range_selection();
  test_range_ops();
  test_clipboard_blocks();
  test_prefs();
  test_column_widths();
  test_tab_context_and_prompt();
  test_tab_drag();
  test_column_drag();
  test_function_catalogue();
  test_function_picker();
  test_fbar_completion();
  test_goal_seek();
  test_cell_tips();
  test_hovered_cell();
  test_new_chart();
  test_print_preview();
  test_comments();
  test_column_filters();
  test_autofill();
  test_utf8_text();
  test_financial();
  test_format_cells();
  test_links();
  test_protection();
  test_conditional_formats();

  std::printf("\n=== torture_test summary ===\n");
  std::printf("PASS: %d\n", passes);
  std::printf("FAIL: %d\n", fails);
  return fails == 0 ? 0 : 1;
}
