import SpinelSem.SpecSupport
import SpinelSem.FromRuby.RangeLastSpec
import SpinelSem.RangeLastLemmas

/-!
# tests/programs/range_last_spec.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`RangeLastSpec.Code.<メソッド名>`）と、
それが評価器と一致すること（`RangeLastSpec.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/RangeLastSpec.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.RangeLastSpec

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/range_last_spec.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel RangeLastSpec.program =
      { stdout := "[8, 9, 10]\n[1, 2]\n[]\n[]\n[3, 4]\n[3, 4, 5, 6]\n[]\n[3, 4, 5]\n[-2, -1]\n[]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 段階100: `Range#first(n)`・`last(n)`

docs/decisions/2026-12-05-range-last.md。補題は `lean/SpinelSem/RangeLastLemmas.lean`。

- `tail_call`: `tail(n, k)` は `1..n` の値の列の末尾の `k` 個の新しい配列
- `head_call`: `head(a, b, k)` は `a...b` の値の列の先頭の `k` 個の新しい配列
- `upto_last_call`: `upto_last(b, k)` は `b - k + 1` から `b` までの `k` 個の新しい配列
-/

/-- **`tail(n, k)` の仕様**: `(1..n).last(k)` は `1..n` の値の列の末尾の `k` 個（`k` が長さより大きければ全部）の新しい配列。
状態はヒープの末尾が伸びるだけ。`k` は long に収まり、集める個数は `2^24` と繰り返しの上限より小さく、Spinel モードでは `n` と
`n - k` が int64 に収まること。 -/
theorem tail_call (ms : Methods) (hf : ms.find? "tail" = some RangeLastSpec.«tail») (hms : NoDef ms "Range#last") (n : Int)
    (kk k : Nat) (c : Ctx) (st : St) (hk : kk ≤ 9223372036854775807) (hfn : Fits c.mode n) (hfs : Fits c.mode (n - kk))
    (hcnt : min kk (rangeLen 1 n false) < 16777216) (hfuel : min kk (rangeLen 1 n false) < c.fuel) :
    table ms (k + 2) "tail" [.int n, .int kk] c st =
      (.ok (.ref "Array" st.heap.length),
        { st with heap := st.heap ++ [.arr ((rangeVals 1 n false).drop (rangeLen 1 n false - kk))] }) := by
  have h := table_call (k := k + 1) (c := c) (st := st) (m := RangeLastSpec.«tail») (vs := [.int n, .int kk])
    (st2 := { st with env := [("n", .int n), ("k", .int kk)], heap := st.heap ++ [.arr ((rangeVals 1 n false).drop (rangeLen 1 n false - kk))] })
    (v := .ref "Array" st.heap.length) hf rfl (by
      rw [RangeLastSpec.Code.«tail_eq»]
      have hp : RangeLastSpec.«tail».params = ["n", "k"] := rfl
      have hc1 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
      simp only [RangeLastSpec.Code.«tail», hp, RubyM.bind_run, var_run, lit_run hc1, bindO_ok, List.zip_cons_cons,
        List.zip_nil_left]
      have hln : Env.lookup [("n", Value.int n), ("k", Value.int kk)] "n" = .int n := by simp [Env.lookup_cons]
      have hlk : Env.lookup [("n", Value.int n), ("k", Value.int kk)] "k" = .int kk := by simp [Env.lookup_cons]
      rw [hln, rangeM_run, bindO_ok, hlk]
      have hfb : enumFallback "Range" "last" false = true := by decide
      simp only [dispatch, dispatchO, hfb, ite_true]
      exact range_last_call hms hk (by simpa using hfn) (by simpa using hfs) hcnt hfuel)
  rw [h]

/-- **`head(a, b, k)` の仕様**（`0 <= k < 2^24`）: `(a...b).first(k)` は `a...b` の値の列の先頭の `k` 個（`k` が長さより大きければ
全部）の新しい配列。状態はヒープの末尾が伸びるだけ。Range の長さは繰り返しの上限より小さいこと。 -/
theorem head_call (ms : Methods) (hf : ms.find? "head" = some RangeLastSpec.«head») (hms : NoDef ms "Range#first") (a b : Int)
    (kk k : Nat) (c : Ctx) (st : St) (hk : kk < 16777216) (hfuel : rangeLen a b true < c.fuel) :
    table ms (k + 2) "head" [.int a, .int b, .int kk] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr ((rangeVals a b true).take kk)] }) := by
  have h := table_call (k := k + 1) (c := c) (st := st) (m := RangeLastSpec.«head») (vs := [.int a, .int b, .int kk])
    (st2 := { st with env := [("a", .int a), ("b", .int b), ("k", .int kk)], heap := st.heap ++ [.arr ((rangeVals a b true).take kk)] })
    (v := .ref "Array" st.heap.length) hf rfl (by
      rw [RangeLastSpec.Code.«head_eq»]
      have hp : RangeLastSpec.«head».params = ["a", "b", "k"] := rfl
      simp only [RangeLastSpec.Code.«head», hp, RubyM.bind_run, var_run, bindO_ok, List.zip_cons_cons, List.zip_nil_left]
      have hla : Env.lookup [("a", Value.int a), ("b", Value.int b), ("k", Value.int kk)] "a" = .int a := by simp [Env.lookup_cons]
      have hlb : Env.lookup [("a", Value.int a), ("b", Value.int b), ("k", Value.int kk)] "b" = .int b := by simp [Env.lookup_cons]
      have hlk : Env.lookup [("a", Value.int a), ("b", Value.int b), ("k", Value.int kk)] "k" = .int kk := by simp [Env.lookup_cons]
      rw [hla, hlb, rangeM_run, bindO_ok, hlk]
      have hfb : enumFallback "Range" "first" false = true := by decide
      simp only [dispatch, dispatchO, hfb, ite_true]
      exact range_first_call hms hk hfuel)
  rw [h]

/-- **`upto_last(b, k)` の仕様**（`0 <= k < 2^24`）: `(..b).last(k)` は `b - k + 1` から `b` までの `k` 個の新しい配列。状態はヒープの
末尾が伸びるだけ。`k` は繰り返しの上限より小さく、Spinel モードでは `b` と `b - k` が int64 に収まること。 -/
theorem upto_last_call (ms : Methods) (hf : ms.find? "upto_last" = some RangeLastSpec.«upto_last») (hms : NoDef ms "Range#last")
    (b : Int) (kk k : Nat) (c : Ctx) (st : St) (hfb : Fits c.mode b) (hfs : Fits c.mode (b - kk)) (hk : kk < 16777216)
    (hfuel : kk < c.fuel) :
    table ms (k + 2) "upto_last" [.int b, .int kk] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (intsFrom (b - kk + 1) kk)] }) := by
  have h := table_call (k := k + 1) (c := c) (st := st) (m := RangeLastSpec.«upto_last») (vs := [.int b, .int kk])
    (st2 := { st with env := [("b", .int b), ("k", .int kk)], heap := st.heap ++ [.arr (intsFrom (b - kk + 1) kk)] })
    (v := .ref "Array" st.heap.length) hf rfl (by
      rw [RangeLastSpec.Code.«upto_last_eq»]
      have hp : RangeLastSpec.«upto_last».params = ["b", "k"] := rfl
      simp only [RangeLastSpec.Code.«upto_last», hp, RubyM.bind_run, var_run, bindO_ok, List.zip_cons_cons, List.zip_nil_left]
      have hlb : Env.lookup [("b", Value.int b), ("k", Value.int kk)] "b" = .int b := by simp [Env.lookup_cons]
      have hlk : Env.lookup [("b", Value.int b), ("k", Value.int kk)] "k" = .int kk := by simp [Env.lookup_cons]
      rw [hlb, rangeM_beginless, bindO_ok, hlk]
      have hfb' : frangeFallback (.int b) "last" = true := rfl
      simp only [dispatch, dispatchO, hfb', ite_true]
      have h := beginless_last_call (ms := ms) (k := k) (b := b) (x := false) (n := kk) (c := c)
        (st := { st with env := [("b", .int b), ("k", .int kk)] }) hms
        (by simpa using hfb) (by simpa using hfs) hk hfuel
      simpa using h)
  rw [h]

end SpinelSem.Specs.RangeLastSpec
