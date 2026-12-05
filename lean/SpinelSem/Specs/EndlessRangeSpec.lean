import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EndlessRangeSpec
import SpinelSem.EndlessRangeLemmas

/-!
# tests/programs/endless_range_spec.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EndlessRangeSpec.Code.<メソッド名>`）と、
それが評価器と一致すること（`EndlessRangeSpec.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EndlessRangeSpec.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EndlessRangeSpec

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/endless_range_spec.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EndlessRangeSpec.program =
      { stdout := "10\n10\n0\n0\n\"A\"\n\"A\"\n\"B\"\n\"B\"\n\"F\"\n\"F\"\n[3, 4, 5, 6]\n[-2, -1, 0]\n[]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 段階99: `1..2.5` のブロックなしの `sum` と端のない Range

docs/decisions/2026-12-05-endless-range.md。補題は `lean/SpinelSem/EndlessRangeLemmas.lean`。

- `tri_call`・`tri_call_cruby`: `tri(b)`（`b` は有限の Float）は、`b` の床 `k` までの `1..k` の和（`rangeSumE`。CRuby モードでは
  `k < 1` なら 0、そうでなければ `k(k+1)/2`）
- `grade_call`: `grade(n)`（Integer）は、`n <= 59` なら "F"、`n < 80` なら "B"、そうでなければ "A"（端のない範囲のパターン `..59`・`80..`）
- `from_call`: `from(a, n)`（`0 <= n < 2^24`）は `a`, `a + 1`, ..., `a + n - 1` の新しい配列（`(a..).first(n)`）
-/

/-- **`tri(b)` の仕様**（`b` は Float、床が `kk`）: `(1..b).sum` は `1..kk` の Integer の Range の和 `v`（`rangeSumE`。Spinel モードでは
int64 を越えると意味論の対象外）。状態は変えない。 -/
theorem tri_call (ms : Methods) (hf : ms.find? "tri" = some EndlessRangeSpec.«tri») (b : Float.Model) (kk : Int) (k : Nat)
    (c : Ctx) (st : St) (v : Value) (hn : (cmpIntFloat 1 b).isSome = true) (hk : floatToIntWith .floor b = some kk)
    (hv : rangeSumE c.mode 1 kk false 0 = .ok v) :
    table ms (k + 1) "tri" [.float b] c st = (.ok v, st) := by
  refine table_call_pure { st with env := [("b", .float b)] } hf rfl ?_ rfl rfl
  show denote (table ms k) EndlessRangeSpec.«tri».body c { st with env := [("b", .float b)] } = _
  rw [EndlessRangeSpec.Code.«tri_eq»]
  have hc0 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
  simp only [EndlessRangeSpec.Code.«tri», RubyM.bind_run, lit_run hc0, var_run, bindO_ok]
  have hl : Env.lookup [("b", Value.float b)] "b" = .float b := by simp [Env.lookup_cons]
  rw [hl, rangeM_if false 1 b hn, bindO_ok, dispatch_frange (f := "sum"), frangeSend_sum, frange_sum_floor _ _ _ _ _ hk, hv]
  rfl

/-- **`tri(b)` の仕様（CRuby モード）**: `b` の床 `kk` が 1 より小さければ 0、そうでなければ `kk(kk+1)/2`。 -/
theorem tri_call_cruby (ms : Methods) (hf : ms.find? "tri" = some EndlessRangeSpec.«tri») (b : Float.Model) (kk : Int) (k : Nat)
    (c : Ctx) (st : St) (hm : c.mode = .cruby) (hn : (cmpIntFloat 1 b).isSome = true) (hk : floatToIntWith .floor b = some kk) :
    table ms (k + 1) "tri" [.float b] c st = (.ok (.int (if kk < 1 then 0 else kk * (kk + 1) / 2)), st) := by
  refine tri_call ms hf b kk k c st _ hn hk ?_
  rw [hm, rangeSumE_cruby, intRangeSum_one]
  simp


/-- `grade` が `when` の何番目に入るか（どれにも入らないことはない）。 -/
def gradeIdx (n : Int) : Nat := if n ≤ 59 then 0 else if n < 80 then 1 else 2

theorem evalLit_59 (mode : IntMode) : evalLit mode 59 = .ok (.int 59) := by cases mode <;> rfl
theorem evalLit_60 (mode : IntMode) : evalLit mode 60 = .ok (.int 60) := by cases mode <;> rfl
theorem evalLit_80 (mode : IntMode) : evalLit mode 80 = .ok (.int 80) := by cases mode <;> rfl

theorem grade_select (mode : IntMode) (n : Int) :
    caseSelect mode (.int n) [[(.frange .nil (.int 59) false)], [(.range 60 80 true)], [(.frange (.int 80) .nil false)]] =
      .ok (gradeIdx n) := by
  simp only [caseSelect, patsMatch, CasePat.eval, CasePat.eval.litEval, evalLit_59, evalLit_60, evalLit_80, evalRange, caseEq,
    frangeCover_beginless, frangeCover_endless, rangeCover, Except.map, gradeIdx]
  by_cases h0 : n ≤ 59
  · simp [h0]
  by_cases h1 : n < 80
  · have h60 : 60 ≤ n := by omega
    simp [h0, h1, h60]
  · have h80 : 80 ≤ n := by omega
    simp [h0, h1, h80]

/-- **`grade(n)` の仕様**（Integer）: `n <= 59` なら "F"、`n < 80` なら "B"、そうでなければ "A"（状態は変えない）。 -/
theorem grade_call (ms : Methods) (hf : ms.find? "grade" = some EndlessRangeSpec.«grade») (n : Int) (k : Nat) (c : Ctx) (st : St) :
    table ms (k + 1) "grade" [.int n] c st = (.ok (.str (if n ≤ 59 then "F" else if n < 80 then "B" else "A")), st) := by
  refine table_call_pure { st with env := [("n", .int n)] } hf rfl ?_ rfl rfl
  show denote (table ms k) EndlessRangeSpec.«grade».body c { st with env := [("n", .int n)] } = _
  rw [EndlessRangeSpec.Code.«grade_eq»]
  simp only [EndlessRangeSpec.Code.«grade», RubyM.bind_run, var_run, bindO_ok, caseM_run]
  have hl : Env.lookup [("n", Value.int n)] "n" = .int n := by simp [Env.lookup_cons]
  rw [hl]
  erw [grade_select]
  rw [caseO_ok]
  unfold gradeIdx
  by_cases h0 : n ≤ 59
  · simp [h0]; rfl
  by_cases h1 : n < 80
  · simp [h0, h1]; rfl
  · simp [h0, h1]; rfl

/-- **`from(a, n)` の仕様**（`0 <= n < 2^24`）: `(a..).first(n)` は `a`, `a + 1`, ..., `a + n - 1` の新しい配列（番地はいまのヒープの
長さ）。状態はヒープの末尾が伸びるだけ。`Range#first` を定義し直していないこと（`NoDef`）と、`n` が繰り返しの上限より小さいこと。 -/
theorem from_call (ms : Methods) (hf : ms.find? "from" = some EndlessRangeSpec.«from») (hms : NoDef ms "Range#first") (a : Int)
    (n k : Nat) (c : Ctx) (st : St) (hn : n < 16777216) (hfuel : n < c.fuel) :
    table ms (k + 2) "from" [.int a, .int n] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (intsFrom a n)] }) := by
  have h := table_call (k := k + 1) (c := c) (st := st) (m := EndlessRangeSpec.«from») (vs := [.int a, .int n])
    (st2 := { st with env := [("a", .int a), ("n", .int n)], heap := st.heap ++ [.arr (intsFrom a n)] })
    (v := .ref "Array" st.heap.length) hf rfl (by
      rw [EndlessRangeSpec.Code.«from_eq»]
      have hp : EndlessRangeSpec.«from».params = ["a", "n"] := rfl
      simp only [EndlessRangeSpec.Code.«from», hp, RubyM.bind_run, var_run, bindO_ok, List.zip_cons_cons, List.zip_nil_left]
      have hla : Env.lookup [("a", Value.int a), ("n", Value.int n)] "a" = .int a := by simp [Env.lookup_cons]
      have hln : Env.lookup [("a", Value.int a), ("n", Value.int n)] "n" = .int n := by simp [Env.lookup_cons]
      rw [hla, rangeM_endless, bindO_ok, hln]
      have hfb : frangeFallback .nil "first" = true := by decide
      simp only [dispatch, dispatchO, hfb, ite_true]
      exact endless_first_call hms hn hfuel)
  rw [h]

end SpinelSem.Specs.EndlessRangeSpec
