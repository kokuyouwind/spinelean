import SpinelSem.AseqSizeLemmas
import SpinelSem.SpecSupport
import SpinelSem.FromRuby.RangeEndsEach

/-!
# tests/programs/range_ends_each.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`RangeEndsEach.Code.<メソッド名>`）と、
それが評価器と一致すること（`RangeEndsEach.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/RangeEndsEach.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.RangeEndsEach

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/range_ends_each.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel RangeEndsEach.program =
      { stdout := "6\n7\n11\n8\n[2, 9]\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 定義し直した `Range#width`

`width` は2回定義してある。読む前の書き換え（`harness/source_rewrite_core.rb`、docs/decisions/2026-12-25-range-walk.md）で、先の定義は
`__sr_Range_width_r0`、後の定義は `__sr_Range_width` になり、先の定義しか済んでいないところの呼び出しだけが先の定義を呼ぶ。
先の定義は両端の差、後の定義はそれより 1 大きい値を返すことを示す。
-/

/-- 定義が全部すんだ後のメソッド表のうち、`width` の2つの定義（後に定義したものが先頭）。 -/
abbrev methods : Methods := [RangeEndsEach.«__sr_Range_width», RangeEndsEach.«__sr_Range_width_r0»]

/-- **先の定義の `(a..b).width` は `b - a`**（差が Integer のモードに収まるとき。状態は変えない）。 -/
theorem width_before (a b : Int) (c : Ctx) (st : St) (k : Nat) (h : Fits c.mode (b - a)) :
    table methods (k + 1) "__sr_Range_width_r0" [.range a b false] c st = (.ok (.int (b - a)), st) := by
  refine table_call_pure { st with env := [("__sr_self", .range a b false)] } (m := RangeEndsEach.«__sr_Range_width_r0») rfl rfl ?_ rfl
  rw [RangeEndsEach.Code.«__sr_Range_width_r0_eq»]
  simp [RangeEndsEach.Code.«__sr_Range_width_r0», RangeEndsEach.«__sr_Range_width_r0», rubym, dispatch_range_begin, dispatch_range_end, Env.lookup, h]

/-- **後の定義の `(a..b).width` は `b - a + 1`**。 -/
theorem width_after (a b : Int) (c : Ctx) (st : St) (k : Nat) (h : Fits c.mode (b - a)) (h1 : Fits c.mode (b - a + 1)) :
    table methods (k + 1) "__sr_Range_width" [.range a b false] c st = (.ok (.int (b - a + 1)), st) := by
  refine table_call_pure { st with env := [("__sr_self", .range a b false)] } (m := RangeEndsEach.«__sr_Range_width») rfl rfl ?_ rfl
  rw [RangeEndsEach.Code.«__sr_Range_width_eq»]
  simp [RangeEndsEach.Code.«__sr_Range_width», RangeEndsEach.«__sr_Range_width», rubym, dispatch_range_begin, dispatch_range_end, Env.lookup, h, h1]

end SpinelSem.Specs.RangeEndsEach
