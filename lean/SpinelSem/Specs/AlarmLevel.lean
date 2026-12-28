import SpinelSem.SpecSupport
import SpinelSem.FromRuby.AlarmLevel

/-!
# tests/programs/alarm_level.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`AlarmLevel.Code.<メソッド名>`）と、
それが評価器と一致すること（`AlarmLevel.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/AlarmLevel.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.AlarmLevel

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/alarm_level.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel AlarmLevel.program =
      { stdout := "6\n18\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- `n` が 9 以下なら、`level(n)` は `n * 2`。読めない呼び出し `system("beep")` には来ない -/
theorem level_call (n : Int) (h : n ≤ 9) (k : Nat) (c : Ctx) (h2 : Fits c.mode (n * 2)) (st : St) :
    table [AlarmLevel.«level»] (k + 1) "level" [.int n] c st = (.ok (.int (n * 2)), st) := by
  refine table_call_pure { st with env := [("n", .int n)] } (m := AlarmLevel.«level») rfl rfl ?_ rfl
  rw [AlarmLevel.Code.«level_eq»]
  have h9 : Fits c.mode 9 := fits_of_nonneg (by omega) (by omega)
  have hp : AlarmLevel.«level».params = ["n"] := rfl
  have hn : ¬ (9 < n) := by omega
  have h2' : Fits c.mode 2 := fits_of_nonneg (by omega) (by omega)
  simp [rubym, AlarmLevel.Code.«level», hp, lit_run h9, lit_run h2', evalBinOp_gt, evalBinOp_mul h2, hn]

end SpinelSem.Specs.AlarmLevel
