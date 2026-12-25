import SpinelSem.SpecSupport
import SpinelSem.FromRuby.TimeLastDay
import SpinelSem.KernelRfl

/-!
# tests/programs/time_last_day.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`TimeLastDay.Code.<メソッド名>`）と、
それが評価器と一致すること（`TimeLastDay.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/TimeLastDay.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.TimeLastDay

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/time_last_day.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel TimeLastDay.program =
      { stdout := "\"28\"\n\"29\"\n\"28\"\n\"29\"\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 2月の最後の日

`last_day(year)` は、時差 `+09:00` の3月1日0時から 86400 秒を引き、`strftime("%d")` で日を取り出す。
`last_day_rule`: 規則の境目になる年（`years`）のどれでも、うるう年なら `"29"`、ほかは `"28"`。100 で割り切れて 400 で割り切れない年
（1900・2100）はうるう年ではなく、2000年はうるう年。

意味論の中の Time は、読む前の書き換え（docs/decisions/2026-12-25-time-values.md）が置く代わりのクラスなので、ここで示しているのは
そのクラスの暦の計算（`civil`・`days`）・引き算・strftime をつないだ性質。年を並べたのは、カーネルに1年ずつ計算させるため。
代わりのクラスが CRuby の Time と同じに動くことは、差分テスト（harness/time_value_check.rb）で支える。
-/

/-- グレゴリオ暦のうるう年。 -/
def leap (y : Nat) : Bool := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

/-- ファイルの定義の後で、`p last_day(y)` を1回だけ動かすプログラム。 -/
def ask (y : Nat) : Program := TimeLastDay.program.take 6 ++ [.expr (.pOut [.call "last_day" [.int y]])]

/-- 出力するはずの文字。 -/
def answer (y : Nat) : List Char := ['"', '2', if leap y then '9' else '8', '"', '\n']

/-- 4・100・400 で割り切れるかの境目になる年。 -/
def years : List Nat := [1900, 2000, 2023, 2024, 2100]

theorem checked : (years.all fun y =>
    outputOk .cruby 100 (ask y) (answer y) none && outputOk .spinel 100 (ask y) (answer y) none) = true := by kernel_rfl

/-- **2月の最後の日は、うるう年なら29日、ほかは28日** -/
theorem last_day_rule (m : IntMode) (y : Nat) (h : y ∈ years) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel (ask y) = { stdout := String.ofList (answer y), error := none } := by
  have hy := List.all_eq_true.mp checked y h
  rw [Bool.and_eq_true] at hy
  exact program_output_of_run (output_of_outputOk (outputOk_cases hy.1 hy.2 m)) (by simp)

end SpinelSem.Specs.TimeLastDay
