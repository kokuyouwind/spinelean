import SpinelSem.InputLemmas
import SpinelSem.SpecSupport
import SpinelSem.KernelRfl
import SpinelSem.FromRuby.RandomDeal

/-!
# tests/programs/random_deal.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`RandomDeal.Code.<メソッド名>`）と、
それが評価器と一致すること（`RandomDeal.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/RandomDeal.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.RandomDeal

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/random_deal.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel RandomDeal.program =
      { stdout := "usage: random_deal SIZE\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### どう混ぜても、カードに抜けも重なりもない

4枚のカードの混ぜ方は 24 通りあり、`shuffle` は乱数を作る整数の列の先頭の3つ a・b・c から、`a % 4`・`b % 3`・`c % 2` で1つを選ぶ。
本物の乱数がどの混ぜ方を選んでも、それを選ぶ a < 4・b < 3・c < 2 が1組ある。そのどの組でも、2枚ずつ配った手札は2枚・2枚で、
集めて並べるともとのカードに戻る（`program_output_input`）。
-/

/-- 混ぜ方を選ぶ3つの整数の、すべての組。 -/
def draws : List (Nat × Nat × Nat) :=
  (List.range 4).flatMap fun a => (List.range 3).flatMap fun b => (List.range 2).map fun c => (a, b, c)

/-- 引数 `2` と乱数の列 `d` を渡した環境での出力の、計算による検査。 -/
def check (d : Nat × Nat × Nat) : Bool :=
  let i : ProgramInput := { args := ["2"], random := [d.1, d.2.1, d.2.2] }
  outputOk .cruby 100 (RandomDeal.programWith i) "[2, 2]\n[1, 2, 3, 4]\n".toList none &&
    outputOk .spinel 100 (RandomDeal.programWith i) "[2, 2]\n[1, 2, 3, 4]\n".toList none

theorem checked : draws.all check = true := by kernel_rfl

/-! ### 任意の入力で起動したとき -/

/-- 引数も乱数の列もないか、引数が `2` で、乱数の列が混ぜ方のどれかを選ぶ3つの整数である。標準入力・環境変数・時差は何でもよい。 -/
def InputOk (_m : IntMode) (i : ProgramInput) : Prop :=
  (i.args = [] ∧ i.random = []) ∨ (i.args = ["2"] ∧ ∃ d ∈ draws, i.random = [d.1, d.2.1, d.2.2])

/-- 引数がなければ使い方、あれば手札の枚数と、集めて並べたカード。 -/
def inputOutput (_m : IntMode) (i : ProgramInput) : RunResult :=
  { stdout := if i.args = [] then "usage: random_deal SIZE\n" else "[2, 2]\n[1, 2, 3, 4]\n", error := none }

/-- **4枚のカードをどう混ぜて配っても、抜けも重なりもない**。 -/
theorem program_output_input : ProgramOutputInput RandomDeal.programWith InputOk inputOutput := by
  rintro m ⟨args, stdin, env, zone, random, _⟩ (⟨ha, hr⟩ | ⟨ha, d, hd, hr⟩)
  · obtain rfl : args = [] := ha
    obtain rfl : random = [] := hr
    exact program_output m
  · obtain rfl : args = ["2"] := ha
    obtain rfl : random = _ := hr
    have hc := List.all_eq_true.mp checked d hd
    rw [check, Bool.and_eq_true] at hc
    exact program_output_of_run (output_of_outputOk (outputOk_cases hc.1 hc.2 m)) (by simp)

/-- 入力なしと、差分テストで使う入力は、前提を満たす。 -/
theorem input_ok_examples (m : IntMode) : ∀ i ∈ ([{}, { args := ["2"], random := [0, 0, 0] }, { args := ["2"], random := [2, 1, 1] }] : List ProgramInput), InputOk m i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨.inl ⟨rfl, rfl⟩, .inr ⟨rfl, (0, 0, 0), by decide, rfl⟩, .inr ⟨rfl, (2, 1, 1), by decide, rfl⟩⟩

end SpinelSem.Specs.RandomDeal
