import SpinelSem.InputLemmas
import SpinelSem.SpecSupport
import SpinelSem.KernelRfl
import SpinelSem.FromRuby.NewestBackup

/-!
# tests/programs/newest_backup.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`NewestBackup.Code.<メソッド名>`）と、
それが評価器と一致すること（`NewestBackup.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/NewestBackup.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.NewestBackup

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/newest_backup.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel NewestBackup.program =
      { stdout := "usage: newest_backup SUFFIX\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 中身がどの順で並んでいても、いちばん新しい控えが選ばれる

ディレクトリの中身が並ぶ順は、ファイルシステムが決める。読む前の書き換え（docs/decisions/2026-12-25-directories.md）は、`Dir.each_child` を
「外から渡す整数の列で決まる並べ替え」にする。3つの名前の並べ方は 6 通りあり、列の先頭の2つ a・b から、`a % 3`・`b % 2` で1つが決まる。
どの並べ方にも、それを選ぶ a < 3・b < 2 が1組ある。そのどの組でも、`".bak"` で終わる名前のうち、いちばん後の `day2.bak` が選ばれる
（`program_output_input`）。`day3.txt` は名前では後だが、終わりが違うので選ばれない。
-/

/-- 並べ方を選ぶ2つの整数の、すべての組。 -/
def draws : List (Nat × Nat) :=
  (List.range 3).flatMap fun a => (List.range 2).map fun b => (a, b)

/-- 引数 `.bak` と、並ぶ順を決める列 `d` を渡した環境での出力の、計算による検査。 -/
def check (d : Nat × Nat) : Bool :=
  let i : ProgramInput := { args := [".bak"], random := [d.1, d.2] }
  outputOk .cruby 100 (NewestBackup.programWith i) "day2.bak\n".toList none &&
    outputOk .spinel 100 (NewestBackup.programWith i) "day2.bak\n".toList none

/-! 1度に計算するとメモリが足りないので、最初の整数で3つに分ける。 -/

theorem checked0 : (check (0, 0) && check (0, 1)) = true := by kernel_rfl

theorem checked1 : (check (1, 0) && check (1, 1)) = true := by kernel_rfl

theorem checked2 : (check (2, 0) && check (2, 1)) = true := by kernel_rfl

theorem checked : ∀ d ∈ draws, check d = true := by
  have h0 := (Bool.and_eq_true _ _).mp checked0
  have h1 := (Bool.and_eq_true _ _).mp checked1
  have h2 := (Bool.and_eq_true _ _).mp checked2
  have e : draws = [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)] := by decide
  rw [e]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩

/-! ### 任意の入力で起動したとき -/

/-- 引数も列もないか、引数が `.bak` で、列が並べ方のどれかを選ぶ2つの整数である。標準入力・環境変数・時差は何でもよい。 -/
def InputOk (_m : IntMode) (i : ProgramInput) : Prop :=
  (i.args = [] ∧ i.random = []) ∨ (i.args = [".bak"] ∧ ∃ d ∈ draws, i.random = [d.1, d.2])

/-- 引数がなければ使い方、あればいちばん新しい控え。 -/
def inputOutput (_m : IntMode) (i : ProgramInput) : RunResult :=
  { stdout := if i.args = [] then "usage: newest_backup SUFFIX\n" else "day2.bak\n", error := none }

/-- **ディレクトリの中身がどの順で並んでいても、いちばん新しい控えが選ばれる**。 -/
theorem program_output_input : ProgramOutputInput NewestBackup.programWith InputOk inputOutput := by
  rintro m ⟨args, stdin, env, zone, random, _⟩ (⟨ha, hr⟩ | ⟨ha, d, hd, hr⟩)
  · obtain rfl : args = [] := ha
    obtain rfl : random = [] := hr
    exact program_output m
  · obtain rfl : args = [".bak"] := ha
    obtain rfl : random = _ := hr
    have hc := checked d hd
    rw [check, Bool.and_eq_true] at hc
    exact program_output_of_run (output_of_outputOk (outputOk_cases hc.1 hc.2 m)) (by simp)

/-- 入力なしと、差分テストで使う入力は、前提を満たす。 -/
theorem input_ok_examples (m : IntMode) : ∀ i ∈ ([{}, { args := [".bak"], random := [0, 0] }, { args := [".bak"], random := [2, 1] }] : List ProgramInput), InputOk m i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨.inl ⟨rfl, rfl⟩, .inr ⟨rfl, (0, 0), by decide, rfl⟩, .inr ⟨rfl, (2, 1), by decide, rfl⟩⟩

end SpinelSem.Specs.NewestBackup
