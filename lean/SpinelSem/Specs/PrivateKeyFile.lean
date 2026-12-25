import SpinelSem.InputLemmas
import SpinelSem.SpecSupport
import SpinelSem.KernelRfl
import SpinelSem.FromRuby.PrivateKeyFile

/-!
# tests/programs/private_key_file.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`PrivateKeyFile.Code.<メソッド名>`）と、
それが評価器と一致すること（`PrivateKeyFile.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/PrivateKeyFile.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.PrivateKeyFile

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/private_key_file.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel PrivateKeyFile.program =
      { stdout := "usage: private_key_file save\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### どの umask で起動しても、鍵のファイルはほかの人に見えない

起動したときの umask は、プログラムの外が決める。読む前の書き換え（docs/decisions/2026-12-25-file-stat.md）は、それを外から渡す整数の列
（`clock`）から取り出す。権限 0600 を渡して作ったファイルの権限は「0600 から umask の分を除いたもの」になるので、umask が 0 でも、
グループとほかの人の6ビットはどれも立たない。よく使われる 8 通りの umask について、それを示す（`program_output_input`）。
-/

/-- 起動したときの umask。8進で 000・002・007・022・027・037・067・077。 -/
def umasks : List Nat := [0, 2, 7, 18, 23, 31, 55, 63]

/-- 引数 `save` と umask `u` を渡した環境での出力の、計算による検査。 -/
def check (u : Nat) : Bool :=
  let i : ProgramInput := { args := ["save"], clock := [u] }
  outputOk .cruby 100 (PrivateKeyFile.programWith i) "private\n".toList none &&
    outputOk .spinel 100 (PrivateKeyFile.programWith i) "private\n".toList none

/-! 1度に計算するとメモリが足りないので、2つずつに分ける。 -/

theorem checked0 : (check 0 && check 2) = true := by kernel_rfl

theorem checked1 : (check 7 && check 18) = true := by kernel_rfl

theorem checked2 : (check 23 && check 31) = true := by kernel_rfl

theorem checked3 : (check 55 && check 63) = true := by kernel_rfl

theorem checked : ∀ u ∈ umasks, check u = true := by
  have h0 := (Bool.and_eq_true _ _).mp checked0
  have h1 := (Bool.and_eq_true _ _).mp checked1
  have h2 := (Bool.and_eq_true _ _).mp checked2
  have h3 := (Bool.and_eq_true _ _).mp checked3
  simp only [umasks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩

/-! ### 任意の入力で起動したとき -/

/-- 引数も列もないか、引数が `save` で、列が umask 1つである。標準入力・環境変数・時差・乱数の列は何でもよい。 -/
def InputOk (_m : IntMode) (i : ProgramInput) : Prop :=
  (i.args = [] ∧ i.clock = []) ∨ (i.args = ["save"] ∧ ∃ u ∈ umasks, i.clock = [u])

/-- 引数がなければ使い方、あれば「ほかの人に開いていない」。 -/
def inputOutput (_m : IntMode) (i : ProgramInput) : RunResult :=
  { stdout := if i.args = [] then "usage: private_key_file save\n" else "private\n", error := none }

/-- **どの umask で起動しても、権限 0600 を渡して作った鍵のファイルは、ほかの人に開いていない**。 -/
theorem program_output_input : ProgramOutputInput PrivateKeyFile.programWith InputOk inputOutput := by
  rintro m ⟨args, stdin, env, zone, random, clock⟩ (⟨ha, hc⟩ | ⟨ha, u, hu, hc⟩)
  · obtain rfl : args = [] := ha
    obtain rfl : clock = [] := hc
    exact program_output m
  · obtain rfl : args = ["save"] := ha
    obtain rfl : clock = _ := hc
    have h := checked u hu
    rw [check, Bool.and_eq_true] at h
    exact program_output_of_run (output_of_outputOk (outputOk_cases h.1 h.2 m)) (by simp)

/-- 入力なしと、差分テストで使う入力は、前提を満たす。 -/
theorem input_ok_examples (m : IntMode) : ∀ i ∈ ([{}, { args := ["save"], clock := [0] }, { args := ["save"], clock := [18] }] : List ProgramInput), InputOk m i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨.inl ⟨rfl, rfl⟩, .inr ⟨rfl, 0, by decide, rfl⟩, .inr ⟨rfl, 18, by decide, rfl⟩⟩

end SpinelSem.Specs.PrivateKeyFile
