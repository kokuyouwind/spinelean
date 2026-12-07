import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ForLoop
import SpinelSem.Specs.Grades

/-!
# tests/programs/for_loop.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ForLoop.Code.<メソッド名>`）と、
それが評価器と一致すること（`ForLoop.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ForLoop.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ForLoop

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/for_loop.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ForLoop.program =
      { stdout := "5050\n0\n10\n30\n30\n30\n3\n7\n[3, 4]\nk=1\nm=2\n200\n[]\nnil\n[5, 6]\n112123\n[3, 3]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 200) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 200) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.FromRuby SpinelSem.Specs.Grades

/-! ### range_sum_for（`for i in a..b`） -/

/-- `for` の本体を `i` 回実行した後の状態。ループの変数 `i` は外の変数なので、1回目からは環境に残る（`%for` は残らない）。 -/
private def forEnv (a b : Int) : Nat → Env
  | 0 => [("s", .int 0), ("a", .int a), ("b", .int b)]
  | i + 1 => [("s", .int (psum a (i + 1))), ("i", .int (a + i)), ("a", .int a), ("b", .int b)]

/-- **`range_sum_for(a, b)` の仕様**: `for i in a..b; s += i; end` は、`upto` 版・`each` 版（`Grades.range_sum_call`）と同じ
`a + (a + 1) + ... + b`（`rangeSum a b`。a > b なら 0）を返し、状態を変えない。
Spinel モードでは a ≥ 0 で和が int64 に収まること。繰り返しの上限は回数より大きいこと。 -/
theorem range_sum_for_call (ms : Methods) (hf : ms.find? "range_sum_for" = some ForLoop.«range_sum_for») (a b : Int) (k : Nat)
    (c : Ctx) (st : St) (hm : c.mode = .cruby ∨ (0 ≤ a ∧ rangeSum a b ≤ 9223372036854775807))
    (hfuel : rangeLen a b false < c.fuel) :
    table ms (k + 1) "range_sum_for" [.int a, .int b] c st = (.ok (.int (rangeSum a b)), st) := by
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hfit : ∀ i, i ≤ rangeLen a b false → Fits c.mode (psum a i) := fun i hi => by
    rcases hm with h | ⟨ha, hs⟩
    · exact .inl h
    · have h1 := psum_mono ha (rangeLen a b false) hi
      have h0 := psum_nonneg ha i
      exact fits_of_nonneg h0 (by simp only [rangeSum] at hs; omega)
  let S : Nat → St := fun i => { env := forEnv a b i, out := st.out, heap := st.heap, frames := st.frames }
  let body : RubyM Value := do
    let _ ← assign "i" (← var "%for")
    assign "s" (← binop .add (← var "s") (← var "i"))
  have hE : sendBlock (table ms k) (.range a b false) "each" [] (blockM ["%for"] ["%for"] body) c (S 0) =
      (.ok (.range a b false), S (rangeLen a b false)) := by
    let blk : List Value → St → Outcome Value := fun ws s => (blockM ["%for"] ["%for"] body).run ws c s
    have hstep : ∀ i, i < rangeLen a b false → ∀ s, s = S i → ∃ v s',
        blk [.int (a + i)] s = (.ok v, s') ∧ s' = S (i + 1) := by
      intro i hi s hs
      subst hs
      have hadd : Fits c.mode (psum a i + (a + i)) := hfit (i + 1) (by omega)
      refine ⟨.int (psum a (i + 1)), S (i + 1), ?_, rfl⟩
      cases i with
      | zero =>
        have h0 : Fits c.mode (0 + a) := by simpa [psum] using hadd
        simp [List.lookup, blk, body, S, forEnv, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym,
          Env.lookup_cons, evalBinOp_add h0, psum]
      | succ j =>
        have h1 : Fits c.mode (psum a j + (a + j) + (a + (j + 1))) := by simpa [psum] using hadd
        simp [List.lookup, blk, body, S, forEnv, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym,
          Env.lookup_cons, evalBinOp_add h1, psum]
    obtain ⟨s', h, hs'⟩ := each_range_inv (blk := blk) (bound := c.fuel) (st := S 0) (fun i s => s = S i)
      hstep hfuel rfl
    rw [sendBlock_range, ← hs']; exact h
  refine table_call_pure (m := ForLoop.«range_sum_for») (S (rangeLen a b false)) hf rfl ?_ rfl
  rw [ForLoop.Code.«range_sum_for_eq»]
  have hs0 : ({ env := Env.set [("a", Value.int a), ("b", Value.int b)] "s" (.int 0), out := st.out, heap := st.heap, frames := st.frames } : St) = S 0 := by
    simp [S, forEnv, Env.set]
  have hp : ForLoop.«range_sum_for».params = ["a", "b"] := rfl
  simp only [ForLoop.Code.«range_sum_for», hp, RubyM.bind_run, bindO_ok, lit_run hc0, assign_run, List.zip_cons_cons,
    List.zip_nil_left]
  rw [hs0]
  have hv : ∀ x v, (S 0).env.lookup x = v → var x c (S 0) = (.ok v, S 0) := fun x v h => by simp [var_run, h]
  rw [hv "a" (.int a) (by simp [S, forEnv, Env.lookup_cons]), bindO_ok, hv "b" (.int b) (by simp [S, forEnv, Env.lookup_cons]),
    bindO_ok, rangeM_run, bindO_ok, hE, bindO_ok]
  cases h : rangeLen a b false <;> simp [var_run, S, forEnv, Env.lookup_cons, rangeSum, h, psum]

example : rangeSum 1 100 = 5050 := by decide +kernel

end SpinelSem.Specs.ForLoop
