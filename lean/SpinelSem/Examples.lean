import SpinelSem.Correct

namespace SpinelSem.DSL.Examples

/-! # DSL で書いた例（差分テストの対象にもする） -/

/-- 階乗: `fact(n) = n * fact(n - 1)`、`fact(0) = 1` -/
def fact : RecFn where
  name := "fact"
  counter := "n"
  params := []
  base := .lit 1
  step := .mul (.var "n") .recur
  recArgs := []

/-- 累積引数のフィボナッチ: `fib_acc(n, a, b) = fib_acc(n - 1, b, a + b)`、`fib_acc(0, a, b) = a` -/
def fibAcc : RecFn where
  name := "fib_acc"
  counter := "n"
  params := ["a", "b"]
  base := .var "a"
  step := .recur
  recArgs := [.var "b", .add (.var "a") (.var "b")]

/-- 1 から n までの2乗の和（if と比較を含む例: 偶数番目だけ符号を反転する） -/
def altSquares : RecFn where
  name := "alt_squares"
  counter := "n"
  params := ["sign"]
  base := .lit 0
  step := .add (.mul (.var "sign") (.mul (.var "n") (.var "n"))) .recur
  recArgs := [.sub (.lit 0) (.var "sign")]

theorem fact_wf : fact.WF := by decide +kernel
theorem fibAcc_wf : fibAcc.WF := by decide +kernel
theorem altSquares_wf : altSquares.WF := by decide +kernel

/-- 参照用の素朴な階乗。 -/
def factSpec : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * factSpec k

/-- DSL のモデルが素朴な階乗と一致する（モデルが意図どおりであることの確認）。 -/
theorem fact_denote (n : Nat) : fact.denote n [] = factSpec n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [RecFn.denote, fact, IExpr.denote, RecFn.env, Env.get, List.map, factSpec] at *
    simp [ih, List.lookup]

end SpinelSem.DSL.Examples
