-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/enumerator_chain_spec.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EnumeratorChainSpec

open SpinelSem

/-- `def pair_count(n)` -/
def «pair_count» : MethodDef where
  name := "pair_count"
  params := ["n"]
  body := (.send (.send (.send (.var "n") "times" []) "each_slice" [(.int 2)]) "size" [])

/-- `def window_count(a, k)` -/
def «window_count» : MethodDef where
  name := "window_count"
  params := ["a", "k"]
  body := (.send (.send (.send (.var "a") "each" []) "each_cons" [(.var "k")]) "size" [])

/-- `tests/programs/enumerator_chain_spec.rb` のプログラム全体。 -/
def program : Program := [
  .defn «pair_count»,
  .defn «window_count»,
  .expr (.pOut [(.call "pair_count" [(.int 5)]), (.call "pair_count" [(.int 4)]), (.call "pair_count" [(.int 0)]), (.call "pair_count" [(.int (-3))])]),
  .expr (.pOut [(.call "window_count" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4)]), (.int 2)]), (.call "window_count" [(.arr [(.int 1)]), (.int 3)])])]

end SpinelSem.FromRuby.EnumeratorChainSpec

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EnumeratorChainSpec.Code

open SpinelSem

/-- `def pair_count(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «pair_count» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← dispatch call (← var "n") "times" []) "each_slice" [← lit 2]) "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «pair_count_eq» (call : Callee) : denote call EnumeratorChainSpec.«pair_count».body = «pair_count» call := by
  simp only [EnumeratorChainSpec.«pair_count», «pair_count», denote_unfold] <;> rfl

/-- `def window_count(a, k)` を翻訳した Lean のコード（引数はローカル変数 `a`, `k`）。 -/
def «window_count» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← dispatch call (← var "a") "each" []) "each_cons" [← var "k"]) "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «window_count_eq» (call : Callee) : denote call EnumeratorChainSpec.«window_count».body = «window_count» call := by
  simp only [EnumeratorChainSpec.«window_count», «window_count», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EnumeratorChainSpec.Code
