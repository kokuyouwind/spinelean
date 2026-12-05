-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/range_last_spec.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RangeLastSpec

open SpinelSem

/-- `def tail(n, k)` -/
def «tail» : MethodDef where
  name := "tail"
  params := ["n", "k"]
  body := (.send (.range (.int 1) (.var "n") false) "last" [(.var "k")])

/-- `def head(a, b, k)` -/
def «head» : MethodDef where
  name := "head"
  params := ["a", "b", "k"]
  body := (.send (.range (.var "a") (.var "b") true) "first" [(.var "k")])

/-- `def upto_last(b, k)` -/
def «upto_last» : MethodDef where
  name := "upto_last"
  params := ["b", "k"]
  body := (.send (.range .nil (.var "b") false) "last" [(.var "k")])

/-- `tests/programs/range_last_spec.rb` のプログラム全体。 -/
def program : Program := [
  .defn «tail»,
  .defn «head»,
  .defn «upto_last»,
  .expr (.pOut [(.call "tail" [(.int 10), (.int 3)])]),
  .expr (.pOut [(.call "tail" [(.int 2), (.int 5)])]),
  .expr (.pOut [(.call "tail" [(.int 0), (.int 2)])]),
  .expr (.pOut [(.call "tail" [(.int 5), (.int 0)])]),
  .expr (.pOut [(.call "head" [(.int 3), (.int 7), (.int 2)])]),
  .expr (.pOut [(.call "head" [(.int 3), (.int 7), (.int 9)])]),
  .expr (.pOut [(.call "head" [(.int 7), (.int 3), (.int 1)])]),
  .expr (.pOut [(.call "upto_last" [(.int 5), (.int 3)])]),
  .expr (.pOut [(.call "upto_last" [(.int (-1)), (.int 2)])]),
  .expr (.pOut [(.call "upto_last" [(.int 5), (.int 0)])])]

end SpinelSem.FromRuby.RangeLastSpec

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RangeLastSpec.Code

open SpinelSem

/-- `def tail(n, k)` を翻訳した Lean のコード（引数はローカル変数 `n`, `k`）。 -/
def «tail» (call : Callee) : RubyM Value := do
  dispatch call (← rangeM false (← lit 1) (← var "n")) "last" [← var "k"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «tail_eq» (call : Callee) : denote call RangeLastSpec.«tail».body = «tail» call := by
  simp only [RangeLastSpec.«tail», «tail», denote_unfold] <;> rfl

/-- `def head(a, b, k)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`, `k`）。 -/
def «head» (call : Callee) : RubyM Value := do
  dispatch call (← rangeM true (← var "a") (← var "b")) "first" [← var "k"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «head_eq» (call : Callee) : denote call RangeLastSpec.«head».body = «head» call := by
  simp only [RangeLastSpec.«head», «head», denote_unfold] <;> rfl

/-- `def upto_last(b, k)` を翻訳した Lean のコード（引数はローカル変数 `b`, `k`）。 -/
def «upto_last» (call : Callee) : RubyM Value := do
  dispatch call (← rangeM false .nil (← var "b")) "last" [← var "k"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «upto_last_eq» (call : Callee) : denote call RangeLastSpec.«upto_last».body = «upto_last» call := by
  simp only [RangeLastSpec.«upto_last», «upto_last», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RangeLastSpec.Code
