-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/int_range_size_spec.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.IntRangeSizeSpec

open SpinelSem

/-- `def span(a, b)` -/
def «span» : MethodDef where
  name := "span"
  params := ["a", "b"]
  body := (.send (.range (.var "a") (.var "b") false) "size" [])

/-- `def gap(a, b)` -/
def «gap» : MethodDef where
  name := "gap"
  params := ["a", "b"]
  body := (.send (.range (.var "a") (.var "b") true) "size" [])

/-- `def groups(n, k)` -/
def «groups» : MethodDef where
  name := "groups"
  params := ["n", "k"]
  body := (.send (.send (.range (.int 1) (.var "n") false) "each_slice" [(.var "k")]) "size" [])

/-- `tests/programs/int_range_size_spec.rb` のプログラム全体。 -/
def program : Program := [
  .defn «span»,
  .defn «gap»,
  .defn «groups»,
  .expr (.pOut [(.call "span" [(.int 1), (.int 10)]), (.call "span" [(.int 5), (.int 1)]), (.call "gap" [(.int 2), (.int 7)]), (.call "gap" [(.int 7), (.int 2)])]),
  .expr (.pOut [(.call "groups" [(.int 10), (.int 3)]), (.call "groups" [(.int 0), (.int 4)]), (.call "groups" [(.int (-2)), (.int 2)])])]

end SpinelSem.FromRuby.IntRangeSizeSpec

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.IntRangeSizeSpec.Code

open SpinelSem

/-- `def span(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «span» (call : Callee) : RubyM Value := do
  dispatch call (← rangeM false (← var "a") (← var "b")) "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «span_eq» (call : Callee) : denote call IntRangeSizeSpec.«span».body = «span» call := by
  simp only [IntRangeSizeSpec.«span», «span», denote_unfold] <;> rfl

/-- `def gap(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «gap» (call : Callee) : RubyM Value := do
  dispatch call (← rangeM true (← var "a") (← var "b")) "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «gap_eq» (call : Callee) : denote call IntRangeSizeSpec.«gap».body = «gap» call := by
  simp only [IntRangeSizeSpec.«gap», «gap», denote_unfold] <;> rfl

/-- `def groups(n, k)` を翻訳した Lean のコード（引数はローカル変数 `n`, `k`）。 -/
def «groups» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← rangeM false (← lit 1) (← var "n")) "each_slice" [← var "k"]) "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «groups_eq» (call : Callee) : denote call IntRangeSizeSpec.«groups».body = «groups» call := by
  simp only [IntRangeSizeSpec.«groups», «groups», denote_unfold] <;> rfl

end SpinelSem.FromRuby.IntRangeSizeSpec.Code
