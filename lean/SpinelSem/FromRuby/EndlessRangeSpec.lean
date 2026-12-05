-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/endless_range_spec.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EndlessRangeSpec

open SpinelSem

/-- `def tri(b)` -/
def «tri» : MethodDef where
  name := "tri"
  params := ["b"]
  body := (.send (.range (.int 1) (.var "b") false) "sum" [])

/-- `def grade(n)` -/
def «grade» : MethodDef where
  name := "grade"
  params := ["n"]
  body := (.caseWhen (.var "n") [[(.frange .nil (.int 59) false)], [(.range 60 80 true)], [(.frange (.int 80) .nil false)]] [(.str "F"), (.str "B"), (.str "A"), .nil])

/-- `def from(a, n)` -/
def «from» : MethodDef where
  name := "from"
  params := ["a", "n"]
  body := (.send (.range (.var "a") .nil false) "first" [(.var "n")])

/-- `tests/programs/endless_range_spec.rb` のプログラム全体。 -/
def program : Program := [
  .defn «tri»,
  .defn «grade»,
  .defn «from»,
  .expr (.pOut [(.call "tri" [(.float 45 (-1))])]),
  .expr (.pOut [(.call "tri" [(.float 40 (-1))])]),
  .expr (.pOut [(.call "tri" [(.float 5 (-1))])]),
  .expr (.pOut [(.call "tri" [(.neg (.float 35 (-1)))])]),
  .expr (.pOut [(.call "grade" [(.int 95)])]),
  .expr (.pOut [(.call "grade" [(.int 80)])]),
  .expr (.pOut [(.call "grade" [(.int 79)])]),
  .expr (.pOut [(.call "grade" [(.int 60)])]),
  .expr (.pOut [(.call "grade" [(.int 59)])]),
  .expr (.pOut [(.call "grade" [(.int (-1))])]),
  .expr (.pOut [(.call "from" [(.int 3), (.int 4)])]),
  .expr (.pOut [(.call "from" [(.int (-2)), (.int 3)])]),
  .expr (.pOut [(.call "from" [(.int 5), (.int 0)])])]

end SpinelSem.FromRuby.EndlessRangeSpec

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EndlessRangeSpec.Code

open SpinelSem

/-- `def tri(b)` を翻訳した Lean のコード（引数はローカル変数 `b`）。 -/
def «tri» (call : Callee) : RubyM Value := do
  dispatch call (← rangeM false (← lit 1) (← var "b")) "sum" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «tri_eq» (call : Callee) : denote call EndlessRangeSpec.«tri».body = «tri» call := by
  simp only [EndlessRangeSpec.«tri», «tri», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `def grade(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «grade» (call : Callee) : RubyM Value := do
  caseM (← var "n") [[(.frange .nil (.int 59) false)], [(.range 60 80 true)], [(.frange (.int 80) .nil false)]] [
    (do
      strLit "F"
    ),
    (do
      strLit "B"
    ),
    (do
      strLit "A"
    ),
    (do
      pure .nil
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «grade_eq» (call : Callee) : denote call EndlessRangeSpec.«grade».body = «grade» call := by
  simp only [EndlessRangeSpec.«grade», «grade», denote_unfold] <;> rfl

/-- `def from(a, n)` を翻訳した Lean のコード（引数はローカル変数 `a`, `n`）。 -/
def «from» (call : Callee) : RubyM Value := do
  dispatch call (← rangeM false (← var "a") .nil) "first" [← var "n"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «from_eq» (call : Callee) : denote call EndlessRangeSpec.«from».body = «from» call := by
  simp only [EndlessRangeSpec.«from», «from», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EndlessRangeSpec.Code
