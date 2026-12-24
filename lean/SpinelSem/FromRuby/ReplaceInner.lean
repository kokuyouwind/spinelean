-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/replace_inner.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ReplaceInner

open SpinelSem

/-- `def replace_inner(xs, ys)` -/
def «replace_inner» : MethodDef where
  name := "replace_inner"
  params := ["xs", "ys"]
  body := (.seq (.send (.var "xs") "[]=" [(.range (.int 1) (.int (-1)) true), (.var "ys")]) (.var "xs"))

/-- `tests/programs/replace_inner.rb` のプログラム全体。 -/
def program : Program := [
  .defn «replace_inner»,
  .expr (.pOut [(.call "replace_inner" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4)]), (.arr [(.int 9)])])]),
  .expr (.pOut [(.call "replace_inner" [(.arr [(.int 1), (.int 2)]), (.arr [(.int 7), (.int 8), (.int 9)])])]),
  .expr (.pOut [(.call "replace_inner" [(.arr [(.sym "first"), (.int 0), (.sym "last")]), (.arr [])])]),
  .expr (.assign "row" (.arr [(.str "|"), (.int 0), (.str "|")])),
  .expr (.call "replace_inner" [(.var "row"), (.arr [(.int 1), (.int 2)])]),
  .expr (.pOut [(.var "row")]),
  .expr (.assign "row" (.arr [(.int 1), (.int 2), (.int 3)])),
  .expr (.pOut [(.call "replace_inner" [(.var "row"), (.var "row")])])]

end SpinelSem.FromRuby.ReplaceInner

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ReplaceInner.Code

open SpinelSem

/-- `def replace_inner(xs, ys)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `ys`）。 -/
def «replace_inner» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← var "xs") "[]=" [← rangeM true (← lit 1) (← lit (-1)), ← var "ys"]
  var "xs"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «replace_inner_eq» (call : Callee) : denote call ReplaceInner.«replace_inner».body = «replace_inner» call := by
  simp only [ReplaceInner.«replace_inner», «replace_inner», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ReplaceInner.Code
