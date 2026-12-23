-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/sort_block_stable.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.SortBlockStable

open SpinelSem

/-- `def by_last_digit(xs)` -/
def «by_last_digit» : MethodDef where
  name := "by_last_digit"
  params := ["xs"]
  body := (.sendBlock (.var "xs") "sort" [] ["a", "b"] ["a", "b"] (.send (.binop .mod (.var "a") (.int 10)) "<=>" [(.binop .mod (.var "b") (.int 10))]))

/-- `tests/programs/sort_block_stable.rb` のプログラム全体。 -/
def program : Program := [
  .defn «by_last_digit»,
  .expr (.pOut [(.call "by_last_digit" [(.arr [(.int 31), (.int 12), (.int 23), (.int 9), (.int 40)])])]),
  .expr (.assign "xs" (.arr [(.int 15), (.int 4), (.int 28)])),
  .expr (.pOut [(.call "by_last_digit" [(.var "xs")])]),
  .expr (.pOut [(.var "xs")])]

end SpinelSem.FromRuby.SortBlockStable

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.SortBlockStable.Code

open SpinelSem

/-- `def by_last_digit(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «by_last_digit» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "sort" [] (blockM ["a", "b"] ["a", "b"] (do
    dispatch call (← binop .mod (← var "a") (← lit 10)) "<=>" [← binop .mod (← var "b") (← lit 10)]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «by_last_digit_eq» (call : Callee) : denote call SortBlockStable.«by_last_digit».body = «by_last_digit» call := by
  simp only [SortBlockStable.«by_last_digit», «by_last_digit», denote_unfold] <;> rfl

end SpinelSem.FromRuby.SortBlockStable.Code
