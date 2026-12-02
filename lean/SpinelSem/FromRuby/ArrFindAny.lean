-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/arr_find_any.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArrFindAny

open SpinelSem

/-- `def first_over(xs, t)` -/
def «first_over» : MethodDef where
  name := "first_over"
  params := ["xs", "t"]
  body := (.sendBlock (.var "xs") "find" [] ["x"] ["x"] (.binop .gt (.var "x") (.var "t")))

/-- `def any_over(xs, t)` -/
def «any_over» : MethodDef where
  name := "any_over"
  params := ["xs", "t"]
  body := (.sendBlock (.var "xs") "any?" [] ["x"] ["x"] (.binop .gt (.var "x") (.var "t")))

/-- `tests/programs/arr_find_any.rb` のプログラム全体。 -/
def program : Program := [
  .defn «first_over»,
  .defn «any_over»,
  .expr (.pOut [(.call "first_over" [(.arr [(.int 3), (.int 8), (.int 1), (.int 9)]), (.int 5)])]),
  .expr (.pOut [(.call "first_over" [(.arr [(.int 1), (.int 2)]), (.int 5)])]),
  .expr (.pOut [(.call "any_over" [(.arr [(.int 1), (.int 7)]), (.int 5)])]),
  .expr (.pOut [(.call "any_over" [(.arr []), (.int 5)])])]

end SpinelSem.FromRuby.ArrFindAny

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArrFindAny.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def first_over(xs, t)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `t`）。 -/
def «first_over» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "find" [] (blockM ["x"] ["x"] (do
    binop .gt (← var "x") (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «first_over_eq» (call : Callee) : denote call ArrFindAny.«first_over».body = «first_over» call := by
  simp only [ArrFindAny.«first_over», «first_over», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def any_over(xs, t)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `t`）。 -/
def «any_over» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "any?" [] (blockM ["x"] ["x"] (do
    binop .gt (← var "x") (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «any_over_eq» (call : Callee) : denote call ArrFindAny.«any_over».body = «any_over» call := by
  simp only [ArrFindAny.«any_over», «any_over», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.ArrFindAny.Code
