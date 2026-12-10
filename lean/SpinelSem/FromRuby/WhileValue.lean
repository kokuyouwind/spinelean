-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/while_value.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.WhileValue

open SpinelSem

/-- `def first_multiple_v(n, d)` -/
def «first_multiple_v» : MethodDef where
  name := "first_multiple_v"
  params := ["n", "d"]
  body := (.seq (.assign "i" (.int 0)) (.seq (.assign "r" (.whileLoop (.binop .lt (.var "i") (.var "n")) (.seq (.assign "i" (.binop .add (.var "i") (.int 1))) (.seq (.ite (.binop .ne (.binop .mod (.var "i") (.var "d")) (.int 0)) (.next .nil) .nil) (.brk (.var "i")))))) (.var "r")))

/-- `def odd_sum_until(n)` -/
def «odd_sum_until» : MethodDef where
  name := "odd_sum_until"
  params := ["n"]
  body := (.seq (.assign "i" (.int 0)) (.seq (.assign "s" (.int 0)) (.seq (.whileLoop (.notOp (.binop .ge (.var "i") (.var "n"))) (.seq (.assign "i" (.binop .add (.var "i") (.int 1))) (.seq (.ite (.binop .eq (.binop .mod (.var "i") (.int 2)) (.int 0)) (.next .nil) .nil) (.assign "s" (.binop .add (.var "s") (.var "i")))))) (.var "s"))))

/-- `tests/programs/while_value.rb` のプログラム全体。 -/
def program : Program := [
  .defn «first_multiple_v»,
  .defn «odd_sum_until»,
  .expr (.pOut [(.call "first_multiple_v" [(.int 10), (.int 3)]), (.call "first_multiple_v" [(.int 2), (.int 3)]), (.call "first_multiple_v" [(.int 5), (.int 5)])]),
  .expr (.pOut [(.call "odd_sum_until" [(.int 0)]), (.call "odd_sum_until" [(.int 1)]), (.call "odd_sum_until" [(.int 6)]), (.call "odd_sum_until" [(.int 7)])])]

end SpinelSem.FromRuby.WhileValue

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.WhileValue.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `def first_multiple_v(n, d)` を翻訳した Lean のコード（引数はローカル変数 `n`, `d`）。 -/
def «first_multiple_v» (call : Callee) : RubyM Value := do
  let _ ← assign "i" (← lit 0)
  let _ ← assign "r" (← whileM (do binop .lt (← var "i") (← var "n")) (do
    let _ ← assign "i" (← binop .add (← var "i") (← lit 1))
    let _ ← if (← binop .ne (← binop .mod (← var "i") (← var "d")) (← lit 0)).truthy then (do
        nextM .nil
      ) else (do
        pure .nil
      )
    breakM (← var "i")
  ))
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «first_multiple_v_eq» (call : Callee) : denote call WhileValue.«first_multiple_v».body = «first_multiple_v» call := by
  simp only [WhileValue.«first_multiple_v», «first_multiple_v», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `def odd_sum_until(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «odd_sum_until» (call : Callee) : RubyM Value := do
  let _ ← assign "i" (← lit 0)
  let _ ← assign "s" (← lit 0)
  let _ ← whileM (do notM (← binop .ge (← var "i") (← var "n"))) (do
    let _ ← assign "i" (← binop .add (← var "i") (← lit 1))
    let _ ← if (← binop .eq (← binop .mod (← var "i") (← lit 2)) (← lit 0)).truthy then (do
        nextM .nil
      ) else (do
        pure .nil
      )
    assign "s" (← binop .add (← var "s") (← var "i"))
  )
  var "s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «odd_sum_until_eq» (call : Callee) : denote call WhileValue.«odd_sum_until».body = «odd_sum_until» call := by
  simp only [WhileValue.«odd_sum_until», «odd_sum_until», denote_unfold] <;> rfl

end SpinelSem.FromRuby.WhileValue.Code
