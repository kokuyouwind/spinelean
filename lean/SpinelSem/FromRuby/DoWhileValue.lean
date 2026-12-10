-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/do_while_value.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.DoWhileValue

open SpinelSem

/-- `def first_hit(n, d)` -/
def «first_hit» : MethodDef where
  name := "first_hit"
  params := ["n", "d"]
  body := (.seq (.assign "i" (.int 0)) (.seq (.assign "x" (.doWhile (.seq (.assign "i" (.binop .add (.var "i") (.int 1))) (.ite (.binop .eq (.binop .mod (.var "i") (.var "d")) (.int 0)) (.brk (.var "i")) .nil)) (.binop .lt (.var "i") (.var "n")))) (.var "x")))

/-- `def last_square(n)` -/
def «last_square» : MethodDef where
  name := "last_square"
  params := ["n"]
  body := (.seq (.assign "i" (.int 0)) (.seq (.assign "x" (.int (-1))) (.seq (.whileLoop (.binop .lt (.var "i") (.var "n")) (.assign "x" (.seq (.assign "i" (.binop .add (.var "i") (.int 1))) (.binop .mul (.var "i") (.var "i"))))) (.var "x"))))

/-- `tests/programs/do_while_value.rb` のプログラム全体。 -/
def program : Program := [
  .defn «first_hit»,
  .defn «last_square»,
  .expr (.pOut [(.call "first_hit" [(.int 10), (.int 3)]), (.call "first_hit" [(.int 2), (.int 3)]), (.call "first_hit" [(.int 0), (.int 1)]), (.call "first_hit" [(.int 0), (.int 5)])]),
  .expr (.pOut [(.call "last_square" [(.int 0)]), (.call "last_square" [(.int 1)]), (.call "last_square" [(.int 4)])])]

end SpinelSem.FromRuby.DoWhileValue

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.DoWhileValue.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `def first_hit(n, d)` を翻訳した Lean のコード（引数はローカル変数 `n`, `d`）。 -/
def «first_hit» (call : Callee) : RubyM Value := do
  let _ ← assign "i" (← lit 0)
  let _ ← assign "x" (← doWhileM (do
    let _ ← assign "i" (← binop .add (← var "i") (← lit 1))
    if (← binop .eq (← binop .mod (← var "i") (← var "d")) (← lit 0)).truthy then
      breakM (← var "i")
    else
      pure .nil
  ) (do binop .lt (← var "i") (← var "n")))
  var "x"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «first_hit_eq» (call : Callee) : denote call DoWhileValue.«first_hit».body = «first_hit» call := by
  simp only [DoWhileValue.«first_hit», «first_hit», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `def last_square(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «last_square» (call : Callee) : RubyM Value := do
  let _ ← assign "i" (← lit 0)
  let _ ← assign "x" (← lit (-1))
  let _ ← whileM (do binop .lt (← var "i") (← var "n")) (do
    assign "x" (← (do
      let _ ← assign "i" (← binop .add (← var "i") (← lit 1))
      binop .mul (← var "i") (← var "i")
    ))
  )
  var "x"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «last_square_eq» (call : Callee) : denote call DoWhileValue.«last_square».body = «last_square» call := by
  simp only [DoWhileValue.«last_square», «last_square», denote_unfold] <;> rfl

end SpinelSem.FromRuby.DoWhileValue.Code
