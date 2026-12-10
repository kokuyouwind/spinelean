-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/while_next.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.WhileNext

open SpinelSem

/-- `def odd_sum(n)` -/
def «odd_sum» : MethodDef where
  name := "odd_sum"
  params := ["n"]
  body := (.seq (.assign "i" (.int 0)) (.seq (.assign "s" (.int 0)) (.seq (.whileLoop (.binop .lt (.var "i") (.var "n")) (.seq (.assign "i" (.binop .add (.var "i") (.int 1))) (.seq (.ite (.binop .eq (.binop .mod (.var "i") (.int 2)) (.int 0)) (.next .nil) .nil) (.assign "s" (.binop .add (.var "s") (.var "i")))))) (.var "s"))))

/-- `def first_multiple(n, d)` -/
def «first_multiple» : MethodDef where
  name := "first_multiple"
  params := ["n", "d"]
  body := (.seq (.assign "i" (.int 0)) (.seq (.assign "r" .nil) (.seq (.whileLoop (.binop .lt (.var "i") (.var "n")) (.seq (.assign "i" (.binop .add (.var "i") (.int 1))) (.seq (.ite (.binop .ne (.binop .mod (.var "i") (.var "d")) (.int 0)) (.next .nil) .nil) (.seq (.assign "r" (.var "i")) (.brk .nil))))) (.var "r"))))

/-- `tests/programs/while_next.rb` のプログラム全体。 -/
def program : Program := [
  .defn «odd_sum»,
  .defn «first_multiple»,
  .expr (.pOut [(.call "odd_sum" [(.int 0)]), (.call "odd_sum" [(.int 1)]), (.call "odd_sum" [(.int 6)]), (.call "odd_sum" [(.int 7)])]),
  .expr (.pOut [(.call "first_multiple" [(.int 10), (.int 3)]), (.call "first_multiple" [(.int 2), (.int 3)]), (.call "first_multiple" [(.int 5), (.int 5)])])]

end SpinelSem.FromRuby.WhileNext

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.WhileNext.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `def odd_sum(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «odd_sum» (call : Callee) : RubyM Value := do
  let _ ← assign "i" (← lit 0)
  let _ ← assign "s" (← lit 0)
  let _ ← whileM (do binop .lt (← var "i") (← var "n")) (do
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
theorem «odd_sum_eq» (call : Callee) : denote call WhileNext.«odd_sum».body = «odd_sum» call := by
  simp only [WhileNext.«odd_sum», «odd_sum», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `def first_multiple(n, d)` を翻訳した Lean のコード（引数はローカル変数 `n`, `d`）。 -/
def «first_multiple» (call : Callee) : RubyM Value := do
  let _ ← assign "i" (← lit 0)
  let _ ← assign "r" .nil
  let _ ← whileM (do binop .lt (← var "i") (← var "n")) (do
    let _ ← assign "i" (← binop .add (← var "i") (← lit 1))
    let _ ← if (← binop .ne (← binop .mod (← var "i") (← var "d")) (← lit 0)).truthy then (do
        nextM .nil
      ) else (do
        pure .nil
      )
    let _ ← assign "r" (← var "i")
    breakM .nil
  )
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «first_multiple_eq» (call : Callee) : denote call WhileNext.«first_multiple».body = «first_multiple» call := by
  simp only [WhileNext.«first_multiple», «first_multiple», denote_unfold] <;> rfl

end SpinelSem.FromRuby.WhileNext.Code
