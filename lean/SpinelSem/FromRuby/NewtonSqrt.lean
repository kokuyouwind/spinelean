-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/newton_sqrt.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.NewtonSqrt

open SpinelSem

/-- `def sqrt_newton(a, n)` -/
def «sqrt_newton» : MethodDef where
  name := "sqrt_newton"
  params := ["a", "n"]
  body := (.seq (.assign "x" (.var "a")) (.seq (.assign "i" (.int 0)) (.seq (.whileLoop (.binop .lt (.var "i") (.var "n")) (.seq (.assign "x" (.binop .div (.binop .add (.var "x") (.binop .div (.var "a") (.var "x"))) (.float 20 (-1)))) (.assign "i" (.binop .add (.var "i") (.int 1))))) (.var "x"))))

/-- `tests/programs/newton_sqrt.rb` のプログラム全体。 -/
def program : Program := [
  .defn «sqrt_newton»,
  .expr (.puts [(.call "sqrt_newton" [(.float 90 (-1)), (.int 6)])]),
  .expr (.puts [(.call "sqrt_newton" [(.float 20 (-1)), (.int 6)])]),
  .expr (.puts [(.binop .mul (.call "sqrt_newton" [(.float 20 (-1)), (.int 6)]) (.call "sqrt_newton" [(.float 20 (-1)), (.int 6)]))]),
  .expr (.puts [(.binop .lt (.call "sqrt_newton" [(.float 20 (-1)), (.int 6)]) (.float 14142135623730951 (-16)))])]

end SpinelSem.FromRuby.NewtonSqrt

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.NewtonSqrt.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def sqrt_newton(a, n)` を翻訳した Lean のコード（引数はローカル変数 `a`, `n`）。 -/
def «sqrt_newton» (call : Callee) : RubyM Value := do
  let _ ← assign "x" (← var "a")
  let _ ← assign "i" (← lit 0)
  let _ ← whileM (do binop .lt (← var "i") (← var "n")) (do
    let _ ← assign "x" (← binop .div (← binop .add (← var "x") (← binop .div (← var "a") (← var "x"))) (← floatLitM 20 (-1)))
    assign "i" (← binop .add (← var "i") (← lit 1))
  )
  var "x"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «sqrt_newton_eq» (call : Callee) : denote call NewtonSqrt.«sqrt_newton».body = «sqrt_newton» call := by
  simp only [NewtonSqrt.«sqrt_newton», «sqrt_newton», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.NewtonSqrt.Code
