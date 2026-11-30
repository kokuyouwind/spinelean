-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/collatz.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.Collatz

open SpinelSem

/-- `def collatz_steps(n)` -/
def «collatz_steps» : MethodDef where
  name := "collatz_steps"
  params := ["n"]
  body := (.seq (.assign "steps" (.int 0)) (.seq (.whileLoop (.binop .ne (.var "n") (.int 1)) (.seq (.ite (.binop .eq (.binop .mod (.var "n") (.int 2)) (.int 0)) (.assign "n" (.binop .div (.var "n") (.int 2))) (.assign "n" (.binop .add (.binop .mul (.int 3) (.var "n")) (.int 1)))) (.assign "steps" (.binop .add (.var "steps") (.int 1))))) (.var "steps")))

/-- `tests/programs/collatz.rb` のプログラム全体。 -/
def program : Program := [
  .defn «collatz_steps»,
  .expr (.puts [(.call "collatz_steps" [(.int 1)])]),
  .expr (.puts [(.call "collatz_steps" [(.int 6)])]),
  .expr (.puts [(.call "collatz_steps" [(.int 27)])])]

end SpinelSem.FromRuby.Collatz

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.Collatz.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def collatz_steps(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «collatz_steps» (call : Callee) : RubyM Value := do
  let _ ← assign "steps" (← lit 0)
  let _ ← whileM (do binop .ne (← var "n") (← lit 1)) (do
    let _ ← if (← binop .eq (← binop .mod (← var "n") (← lit 2)) (← lit 0)).truthy then (do
        assign "n" (← binop .div (← var "n") (← lit 2))
      ) else (do
        assign "n" (← binop .add (← binop .mul (← lit 3) (← var "n")) (← lit 1))
      )
    assign "steps" (← binop .add (← var "steps") (← lit 1))
  )
  var "steps"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «collatz_steps_eq» (call : Callee) : denote call Collatz.«collatz_steps».body = «collatz_steps» call := by
  simp only [Collatz.«collatz_steps», «collatz_steps», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.Collatz.Code
