-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/prime.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.Prime

open SpinelSem

/-- `def prime?(n)` -/
def «prime?» : MethodDef where
  name := "prime?"
  params := ["n"]
  body := (.ite (.binop .lt (.var "n") (.int 2)) (.bool false) (.seq (.assign "i" (.int 2)) (.seq (.assign "r" (.bool true)) (.seq (.whileLoop (.binop .le (.binop .mul (.var "i") (.var "i")) (.var "n")) (.seq (.ite (.binop .eq (.binop .mod (.var "n") (.var "i")) (.int 0)) (.assign "r" (.bool false)) .nil) (.assign "i" (.binop .add (.var "i") (.int 1))))) (.var "r")))))

/-- `tests/programs/prime.rb` のプログラム全体。 -/
def program : Program := [
  .defn «prime?»,
  .expr (.puts [(.call "prime?" [(.int 2)])]),
  .expr (.puts [(.call "prime?" [(.int 91)])]),
  .expr (.puts [(.call "prime?" [(.int 97)])])]

end SpinelSem.FromRuby.Prime

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.Prime.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `def prime?(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «prime?» (call : Callee) : RubyM Value := do
  if (← binop .lt (← var "n") (← lit 2)).truthy then
    pure (.bool false)
  else
    let _ ← assign "i" (← lit 2)
    let _ ← assign "r" (.bool true)
    let _ ← whileM (do binop .le (← binop .mul (← var "i") (← var "i")) (← var "n")) (do
      let _ ← if (← binop .eq (← binop .mod (← var "n") (← var "i")) (← lit 0)).truthy then (do
          assign "r" (.bool false)
        ) else (do
          pure .nil
        )
      assign "i" (← binop .add (← var "i") (← lit 1))
    )
    var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «prime?_eq» (call : Callee) : denote call Prime.«prime?».body = «prime?» call := by
  simp only [Prime.«prime?», «prime?», denote_unfold] <;> rfl

end SpinelSem.FromRuby.Prime.Code
