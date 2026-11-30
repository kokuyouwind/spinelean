-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/digits_str.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.DigitsStr

open SpinelSem

/-- `def digits_str(n)` -/
def «digits_str» : MethodDef where
  name := "digits_str"
  params := ["n"]
  body := (.ite (.binop .lt (.var "n") (.int 10)) (.send (.var "n") "to_s" []) (.binop .add (.call "digits_str" [(.binop .div (.var "n") (.int 10))]) (.send (.binop .mod (.var "n") (.int 10)) "to_s" [])))

/-- `tests/programs/digits_str.rb` のプログラム全体。 -/
def program : Program := [
  .defn «digits_str»,
  .expr (.puts [(.call "digits_str" [(.int 0)])]),
  .expr (.puts [(.call "digits_str" [(.int 7)])]),
  .expr (.puts [(.call "digits_str" [(.int 1203)])]),
  .expr (.puts [(.call "digits_str" [(.int 9223372036854775807)])]),
  .expr (.puts [(.binop .eq (.call "digits_str" [(.int 1203)]) (.send (.int 1203) "to_s" []))])]

end SpinelSem.FromRuby.DigitsStr

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.DigitsStr.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def digits_str(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «digits_str» (call : Callee) : RubyM Value := do
  if (← binop .lt (← var "n") (← lit 10)).truthy then
    dispatch call (← var "n") "to_s" []
  else
    binop .add (← call "digits_str" [← binop .div (← var "n") (← lit 10)]) (← dispatch call (← binop .mod (← var "n") (← lit 10)) "to_s" [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «digits_str_eq» (call : Callee) : denote call DigitsStr.«digits_str».body = «digits_str» call := by
  simp only [DigitsStr.«digits_str», «digits_str», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.DigitsStr.Code
