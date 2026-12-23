-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/keyword_price.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.KeywordPrice

open SpinelSem

/-- `def price(unit, qty, off)` -/
def «price» : MethodDef where
  name := "price"
  params := ["unit", "qty", "off"]
  body := (.seq (.assign "total" (.binop .mul (.var "unit") (.var "qty"))) (.ite (.binop .gt (.var "off") (.var "total")) (.int 0) (.binop .sub (.var "total") (.var "off"))))

/-- `tests/programs/keyword_price.rb` のプログラム全体。 -/
def program : Program := [
  .defn «price»,
  .expr (.puts [(.call "price" [(.int 120), (.int 1), (.int 0)])]),
  .expr (.puts [(.call "price" [(.int 120), (.int 3), (.int 0)])]),
  .expr (.puts [(.call "price" [(.int 120), (.int 2), (.int 50)])]),
  .expr (.puts [(.call "price" [(.int 10), (.int 1), (.int 30)])])]

end SpinelSem.FromRuby.KeywordPrice

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.KeywordPrice.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `def price(unit, qty, off)` を翻訳した Lean のコード（引数はローカル変数 `unit`, `qty`, `off`）。 -/
def «price» (call : Callee) : RubyM Value := do
  let _ ← assign "total" (← binop .mul (← var "unit") (← var "qty"))
  if (← binop .gt (← var "off") (← var "total")).truthy then
    lit 0
  else
    binop .sub (← var "total") (← var "off")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «price_eq» (call : Callee) : denote call KeywordPrice.«price».body = «price» call := by
  simp only [KeywordPrice.«price», «price», denote_unfold] <;> rfl

end SpinelSem.FromRuby.KeywordPrice.Code
