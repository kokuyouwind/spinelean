-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/sale_price.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.SalePrice

open SpinelSem

/-- `def price(n)` -/
def «price» : MethodDef where
  name := "price"
  params := ["n"]
  body := (.ite (.send .nil "%conv" [(.str "%same"), (.send (.const "$__sr_1") "[]" [(.int 0)]), (.int 1)]) (.binop .mul (.var "n") (.int 100)) (.binop .mul (.var "n") (.int 50)))

/-- `def start_sale(open)` -/
def «start_sale» : MethodDef where
  name := "start_sale"
  params := ["open"]
  body := (.ite (.var "open") (.seq (.send (.const "$__sr_1") "[]=" [(.int 0), (.int 2)]) (.sym "price")) .nil)

/-- `tests/programs/sale_price.rb` のプログラム全体。 -/
def program : Program := [
  .expr (.seq (.constSet "$__sr_1" (.arr [.nil])) (.send (.const "$__sr_1") "[]=" [(.int 0), (.int 1)])),
  .defn «price»,
  .defn «start_sale»,
  .expr (.pOut [(.call "price" [(.int 3)])]),
  .expr (.call "start_sale" [(.bool false)]),
  .expr (.pOut [(.call "price" [(.int 3)])]),
  .expr (.call "start_sale" [(.bool true)]),
  .expr (.pOut [(.call "price" [(.int 3)])])]

end SpinelSem.FromRuby.SalePrice

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.SalePrice.Code

open SpinelSem

/-- `def price(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «price» (call : Callee) : RubyM Value := do
  if (← dispatch call .nil "%conv" [← strLit "%same", ← dispatch call (← constM "$__sr_1") "[]" [← lit 0], ← lit 1]).truthy then
    binop .mul (← var "n") (← lit 100)
  else
    binop .mul (← var "n") (← lit 50)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «price_eq» (call : Callee) : denote call SalePrice.«price».body = «price» call := by
  simp only [SalePrice.«price», «price», denote_unfold] <;> rfl

/-- `def start_sale(open)` を翻訳した Lean のコード（引数はローカル変数 `open`）。 -/
def «start_sale» (call : Callee) : RubyM Value := do
  if (← var "open").truthy then
    let _ ← dispatch call (← constM "$__sr_1") "[]=" [← lit 0, ← lit 2]
    symLit "price"
  else
    pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «start_sale_eq» (call : Callee) : denote call SalePrice.«start_sale».body = «start_sale» call := by
  simp only [SalePrice.«start_sale», «start_sale», denote_unfold] <;> rfl

end SpinelSem.FromRuby.SalePrice.Code
