-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/order_shipping.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.OrderShipping

open SpinelSem

/-- `def shipping_fee(subtotal)` -/
def «shipping_fee» : MethodDef where
  name := "shipping_fee"
  params := ["subtotal"]
  body := (.ite (.binop .ge (.var "subtotal") (.const "FREE_FROM")) (.int 0) (.int 600))

/-- `def order_total(subtotal)` -/
def «order_total» : MethodDef where
  name := "order_total"
  params := ["subtotal"]
  body := (.binop .add (.var "subtotal") (.call "shipping_fee" [(.var "subtotal")]))

/-- `tests/programs/order_shipping.rb` のプログラム全体。 -/
def program : Program := [
  .expr (.constSet "FREE_FROM" (.int 5000)),
  .defn «shipping_fee»,
  .expr (.ite (.bool false) (.puts [(.call "shipping_fee" [(.int 100)])]) .nil),
  .defn «order_total»,
  .expr (.ite (.bool true) (.seq (.puts [(.call "order_total" [(.int 1200)])]) (.seq (.puts [(.call "order_total" [(.int 4999)])]) (.puts [(.call "order_total" [(.int 5000)])]))) .nil)]

end SpinelSem.FromRuby.OrderShipping

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.OrderShipping.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `def shipping_fee(subtotal)` を翻訳した Lean のコード（引数はローカル変数 `subtotal`）。 -/
def «shipping_fee» (call : Callee) : RubyM Value := do
  if (← binop .ge (← var "subtotal") (← constM "FREE_FROM")).truthy then
    lit 0
  else
    lit 600

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «shipping_fee_eq» (call : Callee) : denote call OrderShipping.«shipping_fee».body = «shipping_fee» call := by
  simp only [OrderShipping.«shipping_fee», «shipping_fee», denote_unfold] <;> rfl

/-- `def order_total(subtotal)` を翻訳した Lean のコード（引数はローカル変数 `subtotal`）。 -/
def «order_total» (call : Callee) : RubyM Value := do
  binop .add (← var "subtotal") (← call "shipping_fee" [← var "subtotal"])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «order_total_eq» (call : Callee) : denote call OrderShipping.«order_total».body = «order_total» call := by
  simp only [OrderShipping.«order_total», «order_total», denote_unfold] <;> rfl

end SpinelSem.FromRuby.OrderShipping.Code
