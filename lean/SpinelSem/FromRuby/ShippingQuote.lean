-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/shipping_quote.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ShippingQuote

open SpinelSem

/-- `class Shipping` の `def quote(price, &fee)` -/
def Shipping.«quote» : MethodDef where
  name := "quote"
  params := ["price"]
  body := (.send (.var "fee") "call" [(.var "price")])
  blockParam := some "fee"

/-- `class Shipping` -/
def «Shipping» : ClassDef where
  name := "Shipping"
  members := [.defn Shipping.«quote»]

/-- `class GiftShipping` の `def quote(price, &fee)` -/
def GiftShipping.«quote» : MethodDef where
  name := "quote"
  params := ["price"]
  body := (.callProc "Shipping#quote" [.self, (.var "price")] (.procLit false ["x"] ["fee"] (.binop .add (.send (.cvar "fee") "call" [(.var "x")]) (.int 300))))
  blockParam := some "fee"

/-- `class GiftShipping < Shipping` -/
def «GiftShipping» : ClassDef where
  name := "GiftShipping"
  members := [.defn GiftShipping.«quote»]
  parent := some "Shipping"

/-- `def total(shipping, price)` -/
def «total» : MethodDef where
  name := "total"
  params := ["shipping", "price"]
  body := (.sendProc (.var "shipping") "quote" [(.var "price")] (.procLit false ["x"] [] (.binop .div (.var "x") (.int 10))))

/-- `tests/programs/shipping_quote.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Shipping»,
  .classDef «GiftShipping»,
  .defn «total»,
  .expr (.pOut [(.call "total" [(.new "Shipping" []), (.int 1000)])]),
  .expr (.pOut [(.call "total" [(.new "GiftShipping" []), (.int 1000)])])]

end SpinelSem.FromRuby.ShippingQuote

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ShippingQuote.Code

open SpinelSem

/-- `class Shipping` の `def quote(price, &fee)` を翻訳した Lean のコード。 -/
def Shipping.«quote» (call : Callee) : RubyM Value := do
  dispatch call (← var "fee") "call" [← var "price"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Shipping.«quote_eq» (call : Callee) : denote call ShippingQuote.Shipping.«quote».body = Shipping.«quote» call := by
  simp only [ShippingQuote.Shipping.«quote», Shipping.«quote», denote_unfold] <;> rfl

/-- `class GiftShipping` の `def quote(price, &fee)` を翻訳した Lean のコード。 -/
def GiftShipping.«quote» (call : Callee) : RubyM Value := do
  callProcM call "Shipping#quote" [← selfVal, ← var "price"] (← procM false ["x"] ["fee"] (.binop .add (.send (.cvar "fee") "call" [(.var "x")]) (.int 300))) true

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem GiftShipping.«quote_eq» (call : Callee) : denote call ShippingQuote.GiftShipping.«quote».body = GiftShipping.«quote» call := by
  simp only [ShippingQuote.GiftShipping.«quote», GiftShipping.«quote», denote_unfold] <;> rfl

/-- `def total(shipping, price)` を翻訳した Lean のコード（引数はローカル変数 `shipping`, `price`）。 -/
def «total» (call : Callee) : RubyM Value := do
  sendProcM call (← var "shipping") "quote" [← var "price"] (← procM false ["x"] [] (.binop .div (.var "x") (.int 10))) true

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «total_eq» (call : Callee) : denote call ShippingQuote.«total».body = «total» call := by
  simp only [ShippingQuote.«total», «total», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ShippingQuote.Code
