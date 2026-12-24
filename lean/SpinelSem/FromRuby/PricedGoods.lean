-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/priced_goods.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.PricedGoods

open SpinelSem

/-- `module Discounted` の `def __sr_super_Discounted_price(n)` -/
def Discounted.«__sr_super_Discounted_price» : MethodDef where
  name := "__sr_super_Discounted_price"
  params := ["n"]
  body := (.binop .sub (.send .self "__sr_super_Goods_price" [(.var "n")]) (.int 50))

/-- `module Discounted` の `def price(n)` -/
def Discounted.«price» : MethodDef where
  name := "price"
  params := ["n"]
  body := (.send .self "__sr_super_Discounted_price" [(.var "n")])

/-- `module Discounted` -/
def «Discounted» : ClassDef where
  name := "Discounted"
  members := [.defn Discounted.«__sr_super_Discounted_price», .defn Discounted.«price»]
  isModule := true

/-- `module Taxed` の `def price(n)` -/
def Taxed.«price» : MethodDef where
  name := "price"
  params := ["n"]
  body := (.binop .div (.binop .mul (.send .self "__sr_super_Discounted_price" [(.var "n")]) (.int 110)) (.int 100))

/-- `module Taxed` -/
def «Taxed» : ClassDef where
  name := "Taxed"
  members := [.defn Taxed.«price»]
  isModule := true

/-- `class Goods` の `def __sr_super_Goods_price(n)` -/
def Goods.«__sr_super_Goods_price» : MethodDef where
  name := "__sr_super_Goods_price"
  params := ["n"]
  body := (.binop .mul (.var "n") (.int 100))

/-- `class Goods` の `def price(n)` -/
def Goods.«price» : MethodDef where
  name := "price"
  params := ["n"]
  body := (.send .self "__sr_super_Goods_price" [(.var "n")])

/-- `class Goods` -/
def «Goods» : ClassDef where
  name := "Goods"
  members := [.defn Goods.«__sr_super_Goods_price», .defn Goods.«price»]

/-- `class SaleGoods < Goods` -/
def «SaleGoods» : ClassDef where
  name := "SaleGoods"
  members := []
  parent := some "Goods"
  includes := ["Discounted", "Taxed"]

/-- `def total(a, b)` -/
def «total» : MethodDef where
  name := "total"
  params := ["a", "b"]
  body := (.binop .add (.send (.new "SaleGoods" []) "price" [(.var "a")]) (.send (.new "Goods" []) "price" [(.var "b")]))

/-- `tests/programs/priced_goods.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Discounted»,
  .classDef «Taxed»,
  .classDef «Goods»,
  .classDef «SaleGoods»,
  .defn «total»,
  .expr (.puts [(.send (.new "SaleGoods" []) "price" [(.int 1)])]),
  .expr (.puts [(.send (.new "SaleGoods" []) "price" [(.int 12)])]),
  .expr (.puts [(.send (.new "Goods" []) "price" [(.int 12)])]),
  .expr (.puts [(.call "total" [(.int 3), (.int 4)])])]

end SpinelSem.FromRuby.PricedGoods

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.PricedGoods.Code

open SpinelSem

/-- `module Discounted` の `def __sr_super_Discounted_price(n)` を翻訳した Lean のコード。 -/
def Discounted.«__sr_super_Discounted_price» (call : Callee) : RubyM Value := do
  binop .sub (← dispatch call (← selfVal) "__sr_super_Goods_price" [← var "n"]) (← lit 50)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Discounted.«__sr_super_Discounted_price_eq» (call : Callee) : denote call PricedGoods.Discounted.«__sr_super_Discounted_price».body = Discounted.«__sr_super_Discounted_price» call := by
  simp only [PricedGoods.Discounted.«__sr_super_Discounted_price», Discounted.«__sr_super_Discounted_price», denote_unfold] <;> rfl

/-- `module Discounted` の `def price(n)` を翻訳した Lean のコード。 -/
def Discounted.«price» (call : Callee) : RubyM Value := do
  dispatch call (← selfVal) "__sr_super_Discounted_price" [← var "n"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Discounted.«price_eq» (call : Callee) : denote call PricedGoods.Discounted.«price».body = Discounted.«price» call := by
  simp only [PricedGoods.Discounted.«price», Discounted.«price», denote_unfold] <;> rfl

/-- `module Taxed` の `def price(n)` を翻訳した Lean のコード。 -/
def Taxed.«price» (call : Callee) : RubyM Value := do
  binop .div (← binop .mul (← dispatch call (← selfVal) "__sr_super_Discounted_price" [← var "n"]) (← lit 110)) (← lit 100)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Taxed.«price_eq» (call : Callee) : denote call PricedGoods.Taxed.«price».body = Taxed.«price» call := by
  simp only [PricedGoods.Taxed.«price», Taxed.«price», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Goods` の `def __sr_super_Goods_price(n)` を翻訳した Lean のコード。 -/
def Goods.«__sr_super_Goods_price» (call : Callee) : RubyM Value := do
  binop .mul (← var "n") (← lit 100)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Goods.«__sr_super_Goods_price_eq» (call : Callee) : denote call PricedGoods.Goods.«__sr_super_Goods_price».body = Goods.«__sr_super_Goods_price» call := by
  simp only [PricedGoods.Goods.«__sr_super_Goods_price», Goods.«__sr_super_Goods_price», denote_unfold] <;> rfl

/-- `class Goods` の `def price(n)` を翻訳した Lean のコード。 -/
def Goods.«price» (call : Callee) : RubyM Value := do
  dispatch call (← selfVal) "__sr_super_Goods_price" [← var "n"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Goods.«price_eq» (call : Callee) : denote call PricedGoods.Goods.«price».body = Goods.«price» call := by
  simp only [PricedGoods.Goods.«price», Goods.«price», denote_unfold] <;> rfl

/-- `def total(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «total» (call : Callee) : RubyM Value := do
  binop .add (← dispatch call (← newObj call "SaleGoods" []) "price" [← var "a"]) (← dispatch call (← newObj call "Goods" []) "price" [← var "b"])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «total_eq» (call : Callee) : denote call PricedGoods.«total».body = «total» call := by
  simp only [PricedGoods.«total», «total», denote_unfold] <;> rfl

end SpinelSem.FromRuby.PricedGoods.Code
