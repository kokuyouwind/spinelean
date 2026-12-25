-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hook_discount.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HookDiscount

open SpinelSem

/-- `module Discountable` -/
def «Discountable» : ClassDef where
  name := "Discountable"
  members := []
  isModule := true

/-- `class Item` -/
def «Item» : ClassDef where
  name := "Item"
  members := []
  includes := ["Discountable"]

/-- `class Item` の `def discounted()` -/
def Item.«discounted» : MethodDef where
  name := "discounted"
  params := []
  body := (.ite (.binop .gt (.send .self "price" []) (.const "Discountable::OFF")) (.binop .sub (.send .self "price" []) (.const "Discountable::OFF")) (.int 0))

/-- `class Item` の `def initialize(price)` -/
def Item.«initialize» : MethodDef where
  name := "initialize"
  params := ["price"]
  body := (.ivarSet "@price" (.var "price"))

/-- `class Item` の `def self.label()` -/
def Item.«self.label» : MethodDef where
  name := "label"
  params := []
  body := (.send (.const "$@Item@label") "[]" [(.int 0)])

/-- `class Item`（本体の続き） -/
def «Item%2» : ClassDef where
  name := "Item"
  members := [.defn Item.«discounted», .reader "price", .defn Item.«initialize»]
  includes := ["Discountable"]
  smethods := [Item.«self.label»]
  again := true

/-- `class Item` の `def times2()` -/
def Item.«times2» : MethodDef where
  name := "times2"
  params := []
  body := (.binop .mul (.send .self "price" []) (.int 2))

/-- `class Item` の `def times3()` -/
def Item.«times3» : MethodDef where
  name := "times3"
  params := []
  body := (.binop .mul (.send .self "price" []) (.int 3))

/-- `class Item`（本体の続き） -/
def «Item%3» : ClassDef where
  name := "Item"
  members := [.defn Item.«discounted», .reader "price", .defn Item.«initialize», .defn Item.«times2», .defn Item.«times3»]
  includes := ["Discountable"]
  smethods := [Item.«self.label»]
  again := true

/-- `def discounted_price(price)` -/
def «discounted_price» : MethodDef where
  name := "discounted_price"
  params := ["price"]
  body := (.send (.new "Item" [(.var "price")]) "discounted" [])

/-- `def pack_price(item)` -/
def «pack_price» : MethodDef where
  name := "pack_price"
  params := ["item"]
  body := (.send (.var "item") "times3" [])

/-- `tests/programs/hook_discount.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Discountable»,
  .expr (.seq (.constSet "$__sr_3" (.arr [.nil])) (.seq (.constSet "$__sr_4" (.arr [.nil])) (.seq (.constSet "$@Item@label" (.arr [.nil])) (.constSet "Discountable::OFF" (.int 30))))),
  .classDef «Item»,
  .expr (.send (.const "$@Item@label") "[]=" [(.int 0), (.interp [(.send (.send .nil "%conv" [(.str "%class_const"), (.str "Item")]) "name" []), (.str ": "), (.const "Discountable::OFF"), (.str " off")])]),
  .classDef «Item%2»,
  .expr (.send (.const "$__sr_3") "[]=" [(.int 0), (.str "2")]),
  .expr (.send (.const "$__sr_4") "[]=" [(.int 0), (.str "3")]),
  .classDef «Item%3»,
  .defn «discounted_price»,
  .defn «pack_price»,
  .expr (.assign "steps" (.arr [(.procLit true ["__sr_7"] [] (.seq (.ite (.orOp (.binop .lt (.send (.var "__sr_7") "size" []) (.int 1)) (.binop .gt (.send (.var "__sr_7") "size" []) (.int 2))) (.raiseC "ArgumentError" (.interp [(.str "wrong number of arguments (given "), (.send (.var "__sr_7") "size" []), (.str ", expected 1..2)")])) .nil) (.seq (.assign "price" (.send (.var "__sr_7") "[]" [(.int 0)])) (.seq (.assign "by" (.ite (.binop .gt (.send (.var "__sr_7") "size" []) (.int 1)) (.send (.var "__sr_7") "[]" [(.int 1)]) (.int 1))) (.binop .add (.var "price") (.var "by")))))), (.procLit false ["__sr_8"] [] (.seq (.ite (.andOp (.binop .eq (.send (.var "__sr_8") "size" []) (.int 1)) (.isA (.send (.var "__sr_8") "[]" [(.int 0)]) "Array")) (.assign "__sr_8" (.send (.var "__sr_8") "[]" [(.int 0)])) .nil) (.seq (.assign "price" (.send (.var "__sr_8") "[]" [(.int 0)])) (.seq (.assign "more" (.send (.var "__sr_8") "drop" [(.int 1)])) (.binop .mul (.var "price") (.binop .add (.send (.var "more") "size" []) (.int 2)))))))])),
  .expr (.pOut [(.call "Item.label" [])]),
  .expr (.pOut [(.call "discounted_price" [(.int 100)]), (.call "discounted_price" [(.int 20)])]),
  .expr (.pOut [(.call "pack_price" [(.new "Item" [(.int 5)])]), (.send (.new "Item" [(.int 5)]) "times2" [])]),
  .expr (.pOut [(.sendBlock (.var "steps") "map" [] ["step"] ["step"] (.send (.var "step") "call" [(.arr [(.int 10)])])), (.send (.send (.var "steps") "[]" [(.int 1)]) "call" [(.arr [(.int 10), (.sym "a"), (.sym "b")])])])]

end SpinelSem.FromRuby.HookDiscount

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HookDiscount.Code

open SpinelSem

/-- `class Item` の `def discounted()` を翻訳した Lean のコード。 -/
def Item.«discounted» (call : Callee) : RubyM Value := do
  if (← binop .gt (← dispatch call (← selfVal) "price" []) (← constM "Discountable::OFF")).truthy then
    binop .sub (← dispatch call (← selfVal) "price" []) (← constM "Discountable::OFF")
  else
    lit 0

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Item.«discounted_eq» (call : Callee) : denote call HookDiscount.Item.«discounted».body = Item.«discounted» call := by
  simp only [HookDiscount.Item.«discounted», Item.«discounted», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Item` の `def initialize(price)` を翻訳した Lean のコード。 -/
def Item.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@price" (← var "price")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Item.«initialize_eq» (call : Callee) : denote call HookDiscount.Item.«initialize».body = Item.«initialize» call := by
  simp only [HookDiscount.Item.«initialize», Item.«initialize», denote_unfold] <;> rfl

/-- `class Item` の `def self.label()` を翻訳した Lean のコード。 -/
def Item.«self.label» (call : Callee) : RubyM Value := do
  dispatch call (← constM "$@Item@label") "[]" [← lit 0]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Item.«self.label_eq» (call : Callee) : denote call HookDiscount.Item.«self.label».body = Item.«self.label» call := by
  simp only [HookDiscount.Item.«self.label», Item.«self.label», denote_unfold] <;> rfl

/-- `class Item` の `def times2()` を翻訳した Lean のコード。 -/
def Item.«times2» (call : Callee) : RubyM Value := do
  binop .mul (← dispatch call (← selfVal) "price" []) (← lit 2)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Item.«times2_eq» (call : Callee) : denote call HookDiscount.Item.«times2».body = Item.«times2» call := by
  simp only [HookDiscount.Item.«times2», Item.«times2», denote_unfold] <;> rfl

/-- `class Item` の `def times3()` を翻訳した Lean のコード。 -/
def Item.«times3» (call : Callee) : RubyM Value := do
  binop .mul (← dispatch call (← selfVal) "price" []) (← lit 3)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Item.«times3_eq» (call : Callee) : denote call HookDiscount.Item.«times3».body = Item.«times3» call := by
  simp only [HookDiscount.Item.«times3», Item.«times3», denote_unfold] <;> rfl

/-- `def discounted_price(price)` を翻訳した Lean のコード（引数はローカル変数 `price`）。 -/
def «discounted_price» (call : Callee) : RubyM Value := do
  dispatch call (← newObj call "Item" [← var "price"]) "discounted" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «discounted_price_eq» (call : Callee) : denote call HookDiscount.«discounted_price».body = «discounted_price» call := by
  simp only [HookDiscount.«discounted_price», «discounted_price», denote_unfold] <;> rfl

/-- `def pack_price(item)` を翻訳した Lean のコード（引数はローカル変数 `item`）。 -/
def «pack_price» (call : Callee) : RubyM Value := do
  dispatch call (← var "item") "times3" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «pack_price_eq» (call : Callee) : denote call HookDiscount.«pack_price».body = «pack_price» call := by
  simp only [HookDiscount.«pack_price», «pack_price», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HookDiscount.Code
