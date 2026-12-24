-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/tax_price.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.TaxPrice

open SpinelSem

/-- `class Price` の `def total()` -/
def Price.«total» : MethodDef where
  name := "total"
  params := []
  body := (.binop .add (.send .self "yen" []) (.send .self "tax" []))

/-- `Price = Struct.new(:yen, :tax)` -/
def «Price» : ClassDef where
  name := "Price"
  members := [.defn Price.«total»]
  struct := some ["yen", "tax"]

/-- `module Price__sr_class` の `def self.with_tax(yen)` -/
def Price__sr_class.«self.with_tax» : MethodDef where
  name := "with_tax"
  params := ["yen"]
  body := (.new "Price" [(.var "yen"), (.binop .div (.var "yen") (.int 10))])

/-- `module Price__sr_class` -/
def «Price__sr_class» : ClassDef where
  name := "Price__sr_class"
  members := []
  isModule := true
  smethods := [Price__sr_class.«self.with_tax»]

/-- `def pay(yen)` -/
def «pay» : MethodDef where
  name := "pay"
  params := ["yen"]
  body := (.send (.call "Price__sr_class.with_tax" [(.var "yen")]) "total" [])

/-- `tests/programs/tax_price.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Price»,
  .classDef «Price__sr_class»,
  .defn «pay»,
  .expr (.pOut [(.call "Price__sr_class.with_tax" [(.int 500)])]),
  .expr (.pOut [(.call "pay" [(.int 500)]), (.call "pay" [(.int 1234)]), (.call "pay" [(.int 0)])])]

end SpinelSem.FromRuby.TaxPrice

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.TaxPrice.Code

open SpinelSem

/-- `class Price` の `def total()` を翻訳した Lean のコード。 -/
def Price.«total» (call : Callee) : RubyM Value := do
  binop .add (← dispatch call (← selfVal) "yen" []) (← dispatch call (← selfVal) "tax" [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Price.«total_eq» (call : Callee) : denote call TaxPrice.Price.«total».body = Price.«total» call := by
  simp only [TaxPrice.Price.«total», Price.«total», denote_unfold] <;> rfl

/-- `module Price__sr_class` の `def self.with_tax(yen)` を翻訳した Lean のコード。 -/
def Price__sr_class.«self.with_tax» (call : Callee) : RubyM Value := do
  newObj call "Price" [← var "yen", ← binop .div (← var "yen") (← lit 10)]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Price__sr_class.«self.with_tax_eq» (call : Callee) : denote call TaxPrice.Price__sr_class.«self.with_tax».body = Price__sr_class.«self.with_tax» call := by
  simp only [TaxPrice.Price__sr_class.«self.with_tax», Price__sr_class.«self.with_tax», denote_unfold] <;> rfl

/-- `def pay(yen)` を翻訳した Lean のコード（引数はローカル変数 `yen`）。 -/
def «pay» (call : Callee) : RubyM Value := do
  dispatch call (← call "Price__sr_class.with_tax" [← var "yen"]) "total" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «pay_eq» (call : Callee) : denote call TaxPrice.«pay».body = «pay» call := by
  simp only [TaxPrice.«pay», «pay», denote_unfold] <;> rfl

end SpinelSem.FromRuby.TaxPrice.Code
