-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/optional_price.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.OptionalPrice

open SpinelSem

/-- `class Book` の `def initialize(price)` -/
def Book.«initialize» : MethodDef where
  name := "initialize"
  params := ["price"]
  body := (.ivarSet "@price" (.var "price"))

/-- `class Book` -/
def «Book» : ClassDef where
  name := "Book"
  members := [.reader "price", .defn Book.«initialize»]

/-- `def price_or_zero(item)` -/
def «price_or_zero» : MethodDef where
  name := "price_or_zero"
  params := ["item"]
  body := (.rescue (.send (.var "item") "price" []) [{ classes := ["NoMethodError"], var := none }] [(.int 0)])

/-- `tests/programs/optional_price.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Book»,
  .defn «price_or_zero»,
  .expr (.puts [(.call "price_or_zero" [(.new "Book" [(.int 120)])])]),
  .expr (.puts [(.call "price_or_zero" [(.str "memo")])]),
  .expr (.puts [(.call "price_or_zero" [(.int 7)])]),
  .expr (.puts [(.binop .add (.call "price_or_zero" [(.new "Book" [(.int 35)])]) (.call "price_or_zero" [.nil]))])]

end SpinelSem.FromRuby.OptionalPrice

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.OptionalPrice.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Book` の `def initialize(price)` を翻訳した Lean のコード。 -/
def Book.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@price" (← var "price")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Book.«initialize_eq» (call : Callee) : denote call OptionalPrice.Book.«initialize».body = Book.«initialize» call := by
  simp only [OptionalPrice.Book.«initialize», Book.«initialize», denote_unfold] <;> rfl

/-- `def price_or_zero(item)` を翻訳した Lean のコード（引数はローカル変数 `item`）。 -/
def «price_or_zero» (call : Callee) : RubyM Value := do
  rescueM (do
    dispatch call (← var "item") "price" []
  ) [{ classes := ["NoMethodError"], var := none }] [
    (do
      lit 0
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «price_or_zero_eq» (call : Callee) : denote call OptionalPrice.«price_or_zero».body = «price_or_zero» call := by
  simp only [OptionalPrice.«price_or_zero», «price_or_zero», denote_unfold] <;> rfl

end SpinelSem.FromRuby.OptionalPrice.Code
