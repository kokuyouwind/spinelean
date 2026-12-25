-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/tax_method.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.TaxMethod

open SpinelSem

/-- `class Tax` の `def self.with_tax(n)` -/
def Tax.«self.with_tax» : MethodDef where
  name := "with_tax"
  params := ["n"]
  body := (.binop .add (.var "n") (.binop .div (.var "n") (.int 10)))

/-- `class Tax` -/
def «Tax» : ClassDef where
  name := "Tax"
  members := []
  smethods := [Tax.«self.with_tax»]

/-- `def total(n)` -/
def «total» : MethodDef where
  name := "total"
  params := ["n"]
  body := (.call "Tax.with_tax" [(.var "n")])

/-- `tests/programs/tax_method.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Tax»,
  .defn «total»,
  .expr (.pOut [(.call "total" [(.int 200)]), (.call "total" [(.int 55)])])]

end SpinelSem.FromRuby.TaxMethod

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.TaxMethod.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Tax` の `def self.with_tax(n)` を翻訳した Lean のコード。 -/
def Tax.«self.with_tax» (call : Callee) : RubyM Value := do
  binop .add (← var "n") (← binop .div (← var "n") (← lit 10))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Tax.«self.with_tax_eq» (call : Callee) : denote call TaxMethod.Tax.«self.with_tax».body = Tax.«self.with_tax» call := by
  simp only [TaxMethod.Tax.«self.with_tax», Tax.«self.with_tax», denote_unfold] <;> rfl

/-- `def total(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «total» (call : Callee) : RubyM Value := do
  call "Tax.with_tax" [← var "n"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «total_eq» (call : Callee) : denote call TaxMethod.«total».body = «total» call := by
  simp only [TaxMethod.«total», «total», denote_unfold] <;> rfl

end SpinelSem.FromRuby.TaxMethod.Code
