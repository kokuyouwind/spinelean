-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/shared_sales.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.SharedSales

open SpinelSem

/-- `class Shop` -/
def «Shop» : ClassDef where
  name := "Shop"
  members := []

/-- `class Shop` の `def self.sell(yen)` -/
def Shop.«self.sell» : MethodDef where
  name := "sell"
  params := ["yen"]
  body := (.send (.const "$__sr_1_sales") "[]=" [(.int 0), (.binop .add (.send (.const "$__sr_1_sales") "[]" [(.int 0)]) (.var "yen"))])

/-- `class Shop` の `def self.close()` -/
def Shop.«self.close» : MethodDef where
  name := "close"
  params := []
  body := (.seq (.send (.const "$__sr_2_report") "[]=" [(.int 0), (.send (.const "$__sr_1_sales") "[]" [(.int 0)])]) (.seq (.send (.const "$__sr_3") "[]=" [(.int 0), (.bool true)]) (.send (.const "$__sr_2_report") "[]" [(.int 0)])))

/-- `class Shop` の `def self.report()` -/
def Shop.«self.report» : MethodDef where
  name := "report"
  params := []
  body := (.ite (.ite (.send (.const "$__sr_3") "[]" [(.int 0)]) (.str "class variable") .nil) (.ite (.send (.const "$__sr_3") "[]" [(.int 0)]) (.send (.const "$__sr_2_report") "[]" [(.int 0)]) (.raiseC "NameError" (.str "uninitialized class variable @@report in Shop"))) (.int (-1)))

/-- `class Shop`（本体の続き） -/
def «Shop%2» : ClassDef where
  name := "Shop"
  members := []
  smethods := [Shop.«self.sell», Shop.«self.close», Shop.«self.report»]
  again := true

/-- `class Stand` の `def self.sell_pair(yen)` -/
def Stand.«self.sell_pair» : MethodDef where
  name := "sell_pair"
  params := ["yen"]
  body := (.send (.const "$__sr_1_sales") "[]=" [(.int 0), (.binop .add (.binop .add (.send (.const "$__sr_1_sales") "[]" [(.int 0)]) (.var "yen")) (.var "yen"))])

/-- `class Stand < Shop` -/
def «Stand» : ClassDef where
  name := "Stand"
  members := []
  parent := some "Shop"
  smethods := [Stand.«self.sell_pair»]

/-- `tests/programs/shared_sales.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Shop»,
  .expr (.seq (.constSet "$__sr_1_sales" (.arr [.nil])) (.seq (.constSet "$__sr_2_report" (.arr [.nil])) (.seq (.constSet "$__sr_3" (.arr [.nil])) (.send (.const "$__sr_1_sales") "[]=" [(.int 0), (.int 0)])))),
  .classDef «Shop%2»,
  .classDef «Stand»,
  .expr (.pOut [(.call "Shop.sell" [(.int 120)])]),
  .expr (.pOut [(.call "Stand.sell_pair" [(.int 80)])]),
  .expr (.pOut [(.call "Shop.report" [])]),
  .expr (.call "Shop.close" []),
  .expr (.pOut [(.call "Shop.report" [])])]

end SpinelSem.FromRuby.SharedSales

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.SharedSales.Code

open SpinelSem

/-- `class Shop` の `def self.sell(yen)` を翻訳した Lean のコード。 -/
def Shop.«self.sell» (call : Callee) : RubyM Value := do
  dispatch call (← constM "$__sr_1_sales") "[]=" [← lit 0, ← binop .add (← dispatch call (← constM "$__sr_1_sales") "[]" [← lit 0]) (← var "yen")]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Shop.«self.sell_eq» (call : Callee) : denote call SharedSales.Shop.«self.sell».body = Shop.«self.sell» call := by
  simp only [SharedSales.Shop.«self.sell», Shop.«self.sell», denote_unfold] <;> rfl

/-- `class Shop` の `def self.close()` を翻訳した Lean のコード。 -/
def Shop.«self.close» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← constM "$__sr_2_report") "[]=" [← lit 0, ← dispatch call (← constM "$__sr_1_sales") "[]" [← lit 0]]
  let _ ← dispatch call (← constM "$__sr_3") "[]=" [← lit 0, (.bool true)]
  dispatch call (← constM "$__sr_2_report") "[]" [← lit 0]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Shop.«self.close_eq» (call : Callee) : denote call SharedSales.Shop.«self.close».body = Shop.«self.close» call := by
  simp only [SharedSales.Shop.«self.close», Shop.«self.close», denote_unfold] <;> rfl

/-- `class Shop` の `def self.report()` を翻訳した Lean のコード。 -/
def Shop.«self.report» (call : Callee) : RubyM Value := do
  if (← (if (← dispatch call (← constM "$__sr_3") "[]" [← lit 0]).truthy then (do strLit "class variable") else (do pure .nil))).truthy then
    if (← dispatch call (← constM "$__sr_3") "[]" [← lit 0]).truthy then
      dispatch call (← constM "$__sr_2_report") "[]" [← lit 0]
    else
      raiseCM "NameError" (← strLit "uninitialized class variable @@report in Shop")
  else
    lit (-1)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Shop.«self.report_eq» (call : Callee) : denote call SharedSales.Shop.«self.report».body = Shop.«self.report» call := by
  simp only [SharedSales.Shop.«self.report», Shop.«self.report», denote_unfold] <;> rfl

/-- `class Stand` の `def self.sell_pair(yen)` を翻訳した Lean のコード。 -/
def Stand.«self.sell_pair» (call : Callee) : RubyM Value := do
  dispatch call (← constM "$__sr_1_sales") "[]=" [← lit 0, ← binop .add (← binop .add (← dispatch call (← constM "$__sr_1_sales") "[]" [← lit 0]) (← var "yen")) (← var "yen")]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Stand.«self.sell_pair_eq» (call : Callee) : denote call SharedSales.Stand.«self.sell_pair».body = Stand.«self.sell_pair» call := by
  simp only [SharedSales.Stand.«self.sell_pair», Stand.«self.sell_pair», denote_unfold] <;> rfl

end SpinelSem.FromRuby.SharedSales.Code
