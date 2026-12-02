-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/money_clamp.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.MoneyClamp

open SpinelSem

/-- `module Units` の `def self.cents(yen)` -/
def Units.«self.cents» : MethodDef where
  name := "cents"
  params := ["yen"]
  body := (.binop .mul (.var "yen") (.const "Units::CENTS"))

/-- `module Units` -/
def «Units» : ClassDef where
  name := "Units"
  members := []
  isModule := true
  smethods := [Units.«self.cents»]

/-- `class Money` の `def initialize(cents)` -/
def Money.«initialize» : MethodDef where
  name := "initialize"
  params := ["cents"]
  body := (.ivarSet "@cents" (.var "cents"))

/-- `class Money` の `def <=>(other)` -/
def Money.«<=>» : MethodDef where
  name := "<=>"
  params := ["other"]
  body := (.send (.ivar "@cents") "<=>" [(.send (.var "other") "cents" [])])

/-- `class Money` -/
def «Money» : ClassDef where
  name := "Money"
  members := [.reader "cents", .defn Money.«initialize», .defn Money.«<=>»]
  includes := ["Comparable"]

/-- `tests/programs/money_clamp.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Units»,
  .expr (.constSet "Units::CENTS" (.int 100)),
  .classDef «Money»,
  .expr (.assign "lo" (.new "Money" [(.call "Units.cents" [(.int 1)])])),
  .expr (.assign "hi" (.new "Money" [(.call "Units.cents" [(.int 5)])])),
  .expr (.puts [(.send (.send (.new "Money" [(.call "Units.cents" [(.int 3)])]) "clamp" [(.var "lo"), (.var "hi")]) "cents" [])]),
  .expr (.puts [(.send (.send (.new "Money" [(.call "Units.cents" [(.int 9)])]) "clamp" [(.var "lo"), (.var "hi")]) "cents" [])]),
  .expr (.puts [(.send (.new "Money" [(.int 50)]) "between?" [(.var "lo"), (.var "hi")])]),
  .expr (.puts [(.opCall .lt (.var "lo") (.var "hi"))])]

end SpinelSem.FromRuby.MoneyClamp

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.MoneyClamp.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `module Units` の `def self.cents(yen)` を翻訳した Lean のコード。 -/
def Units.«self.cents» (call : Callee) : RubyM Value := do
  binop .mul (← var "yen") (← constM "Units::CENTS")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Units.«self.cents_eq» (call : Callee) : denote call MoneyClamp.Units.«self.cents».body = Units.«self.cents» call := by
  simp only [MoneyClamp.Units.«self.cents», Units.«self.cents», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class Money` の `def initialize(cents)` を翻訳した Lean のコード。 -/
def Money.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@cents" (← var "cents")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Money.«initialize_eq» (call : Callee) : denote call MoneyClamp.Money.«initialize».body = Money.«initialize» call := by
  simp only [MoneyClamp.Money.«initialize», Money.«initialize», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class Money` の `def <=>(other)` を翻訳した Lean のコード。 -/
def Money.«<=>» (call : Callee) : RubyM Value := do
  dispatch call (← ivar "@cents") "<=>" [← dispatch call (← var "other") "cents" []]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Money.«<=>_eq» (call : Callee) : denote call MoneyClamp.Money.«<=>».body = Money.«<=>» call := by
  simp only [MoneyClamp.Money.«<=>», Money.«<=>», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.MoneyClamp.Code
