-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/money_operator.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.MoneyOperator

open SpinelSem

/-- `class Money` の `def initialize(yen)` -/
def Money.«initialize» : MethodDef where
  name := "initialize"
  params := ["yen"]
  body := (.ivarSet "@yen" (.var "yen"))

/-- `class Money` の `def __sr_op_plus(other)` -/
def Money.«__sr_op_plus» : MethodDef where
  name := "__sr_op_plus"
  params := ["other"]
  body := (.new "Money" [(.call "__sr_plus" [(.ivar "@yen"), (.send (.var "other") "yen" [])])])

/-- `class Money` -/
def «Money» : ClassDef where
  name := "Money"
  members := [.reader "yen", .defn Money.«initialize», .defn Money.«__sr_op_plus»]

/-- `def __sr_plus(r, a)` -/
def «__sr_plus» : MethodDef where
  name := "__sr_plus"
  params := ["r", "a"]
  body := (.ite (.isA (.var "r") "Money") (.send (.var "r") "__sr_op_plus" [(.var "a")]) (.binop .add (.var "r") (.var "a")))

/-- `def total(a, b)` -/
def «total» : MethodDef where
  name := "total"
  params := ["a", "b"]
  body := (.call "__sr_plus" [(.var "a"), (.var "b")])

/-- `tests/programs/money_operator.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Money»,
  .defn «__sr_plus»,
  .defn «total»,
  .expr (.puts [(.send (.call "total" [(.new "Money" [(.int 120)]), (.new "Money" [(.int 80)])]) "yen" [])]),
  .expr (.puts [(.call "total" [(.int 3), (.int 4)])])]

end SpinelSem.FromRuby.MoneyOperator

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.MoneyOperator.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Money` の `def initialize(yen)` を翻訳した Lean のコード。 -/
def Money.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@yen" (← var "yen")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Money.«initialize_eq» (call : Callee) : denote call MoneyOperator.Money.«initialize».body = Money.«initialize» call := by
  simp only [MoneyOperator.Money.«initialize», Money.«initialize», denote_unfold] <;> rfl

/-- `class Money` の `def __sr_op_plus(other)` を翻訳した Lean のコード。 -/
def Money.«__sr_op_plus» (call : Callee) : RubyM Value := do
  newObj call "Money" [← call "__sr_plus" [← ivar "@yen", ← dispatch call (← var "other") "yen" []]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Money.«__sr_op_plus_eq» (call : Callee) : denote call MoneyOperator.Money.«__sr_op_plus».body = Money.«__sr_op_plus» call := by
  simp only [MoneyOperator.Money.«__sr_op_plus», Money.«__sr_op_plus», denote_unfold] <;> rfl

/-- `def __sr_plus(r, a)` を翻訳した Lean のコード（引数はローカル変数 `r`, `a`）。 -/
def «__sr_plus» (call : Callee) : RubyM Value := do
  if (← isAM "Money" (← var "r")).truthy then
    dispatch call (← var "r") "__sr_op_plus" [← var "a"]
  else
    binop .add (← var "r") (← var "a")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_plus_eq» (call : Callee) : denote call MoneyOperator.«__sr_plus».body = «__sr_plus» call := by
  simp only [MoneyOperator.«__sr_plus», «__sr_plus», denote_unfold] <;> rfl

/-- `def total(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «total» (call : Callee) : RubyM Value := do
  call "__sr_plus" [← var "a", ← var "b"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «total_eq» (call : Callee) : denote call MoneyOperator.«total».body = «total» call := by
  simp only [MoneyOperator.«total», «total», denote_unfold] <;> rfl

end SpinelSem.FromRuby.MoneyOperator.Code
