-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/money_numeric.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.MoneyNumeric

open SpinelSem

/-- `def __sr_operand(l, r)` -/
def «__sr_operand» : MethodDef where
  name := "__sr_operand"
  params := ["l", "r"]
  body := (.ite (.andOp (.isA (.var "l") "Numeric") (.isA (.var "r") "Numeric__sr_base")) (.send .nil "%oom:coerce of a subclass of Numeric" []) (.var "r"))

/-- `def __sr_not_mixed(v)` -/
def «__sr_not_mixed» : MethodDef where
  name := "__sr_not_mixed"
  params := ["v"]
  body := (.ite (.andOp (.andOp (.isA (.var "v") "Array") (.sendBlock (.var "v") "any?" [] ["x"] ["x"] (.isA (.var "x") "Numeric"))) (.sendBlock (.var "v") "any?" [] ["x"] ["x"] (.isA (.var "x") "Numeric__sr_base"))) (.send .nil "%oom:coerce of a subclass of Numeric" []) (.var "v"))

/-- `class Numeric__sr_base` の `def <=>(other)` -/
def Numeric__sr_base.«<=>» : MethodDef where
  name := "<=>"
  params := ["other"]
  body := (.ite (.send .nil "%conv" [(.str "%same"), .self, (.var "other")]) (.int 0) .nil)

/-- `class Numeric__sr_base` の `def __sr_op_uminus()` -/
def Numeric__sr_base.«__sr_op_uminus» : MethodDef where
  name := "__sr_op_uminus"
  params := []
  body := (.send .nil "%oom:-@ of a subclass of Numeric that does not define it" [])

/-- `class Numeric__sr_base` の `def positive?()` -/
def Numeric__sr_base.«positive?» : MethodDef where
  name := "positive?"
  params := []
  body := (.opCall .gt .self (.int 0))

/-- `class Numeric__sr_base` の `def abs()` -/
def Numeric__sr_base.«abs» : MethodDef where
  name := "abs"
  params := []
  body := (.ite (.opCall .lt .self (.int 0)) (.call "__sr_uminus" [.self]) .self)

/-- `class Numeric__sr_base` -/
def «Numeric__sr_base» : ClassDef where
  name := "Numeric__sr_base"
  members := [.defn Numeric__sr_base.«<=>», .defn Numeric__sr_base.«__sr_op_uminus», .defn Numeric__sr_base.«positive?», .defn Numeric__sr_base.«abs», .writer "%frozen"]
  includes := ["Comparable"]

/-- `class Money` の `def initialize(cents)` -/
def Money.«initialize» : MethodDef where
  name := "initialize"
  params := ["cents"]
  body := (.ivarSet "@cents" (.var "cents"))

/-- `class Money` の `def <=>(other)` -/
def Money.«<=>» : MethodDef where
  name := "<=>"
  params := ["other"]
  body := (.send (.assign "__sr_2" (.ivar "@cents")) "<=>" [(.call "__sr_operand" [(.var "__sr_2"), (.ite (.isA (.var "other") "Money") (.send (.var "other") "cents" []) (.var "other"))])])

/-- `class Money` の `def __sr_op_plus(other)` -/
def Money.«__sr_op_plus» : MethodDef where
  name := "__sr_op_plus"
  params := ["other"]
  body := (.new "Money" [(.call "__sr_plus" [(.assign "__sr_3" (.ivar "@cents")), (.call "__sr_operand" [(.var "__sr_3"), (.send (.var "other") "cents" [])])])])

/-- `class Money` の `def __sr_op_uminus()` -/
def Money.«__sr_op_uminus» : MethodDef where
  name := "__sr_op_uminus"
  params := []
  body := (.new "Money" [(.call "__sr_uminus" [(.ivar "@cents")])])

/-- `class Money < Numeric__sr_base` -/
def «Money» : ClassDef where
  name := "Money"
  members := [.reader "cents", .defn Money.«initialize», .defn Money.«<=>», .defn Money.«__sr_op_plus», .defn Money.«__sr_op_uminus», .writer "%frozen"]
  parent := some "Numeric__sr_base"

/-- `def __sr_uminus(r)` -/
def «__sr_uminus» : MethodDef where
  name := "__sr_uminus"
  params := ["r"]
  body := (.ite (.isA (.var "r") "Numeric__sr_base") (.send (.var "r") "__sr_op_uminus" []) (.neg (.var "r")))

/-- `def __sr_plus(r, a)` -/
def «__sr_plus» : MethodDef where
  name := "__sr_plus"
  params := ["r", "a"]
  body := (.ite (.isA (.var "r") "Money") (.send (.var "r") "__sr_op_plus" [(.var "a")]) (.binop .add (.var "r") (.var "a")))

/-- `tests/programs/money_numeric.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__sr_operand»,
  .defn «__sr_not_mixed»,
  .classDef «Numeric__sr_base»,
  .classDef «Money»,
  .defn «__sr_uminus»,
  .defn «__sr_plus»,
  .expr (.assign "debt" (.new "Money" [(.int (-250))])),
  .expr (.assign "fee" (.new "Money" [(.int 30)])),
  .expr (.pOut [(.send (.call "__sr_plus" [(.assign "__sr_4" (.var "debt")), (.call "__sr_operand" [(.var "__sr_4"), (.var "fee")])]) "cents" [])]),
  .expr (.pOut [(.send (.send (.var "debt") "abs" []) "cents" [])]),
  .expr (.pOut [(.send (.var "debt") "positive?" []), (.send (.var "fee") "positive?" [])]),
  .expr (.pOut [(.opCall .lt (.assign "__sr_5" (.var "debt")) (.call "__sr_operand" [(.var "__sr_5"), (.var "fee")])), (.opCall .lt (.var "debt") (.int 0))]),
  .expr (.pOut [(.send (.send (.arr [(.assign "__sr_6" (.var "fee")), (.seq (.assign "__sr_7" (.var "debt")) (.seq (.call "__sr_not_mixed" [(.arr [(.var "__sr_6"), (.var "__sr_7")])]) (.var "__sr_7")))]) "%lit_min" []) "cents" [])]),
  .expr (.pOut [(.seq (.assign "__sr_1" (.var "debt")) (.orOp (.isA (.var "__sr_1") "Numeric") (.isA (.var "__sr_1") "Numeric__sr_base"))), (.isA (.var "debt") "Integer")])]

end SpinelSem.FromRuby.MoneyNumeric

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.MoneyNumeric.Code

open SpinelSem

/-- `def __sr_operand(l, r)` を翻訳した Lean のコード（引数はローカル変数 `l`, `r`）。 -/
def «__sr_operand» (call : Callee) : RubyM Value := do
  if (← andM (do isAM "Numeric" (← var "l")) (do isAM "Numeric__sr_base" (← var "r"))).truthy then
    dispatch call .nil "%oom:coerce of a subclass of Numeric" []
  else
    var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_operand_eq» (call : Callee) : denote call MoneyNumeric.«__sr_operand».body = «__sr_operand» call := by
  simp only [MoneyNumeric.«__sr_operand», «__sr_operand», denote_unfold] <;> rfl

/-- `def __sr_not_mixed(v)` を翻訳した Lean のコード（引数はローカル変数 `v`）。 -/
def «__sr_not_mixed» (call : Callee) : RubyM Value := do
  if (← andM (do andM (do isAM "Array" (← var "v")) (do sendBlock call (← var "v") "any?" [] (blockM ["x"] ["x"] (do
    isAM "Numeric" (← var "x")
  )))) (do sendBlock call (← var "v") "any?" [] (blockM ["x"] ["x"] (do
    isAM "Numeric__sr_base" (← var "x")
  )))).truthy then
    dispatch call .nil "%oom:coerce of a subclass of Numeric" []
  else
    var "v"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_not_mixed_eq» (call : Callee) : denote call MoneyNumeric.«__sr_not_mixed».body = «__sr_not_mixed» call := by
  simp only [MoneyNumeric.«__sr_not_mixed», «__sr_not_mixed», denote_unfold] <;> rfl

/-- `class Numeric__sr_base` の `def <=>(other)` を翻訳した Lean のコード。 -/
def Numeric__sr_base.«<=>» (call : Callee) : RubyM Value := do
  if (← dispatch call .nil "%conv" [← strLit "%same", ← selfVal, ← var "other"]).truthy then
    lit 0
  else
    pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Numeric__sr_base.«<=>_eq» (call : Callee) : denote call MoneyNumeric.Numeric__sr_base.«<=>».body = Numeric__sr_base.«<=>» call := by
  simp only [MoneyNumeric.Numeric__sr_base.«<=>», Numeric__sr_base.«<=>», denote_unfold] <;> rfl

/-- `class Numeric__sr_base` の `def __sr_op_uminus()` を翻訳した Lean のコード。 -/
def Numeric__sr_base.«__sr_op_uminus» (call : Callee) : RubyM Value := do
  dispatch call .nil "%oom:-@ of a subclass of Numeric that does not define it" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Numeric__sr_base.«__sr_op_uminus_eq» (call : Callee) : denote call MoneyNumeric.Numeric__sr_base.«__sr_op_uminus».body = Numeric__sr_base.«__sr_op_uminus» call := by
  simp only [MoneyNumeric.Numeric__sr_base.«__sr_op_uminus», Numeric__sr_base.«__sr_op_uminus», denote_unfold] <;> rfl

/-- `class Numeric__sr_base` の `def positive?()` を翻訳した Lean のコード。 -/
def Numeric__sr_base.«positive?» (call : Callee) : RubyM Value := do
  binopM call .gt (← selfVal) (← lit 0)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Numeric__sr_base.«positive?_eq» (call : Callee) : denote call MoneyNumeric.Numeric__sr_base.«positive?».body = Numeric__sr_base.«positive?» call := by
  simp only [MoneyNumeric.Numeric__sr_base.«positive?», Numeric__sr_base.«positive?», denote_unfold] <;> rfl

/-- `class Numeric__sr_base` の `def abs()` を翻訳した Lean のコード。 -/
def Numeric__sr_base.«abs» (call : Callee) : RubyM Value := do
  if (← binopM call .lt (← selfVal) (← lit 0)).truthy then
    call "__sr_uminus" [← selfVal]
  else
    selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Numeric__sr_base.«abs_eq» (call : Callee) : denote call MoneyNumeric.Numeric__sr_base.«abs».body = Numeric__sr_base.«abs» call := by
  simp only [MoneyNumeric.Numeric__sr_base.«abs», Numeric__sr_base.«abs», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Money` の `def initialize(cents)` を翻訳した Lean のコード。 -/
def Money.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@cents" (← var "cents")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Money.«initialize_eq» (call : Callee) : denote call MoneyNumeric.Money.«initialize».body = Money.«initialize» call := by
  simp only [MoneyNumeric.Money.«initialize», Money.«initialize», denote_unfold] <;> rfl

/-- `class Money` の `def <=>(other)` を翻訳した Lean のコード。 -/
def Money.«<=>» (call : Callee) : RubyM Value := do
  dispatch call (← assign "__sr_2" (← ivar "@cents")) "<=>" [← call "__sr_operand" [← var "__sr_2", ← (if (← isAM "Money" (← var "other")).truthy then (do dispatch call (← var "other") "cents" []) else (do var "other"))]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Money.«<=>_eq» (call : Callee) : denote call MoneyNumeric.Money.«<=>».body = Money.«<=>» call := by
  simp only [MoneyNumeric.Money.«<=>», Money.«<=>», denote_unfold] <;> rfl

/-- `class Money` の `def __sr_op_plus(other)` を翻訳した Lean のコード。 -/
def Money.«__sr_op_plus» (call : Callee) : RubyM Value := do
  newObj call "Money" [← call "__sr_plus" [← assign "__sr_3" (← ivar "@cents"), ← call "__sr_operand" [← var "__sr_3", ← dispatch call (← var "other") "cents" []]]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Money.«__sr_op_plus_eq» (call : Callee) : denote call MoneyNumeric.Money.«__sr_op_plus».body = Money.«__sr_op_plus» call := by
  simp only [MoneyNumeric.Money.«__sr_op_plus», Money.«__sr_op_plus», denote_unfold] <;> rfl

/-- `class Money` の `def __sr_op_uminus()` を翻訳した Lean のコード。 -/
def Money.«__sr_op_uminus» (call : Callee) : RubyM Value := do
  newObj call "Money" [← call "__sr_uminus" [← ivar "@cents"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Money.«__sr_op_uminus_eq» (call : Callee) : denote call MoneyNumeric.Money.«__sr_op_uminus».body = Money.«__sr_op_uminus» call := by
  simp only [MoneyNumeric.Money.«__sr_op_uminus», Money.«__sr_op_uminus», denote_unfold] <;> rfl

/-- `def __sr_uminus(r)` を翻訳した Lean のコード（引数はローカル変数 `r`）。 -/
def «__sr_uminus» (call : Callee) : RubyM Value := do
  if (← isAM "Numeric__sr_base" (← var "r")).truthy then
    dispatch call (← var "r") "__sr_op_uminus" []
  else
    neg (← var "r")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_uminus_eq» (call : Callee) : denote call MoneyNumeric.«__sr_uminus».body = «__sr_uminus» call := by
  simp only [MoneyNumeric.«__sr_uminus», «__sr_uminus», denote_unfold] <;> rfl

/-- `def __sr_plus(r, a)` を翻訳した Lean のコード（引数はローカル変数 `r`, `a`）。 -/
def «__sr_plus» (call : Callee) : RubyM Value := do
  if (← isAM "Money" (← var "r")).truthy then
    dispatch call (← var "r") "__sr_op_plus" [← var "a"]
  else
    binop .add (← var "r") (← var "a")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_plus_eq» (call : Callee) : denote call MoneyNumeric.«__sr_plus».body = «__sr_plus» call := by
  simp only [MoneyNumeric.«__sr_plus», «__sr_plus», denote_unfold] <;> rfl

end SpinelSem.FromRuby.MoneyNumeric.Code
