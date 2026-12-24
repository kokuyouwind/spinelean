-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/rate_limit.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RateLimit

open SpinelSem

/-- `class Rate` の `def self.__sr_set_percent(value)` -/
def Rate.«self.__sr_set_percent» : MethodDef where
  name := "__sr_set_percent"
  params := ["value"]
  body := (.seq (.send (.const "$__sr_si_Rate_percent") "[]=" [(.int 0), (.ite (.binop .gt (.var "value") (.int 50)) (.int 50) (.var "value"))]) (.sym "stored"))

/-- `class Rate` の `def self.percent()` -/
def Rate.«self.percent» : MethodDef where
  name := "percent"
  params := []
  body := (.send (.const "$__sr_si_Rate_percent") "[]" [(.int 0)])

/-- `class Rate` -/
def «Rate» : ClassDef where
  name := "Rate"
  members := []
  smethods := [Rate.«self.__sr_set_percent», Rate.«self.percent»]

/-- `class Stock` の `def initialize(left)` -/
def Stock.«initialize» : MethodDef where
  name := "initialize"
  params := ["left"]
  body := (.ivarSet "@left" (.var "left"))

/-- `class Stock` の `def __sr_op_not()` -/
def Stock.«__sr_op_not» : MethodDef where
  name := "__sr_op_not"
  params := []
  body := (.binop .eq (.ivar "@left") (.int 0))

/-- `class Stock` -/
def «Stock» : ClassDef where
  name := "Stock"
  members := [.defn Stock.«initialize», .defn Stock.«__sr_op_not»]

/-- `def __sr_not(r)` -/
def «__sr_not» : MethodDef where
  name := "__sr_not"
  params := ["r"]
  body := (.ite (.isA (.var "r") "Stock") (.send (.var "r") "__sr_op_not" []) (.notOp (.var "r")))

/-- `def change_rate(n)` -/
def «change_rate» : MethodDef where
  name := "change_rate"
  params := ["n"]
  body := (.seq (.assign "__sr_1" (.var "n")) (.seq (.call "Rate.__sr_set_percent" [(.var "__sr_1")]) (.var "__sr_1")))

/-- `def sold_out?(stock)` -/
def «sold_out?» : MethodDef where
  name := "sold_out?"
  params := ["stock"]
  body := (.call "__sr_not" [(.var "stock")])

/-- `tests/programs/rate_limit.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Rate»,
  .classDef «Stock»,
  .defn «__sr_not»,
  .defn «change_rate»,
  .defn «sold_out?»,
  .expr (.seq (.constSet "$__sr_si_Rate_percent" (.arr [.nil])) (.pOut [(.call "change_rate" [(.int 30)]), (.call "Rate.percent" [])])),
  .expr (.pOut [(.call "change_rate" [(.int 80)]), (.call "Rate.percent" [])]),
  .expr (.pOut [(.call "sold_out?" [(.new "Stock" [(.int 0)])]), (.call "sold_out?" [(.new "Stock" [(.int 4)])]), (.call "sold_out?" [.nil])])]

end SpinelSem.FromRuby.RateLimit

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RateLimit.Code

open SpinelSem

/-- `class Rate` の `def self.__sr_set_percent(value)` を翻訳した Lean のコード。 -/
def Rate.«self.__sr_set_percent» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← constM "$__sr_si_Rate_percent") "[]=" [← lit 0, ← (if (← binop .gt (← var "value") (← lit 50)).truthy then (do lit 50) else (do var "value"))]
  symLit "stored"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Rate.«self.__sr_set_percent_eq» (call : Callee) : denote call RateLimit.Rate.«self.__sr_set_percent».body = Rate.«self.__sr_set_percent» call := by
  simp only [RateLimit.Rate.«self.__sr_set_percent», Rate.«self.__sr_set_percent», denote_unfold] <;> rfl

/-- `class Rate` の `def self.percent()` を翻訳した Lean のコード。 -/
def Rate.«self.percent» (call : Callee) : RubyM Value := do
  dispatch call (← constM "$__sr_si_Rate_percent") "[]" [← lit 0]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Rate.«self.percent_eq» (call : Callee) : denote call RateLimit.Rate.«self.percent».body = Rate.«self.percent» call := by
  simp only [RateLimit.Rate.«self.percent», Rate.«self.percent», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Stock` の `def initialize(left)` を翻訳した Lean のコード。 -/
def Stock.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@left" (← var "left")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Stock.«initialize_eq» (call : Callee) : denote call RateLimit.Stock.«initialize».body = Stock.«initialize» call := by
  simp only [RateLimit.Stock.«initialize», Stock.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Stock` の `def __sr_op_not()` を翻訳した Lean のコード。 -/
def Stock.«__sr_op_not» (call : Callee) : RubyM Value := do
  binop .eq (← ivar "@left") (← lit 0)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Stock.«__sr_op_not_eq» (call : Callee) : denote call RateLimit.Stock.«__sr_op_not».body = Stock.«__sr_op_not» call := by
  simp only [RateLimit.Stock.«__sr_op_not», Stock.«__sr_op_not», denote_unfold] <;> rfl

/-- `def __sr_not(r)` を翻訳した Lean のコード（引数はローカル変数 `r`）。 -/
def «__sr_not» (call : Callee) : RubyM Value := do
  if (← isAM "Stock" (← var "r")).truthy then
    dispatch call (← var "r") "__sr_op_not" []
  else
    notM (← var "r")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_not_eq» (call : Callee) : denote call RateLimit.«__sr_not».body = «__sr_not» call := by
  simp only [RateLimit.«__sr_not», «__sr_not», denote_unfold] <;> rfl

/-- `def change_rate(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «change_rate» (call : Callee) : RubyM Value := do
  let _ ← assign "__sr_1" (← var "n")
  let _ ← call "Rate.__sr_set_percent" [← var "__sr_1"]
  var "__sr_1"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «change_rate_eq» (call : Callee) : denote call RateLimit.«change_rate».body = «change_rate» call := by
  simp only [RateLimit.«change_rate», «change_rate», denote_unfold] <;> rfl

/-- `def sold_out?(stock)` を翻訳した Lean のコード（引数はローカル変数 `stock`）。 -/
def «sold_out?» (call : Callee) : RubyM Value := do
  call "__sr_not" [← var "stock"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «sold_out?_eq» (call : Callee) : denote call RateLimit.«sold_out?».body = «sold_out?» call := by
  simp only [RateLimit.«sold_out?», «sold_out?», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RateLimit.Code
