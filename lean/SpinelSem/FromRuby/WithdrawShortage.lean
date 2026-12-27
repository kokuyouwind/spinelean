-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/withdraw_shortage.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.WithdrawShortage

open SpinelSem

/-- `class Shortage < StandardError` -/
def «Shortage» : ClassDef where
  name := "Shortage"
  members := []
  parent := some "StandardError"

/-- `class Exception__sr_error` の `def initialize(m = nil)` -/
def Exception__sr_error.«initialize» : MethodDef where
  name := "initialize"
  params := ["m"]
  body := (.ivarSet "@__sr_error_text" (.var "m"))
  defaults := [.nil]

/-- `class Exception__sr_error` の `def __sr_error_text()` -/
def Exception__sr_error.«__sr_error_text» : MethodDef where
  name := "__sr_error_text"
  params := []
  body := (.ite (.orOp (.orOp (.isA (.ivar "@__sr_error_text") "Float") (.isA (.ivar "@__sr_error_text") "TrueClass")) (.isA (.ivar "@__sr_error_text") "FalseClass")) (.send (.interp [(.ivar "@__sr_error_text")]) "to_sym" []) (.ivar "@__sr_error_text"))

/-- `class Exception__sr_error` の `def __sr_error_name()` -/
def Exception__sr_error.«__sr_error_name» : MethodDef where
  name := "__sr_error_name"
  params := []
  body := (.str "")

/-- `class Exception__sr_error` の `def message()` -/
def Exception__sr_error.«message» : MethodDef where
  name := "message"
  params := []
  body := (.ite (.isA (.ivar "@__sr_error_text") "NilClass") (.send .self "__sr_error_name" []) (.interp [(.ivar "@__sr_error_text")]))

/-- `class Exception__sr_error` -/
def «Exception__sr_error» : ClassDef where
  name := "Exception__sr_error"
  members := [.defn Exception__sr_error.«initialize», .defn Exception__sr_error.«__sr_error_text», .defn Exception__sr_error.«__sr_error_name», .defn Exception__sr_error.«message»]

/-- `def __sr_error_with(e, s)` -/
def «__sr_error_with» : MethodDef where
  name := "__sr_error_with"
  params := ["e", "s"]
  body := (.seq (.assign "e" (.send .nil "%exc" [(.str "catch"), (.var "e"), (.var "s")])) (.var "e"))

/-- `def __sr_error_body(e)` -/
def «__sr_error_body» : MethodDef where
  name := "__sr_error_body"
  params := ["e"]
  body := (.send (.var "e") "cause" [])

/-- `def __sr_error_of_lack(r)` -/
def «__sr_error_of_lack» : MethodDef where
  name := "__sr_error_of_lack"
  params := ["r"]
  body := (.ite (.isA (.var "r") "Shortage") (.call "__sr_error_body" [(.var "r")]) (.ite (.isA (.var "r") "Exception") (.raiseC "NoMethodError" (.interp [(.str "undefined method 'lack' for an instance of "), (.send (.send .nil "%conv" [(.str "%class"), (.var "r")]) "name" [])])) (.var "r")))

/-- `class Shortage__sr_error` の `def __sr_error()` -/
def Shortage__sr_error.«__sr_error» : MethodDef where
  name := "__sr_error"
  params := []
  body := (.call "__sr_error_with" [(.send .nil "%conv" [(.str "%class_new"), (.send .nil "%conv" [(.str "%class_const"), (.str "Shortage")]), (.send .self "__sr_error_text" [])]), .self])

/-- `class Shortage__sr_error` の `def __sr_error_name()` -/
def Shortage__sr_error.«__sr_error_name» : MethodDef where
  name := "__sr_error_name"
  params := []
  body := (.str "Shortage")

/-- `class Shortage__sr_error` の `def initialize(lack)` -/
def Shortage__sr_error.«initialize» : MethodDef where
  name := "initialize"
  params := ["lack"]
  body := (.seq (.assign "%ctor" (.call "Exception__sr_error#initialize" [(.var "%ctor"), (.interp [(.str "short by "), (.var "lack")])])) (.ivarSet "@lack" (.var "lack")))

/-- `class Shortage__sr_error < Exception__sr_error` -/
def «Shortage__sr_error» : ClassDef where
  name := "Shortage__sr_error"
  members := [.defn Shortage__sr_error.«__sr_error», .defn Shortage__sr_error.«__sr_error_name», .reader "lack", .defn Shortage__sr_error.«initialize»]
  parent := some "Exception__sr_error"

/-- `def withdraw(balance, amount)` -/
def «withdraw» : MethodDef where
  name := "withdraw"
  params := ["balance", "amount"]
  body := (.seq (.ite (.binop .gt (.var "amount") (.var "balance")) (.raiseV (.send (.new "Shortage__sr_error" [(.binop .sub (.var "amount") (.var "balance"))]) "__sr_error" [])) .nil) (.binop .sub (.var "balance") (.var "amount")))

/-- `def need(balance, amount)` -/
def «need» : MethodDef where
  name := "need"
  params := ["balance", "amount"]
  body := (.rescue (.seq (.call "withdraw" [(.var "balance"), (.var "amount")]) (.int 0)) [{ classes := ["Shortage"], var := some (.var "e") }] [(.send (.call "__sr_error_of_lack" [(.var "e")]) "lack" [])])

/-- `tests/programs/withdraw_shortage.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Shortage»,
  .classDef «Exception__sr_error»,
  .defn «__sr_error_with»,
  .defn «__sr_error_body»,
  .defn «__sr_error_of_lack»,
  .classDef «Shortage__sr_error»,
  .defn «withdraw»,
  .defn «need»,
  .expr (.pOut [(.call "withdraw" [(.int 10), (.int 3)]), (.call "need" [(.int 10), (.int 3)]), (.call "need" [(.int 3), (.int 10)])]),
  .expr (.rescue (.call "withdraw" [(.int 1), (.int 5)]) [{ classes := ["StandardError"], var := some (.var "e") }] [(.puts [(.interp [(.send .nil "%conv" [(.str "%class"), (.var "e")]), (.str ": "), (.send (.var "e") "message" [])])])])]

end SpinelSem.FromRuby.WithdrawShortage

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.WithdrawShortage.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Exception__sr_error` の `def initialize(m = nil)` を翻訳した Lean のコード。 -/
def Exception__sr_error.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@__sr_error_text" (← var "m")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Exception__sr_error.«initialize_eq» (call : Callee) : denote call WithdrawShortage.Exception__sr_error.«initialize».body = Exception__sr_error.«initialize» call := by
  simp only [WithdrawShortage.Exception__sr_error.«initialize», Exception__sr_error.«initialize», denote_unfold] <;> rfl

/-- `class Exception__sr_error` の `def __sr_error_text()` を翻訳した Lean のコード。 -/
def Exception__sr_error.«__sr_error_text» (call : Callee) : RubyM Value := do
  if (← orM (do orM (do isAM "Float" (← ivar "@__sr_error_text")) (do isAM "TrueClass" (← ivar "@__sr_error_text"))) (do isAM "FalseClass" (← ivar "@__sr_error_text"))).truthy then
    dispatch call (← interp [← ivar "@__sr_error_text"]) "to_sym" []
  else
    ivar "@__sr_error_text"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Exception__sr_error.«__sr_error_text_eq» (call : Callee) : denote call WithdrawShortage.Exception__sr_error.«__sr_error_text».body = Exception__sr_error.«__sr_error_text» call := by
  simp only [WithdrawShortage.Exception__sr_error.«__sr_error_text», Exception__sr_error.«__sr_error_text», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Exception__sr_error` の `def __sr_error_name()` を翻訳した Lean のコード。 -/
def Exception__sr_error.«__sr_error_name» (call : Callee) : RubyM Value := do
  strLit ""

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Exception__sr_error.«__sr_error_name_eq» (call : Callee) : denote call WithdrawShortage.Exception__sr_error.«__sr_error_name».body = Exception__sr_error.«__sr_error_name» call := by
  simp only [WithdrawShortage.Exception__sr_error.«__sr_error_name», Exception__sr_error.«__sr_error_name», denote_unfold] <;> rfl

/-- `class Exception__sr_error` の `def message()` を翻訳した Lean のコード。 -/
def Exception__sr_error.«message» (call : Callee) : RubyM Value := do
  if (← isAM "NilClass" (← ivar "@__sr_error_text")).truthy then
    dispatch call (← selfVal) "__sr_error_name" []
  else
    interp [← ivar "@__sr_error_text"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Exception__sr_error.«message_eq» (call : Callee) : denote call WithdrawShortage.Exception__sr_error.«message».body = Exception__sr_error.«message» call := by
  simp only [WithdrawShortage.Exception__sr_error.«message», Exception__sr_error.«message», denote_unfold] <;> rfl

/-- `def __sr_error_with(e, s)` を翻訳した Lean のコード（引数はローカル変数 `e`, `s`）。 -/
def «__sr_error_with» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call .nil "%exc" [← strLit "catch", ← var "e", ← var "s"])
  var "e"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_error_with_eq» (call : Callee) : denote call WithdrawShortage.«__sr_error_with».body = «__sr_error_with» call := by
  simp only [WithdrawShortage.«__sr_error_with», «__sr_error_with», denote_unfold] <;> rfl

/-- `def __sr_error_body(e)` を翻訳した Lean のコード（引数はローカル変数 `e`）。 -/
def «__sr_error_body» (call : Callee) : RubyM Value := do
  dispatch call (← var "e") "cause" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_error_body_eq» (call : Callee) : denote call WithdrawShortage.«__sr_error_body».body = «__sr_error_body» call := by
  simp only [WithdrawShortage.«__sr_error_body», «__sr_error_body», denote_unfold] <;> rfl

/-- `def __sr_error_of_lack(r)` を翻訳した Lean のコード（引数はローカル変数 `r`）。 -/
def «__sr_error_of_lack» (call : Callee) : RubyM Value := do
  if (← isAM "Shortage" (← var "r")).truthy then
    call "__sr_error_body" [← var "r"]
  else
    if (← isAM "Exception" (← var "r")).truthy then
      raiseCM "NoMethodError" (← interp [← strLit "undefined method 'lack' for an instance of ", ← dispatch call (← dispatch call .nil "%conv" [← strLit "%class", ← var "r"]) "name" []])
    else
      var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_error_of_lack_eq» (call : Callee) : denote call WithdrawShortage.«__sr_error_of_lack».body = «__sr_error_of_lack» call := by
  simp only [WithdrawShortage.«__sr_error_of_lack», «__sr_error_of_lack», denote_unfold] <;> rfl

/-- `class Shortage__sr_error` の `def __sr_error()` を翻訳した Lean のコード。 -/
def Shortage__sr_error.«__sr_error» (call : Callee) : RubyM Value := do
  call "__sr_error_with" [← dispatch call .nil "%conv" [← strLit "%class_new", ← dispatch call .nil "%conv" [← strLit "%class_const", ← strLit "Shortage"], ← dispatch call (← selfVal) "__sr_error_text" []], ← selfVal]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Shortage__sr_error.«__sr_error_eq» (call : Callee) : denote call WithdrawShortage.Shortage__sr_error.«__sr_error».body = Shortage__sr_error.«__sr_error» call := by
  simp only [WithdrawShortage.Shortage__sr_error.«__sr_error», Shortage__sr_error.«__sr_error», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Shortage__sr_error` の `def __sr_error_name()` を翻訳した Lean のコード。 -/
def Shortage__sr_error.«__sr_error_name» (call : Callee) : RubyM Value := do
  strLit "Shortage"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Shortage__sr_error.«__sr_error_name_eq» (call : Callee) : denote call WithdrawShortage.Shortage__sr_error.«__sr_error_name».body = Shortage__sr_error.«__sr_error_name» call := by
  simp only [WithdrawShortage.Shortage__sr_error.«__sr_error_name», Shortage__sr_error.«__sr_error_name», denote_unfold] <;> rfl

/-- `class Shortage__sr_error` の `def initialize(lack)` を翻訳した Lean のコード。 -/
def Shortage__sr_error.«initialize» (call : Callee) : RubyM Value := do
  let _ ← assign "%ctor" (← call "Exception__sr_error#initialize" [← var "%ctor", ← interp [← strLit "short by ", ← var "lack"]])
  ivarSet "@lack" (← var "lack")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Shortage__sr_error.«initialize_eq» (call : Callee) : denote call WithdrawShortage.Shortage__sr_error.«initialize».body = Shortage__sr_error.«initialize» call := by
  simp only [WithdrawShortage.Shortage__sr_error.«initialize», Shortage__sr_error.«initialize», denote_unfold] <;> rfl

/-- `def withdraw(balance, amount)` を翻訳した Lean のコード（引数はローカル変数 `balance`, `amount`）。 -/
def «withdraw» (call : Callee) : RubyM Value := do
  let _ ← if (← binop .gt (← var "amount") (← var "balance")).truthy then (do
      raiseVM (← dispatch call (← newObj call "Shortage__sr_error" [← binop .sub (← var "amount") (← var "balance")]) "__sr_error" [])
    ) else (do
      pure .nil
    )
  binop .sub (← var "balance") (← var "amount")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «withdraw_eq» (call : Callee) : denote call WithdrawShortage.«withdraw».body = «withdraw» call := by
  simp only [WithdrawShortage.«withdraw», «withdraw», denote_unfold] <;> rfl

/-- `def need(balance, amount)` を翻訳した Lean のコード（引数はローカル変数 `balance`, `amount`）。 -/
def «need» (call : Callee) : RubyM Value := do
  rescueM (do
    let _ ← call "withdraw" [← var "balance", ← var "amount"]
    lit 0
  ) [{ classes := ["Shortage"], var := some (.var "e") }] [
    (do
      dispatch call (← call "__sr_error_of_lack" [← var "e"]) "lack" []
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «need_eq» (call : Callee) : denote call WithdrawShortage.«need».body = «need» call := by
  simp only [WithdrawShortage.«need», «need», denote_unfold] <;> rfl

end SpinelSem.FromRuby.WithdrawShortage.Code
