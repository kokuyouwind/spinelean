-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/account_compare.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.AccountCompare

open SpinelSem

/-- `class Account` の `def initialize(balance)` -/
def Account.«initialize» : MethodDef where
  name := "initialize"
  params := ["balance"]
  body := (.ivarSet "@balance" (.var "balance"))

/-- `class Account` の `def richer?(other)` -/
def Account.«richer?» : MethodDef where
  name := "richer?"
  params := ["other"]
  body := (.binop .gt (.send .self "balance" []) (.send (.var "other") "balance" []))

/-- `class Account` -/
def «Account» : ClassDef where
  name := "Account"
  members := [.defn Account.«initialize», .defn Account.«richer?», .reader "balance"]

/-- `class Visitor` の `def peek(account)` -/
def Visitor.«peek» : MethodDef where
  name := "peek"
  params := ["account"]
  body := (.ite (.andOp (.isA (.assign "__sr_1" (.var "account")) "Account") (.notOp (.isA .self "Account"))) (.raiseC "NoMethodError" (.interp [(.str "protected method 'balance' called for an instance of "), (.send .nil "%conv" [(.str "%class"), (.var "__sr_1")])])) (.send (.var "__sr_1") "balance" []))

/-- `class Visitor` -/
def «Visitor» : ClassDef where
  name := "Visitor"
  members := [.defn Visitor.«peek»]

/-- `tests/programs/account_compare.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Account»,
  .classDef «Visitor»,
  .expr (.pOut [(.send (.new "Account" [(.int 5)]) "richer?" [(.new "Account" [(.int 3)])]), (.send (.new "Account" [(.int 3)]) "richer?" [(.new "Account" [(.int 3)])])]),
  .expr (.rescue (.send (.new "Visitor" []) "peek" [(.new "Account" [(.int 5)])]) [{ classes := ["NoMethodError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])])]

end SpinelSem.FromRuby.AccountCompare

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.AccountCompare.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Account` の `def initialize(balance)` を翻訳した Lean のコード。 -/
def Account.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@balance" (← var "balance")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Account.«initialize_eq» (call : Callee) : denote call AccountCompare.Account.«initialize».body = Account.«initialize» call := by
  simp only [AccountCompare.Account.«initialize», Account.«initialize», denote_unfold] <;> rfl

/-- `class Account` の `def richer?(other)` を翻訳した Lean のコード。 -/
def Account.«richer?» (call : Callee) : RubyM Value := do
  binop .gt (← dispatch call (← selfVal) "balance" []) (← dispatch call (← var "other") "balance" [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Account.«richer?_eq» (call : Callee) : denote call AccountCompare.Account.«richer?».body = Account.«richer?» call := by
  simp only [AccountCompare.Account.«richer?», Account.«richer?», denote_unfold] <;> rfl

/-- `class Visitor` の `def peek(account)` を翻訳した Lean のコード。 -/
def Visitor.«peek» (call : Callee) : RubyM Value := do
  if (← andM (do isAM "Account" (← assign "__sr_1" (← var "account"))) (do notM (← isAM "Account" (← selfVal)))).truthy then
    raiseCM "NoMethodError" (← interp [← strLit "protected method 'balance' called for an instance of ", ← dispatch call .nil "%conv" [← strLit "%class", ← var "__sr_1"]])
  else
    dispatch call (← var "__sr_1") "balance" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Visitor.«peek_eq» (call : Callee) : denote call AccountCompare.Visitor.«peek».body = Visitor.«peek» call := by
  simp only [AccountCompare.Visitor.«peek», Visitor.«peek», denote_unfold] <;> rfl

end SpinelSem.FromRuby.AccountCompare.Code
