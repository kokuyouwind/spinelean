-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/register_bill.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RegisterBill

open SpinelSem

/-- `class Register` の `def self.charge(price, count)` -/
def Register.«self.charge» : MethodDef where
  name := "charge"
  params := ["price", "count"]
  body := (.ite (.notOp .blockGiven) (.seq (.arr [(.binop .mul (.var "price") (.var "count"))]) (.raiseC "LocalJumpError" (.str "no block given (yield)"))) (.yield [(.binop .mul (.var "price") (.var "count"))]))

/-- `class Register` -/
def «Register» : ClassDef where
  name := "Register"
  members := []
  smethods := [Register.«self.charge»]

/-- `class Shop` の `def initialize(fee)` -/
def Shop.«initialize» : MethodDef where
  name := "initialize"
  params := ["fee"]
  body := (.ivarSet "@fee" (.var "fee"))

/-- `class Shop` の `def bill(price, count, &rule)` -/
def Shop.«bill» : MethodDef where
  name := "bill"
  params := ["price", "count"]
  body := (.binop .add (.seq (.assign "%bp1a0" (.var "price")) (.seq (.assign "%bp1a1" (.var "count")) (.seq (.assign "%bp1k" (.var "rule")) (.ite (.isA (.var "%bp1k") "NilClass") (.call "Register.charge" [(.var "%bp1a0"), (.var "%bp1a1")]) (.ite (.isA (.var "%bp1k") "Proc") (.callBlock "Register.charge" [(.var "%bp1a0"), (.var "%bp1a1")] ["%bp1kx0"] ["%bp1kx0"] (.send (.var "%bp1k") "call" [(.var "%bp1kx0")])) (.ite (.isA (.var "%bp1k") "Hash") (.callBlock "Register.charge" [(.var "%bp1a0"), (.var "%bp1a1")] ["%bp1kx0"] ["%bp1kx0"] (.send (.var "%bp1k") "[]" [(.var "%bp1kx0")])) (.callProc "Register.charge" [(.var "%bp1a0"), (.var "%bp1a1")] (.var "%bp1k")))))))) (.ivar "@fee"))
  blockParam := some "rule"

/-- `class Shop` -/
def «Shop» : ClassDef where
  name := "Shop"
  members := [.defn Shop.«initialize», .defn Shop.«bill»]

/-- `tests/programs/register_bill.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Register»,
  .classDef «Shop»,
  .expr (.pOut [(.sendProc (.new "Shop" [(.int 50)]) "bill" [(.int 120), (.int 3)] (.procLit false ["n"] [] (.binop .sub (.var "n") (.int 60))))])]

end SpinelSem.FromRuby.RegisterBill

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RegisterBill.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Register` の `def self.charge(price, count)` を翻訳した Lean のコード。 -/
def Register.«self.charge» (call : Callee) : RubyM Value := do
  if (← notM (← blockGivenM)).truthy then
    let _ ← arrLit [← binop .mul (← var "price") (← var "count")]
    raiseCM "LocalJumpError" (← strLit "no block given (yield)")
  else
    yieldM [← binop .mul (← var "price") (← var "count")]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Register.«self.charge_eq» (call : Callee) : denote call RegisterBill.Register.«self.charge».body = Register.«self.charge» call := by
  simp only [RegisterBill.Register.«self.charge», Register.«self.charge», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Shop` の `def initialize(fee)` を翻訳した Lean のコード。 -/
def Shop.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@fee" (← var "fee")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Shop.«initialize_eq» (call : Callee) : denote call RegisterBill.Shop.«initialize».body = Shop.«initialize» call := by
  simp only [RegisterBill.Shop.«initialize», Shop.«initialize», denote_unfold] <;> rfl

/-- `class Shop` の `def bill(price, count, &rule)` を翻訳した Lean のコード。 -/
def Shop.«bill» (call : Callee) : RubyM Value := do
  binop .add (← (do
    let _ ← assign "%bp1a0" (← var "price")
    let _ ← assign "%bp1a1" (← var "count")
    let _ ← assign "%bp1k" (← var "rule")
    (if (← isAM "NilClass" (← var "%bp1k")).truthy then (do call "Register.charge" [← var "%bp1a0", ← var "%bp1a1"]) else (do (if (← isAM "Proc" (← var "%bp1k")).truthy then (do callBlockM call "Register.charge" [← var "%bp1a0", ← var "%bp1a1"] (blockM ["%bp1kx0"] ["%bp1kx0"] (do
      dispatch call (← var "%bp1k") "call" [← var "%bp1kx0"]
    ))) else (do (if (← isAM "Hash" (← var "%bp1k")).truthy then (do callBlockM call "Register.charge" [← var "%bp1a0", ← var "%bp1a1"] (blockM ["%bp1kx0"] ["%bp1kx0"] (do
      dispatch call (← var "%bp1k") "[]" [← var "%bp1kx0"]
    ))) else (do callProcM call "Register.charge" [← var "%bp1a0", ← var "%bp1a1"] (← var "%bp1k")))))))
  )) (← ivar "@fee")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Shop.«bill_eq» (call : Callee) : denote call RegisterBill.Shop.«bill».body = Shop.«bill» call := by
  simp only [RegisterBill.Shop.«bill», Shop.«bill», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RegisterBill.Code
