-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/then_price.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ThenPrice

open SpinelSem

/-- `class Coupon` の `def initialize(price)` -/
def Coupon.«initialize» : MethodDef where
  name := "initialize"
  params := ["price"]
  body := (.ivarSet "@price" (.var "price"))

/-- `class Coupon` の `def then(&rule)` -/
def Coupon.«then» : MethodDef where
  name := "then"
  params := []
  body := (.send (.var "rule") "call" [(.binop .sub (.ivar "@price") (.int 30))])
  blockParam := some "rule"

/-- `class Coupon` -/
def «Coupon» : ClassDef where
  name := "Coupon"
  members := [.defn Coupon.«initialize», .defn Coupon.«then»]

/-- `def with_tax(v)` -/
def «with_tax» : MethodDef where
  name := "with_tax"
  params := ["v"]
  body := (.seq (.assign "%bp1r" (.var "v")) (.ite (.isA (.var "%bp1r") "Coupon") (.sendProc (.var "%bp1r") "then" [] (.procLit false ["n"] [] (.binop .add (.var "n") (.binop .div (.var "n") (.int 10))))) (.send (.sendBlock (.arr [(.var "%bp1r")]) "map" [] ["n"] ["n"] (.binop .add (.var "n") (.binop .div (.var "n") (.int 10)))) "[]" [(.int 0)])))

/-- `tests/programs/then_price.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Coupon»,
  .defn «with_tax»,
  .expr (.pOut [(.call "with_tax" [(.int 200)]), (.call "with_tax" [(.new "Coupon" [(.int 130)])])])]

end SpinelSem.FromRuby.ThenPrice

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ThenPrice.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Coupon` の `def initialize(price)` を翻訳した Lean のコード。 -/
def Coupon.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@price" (← var "price")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Coupon.«initialize_eq» (call : Callee) : denote call ThenPrice.Coupon.«initialize».body = Coupon.«initialize» call := by
  simp only [ThenPrice.Coupon.«initialize», Coupon.«initialize», denote_unfold] <;> rfl

/-- `class Coupon` の `def then(&rule)` を翻訳した Lean のコード。 -/
def Coupon.«then» (call : Callee) : RubyM Value := do
  dispatch call (← var "rule") "call" [← binop .sub (← ivar "@price") (← lit 30)]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Coupon.«then_eq» (call : Callee) : denote call ThenPrice.Coupon.«then».body = Coupon.«then» call := by
  simp only [ThenPrice.Coupon.«then», Coupon.«then», denote_unfold] <;> rfl

/-- `def with_tax(v)` を翻訳した Lean のコード（引数はローカル変数 `v`）。 -/
def «with_tax» (call : Callee) : RubyM Value := do
  let _ ← assign "%bp1r" (← var "v")
  if (← isAM "Coupon" (← var "%bp1r")).truthy then
    sendProcM call (← var "%bp1r") "then" [] (← procM false ["n"] [] (.binop .add (.var "n") (.binop .div (.var "n") (.int 10)))) true
  else
    dispatch call (← sendBlock call (← arrLit [← var "%bp1r"]) "map" [] (blockM ["n"] ["n"] (do
      binop .add (← var "n") (← binop .div (← var "n") (← lit 10))
    ))) "[]" [← lit 0]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «with_tax_eq» (call : Callee) : denote call ThenPrice.«with_tax».body = «with_tax» call := by
  simp only [ThenPrice.«with_tax», «with_tax», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ThenPrice.Code
