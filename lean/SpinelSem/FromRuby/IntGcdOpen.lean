-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/int_gcd_open.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.IntGcdOpen

open SpinelSem

/-- `class Integer` の `def gcd(other)` -/
def Integer.«gcd» : MethodDef where
  name := "gcd"
  params := ["other"]
  body := (.ite (.isA (.var "other") "Integer") (.seq (.assign "a" (.ite (.binop .lt .self (.int 0)) (.neg .self) .self)) (.seq (.assign "b" (.ite (.binop .lt (.var "other") (.int 0)) (.neg (.var "other")) (.var "other"))) (.seq (.whileLoop (.binop .ne (.var "b") (.int 0)) (.masgn [(.var "a"), (.var "b")] [(.var "b"), (.binop .mod (.var "a") (.var "b"))])) (.var "a")))) (.raiseC "TypeError" (.str "not an integer")))

/-- `class Integer` の `def lcm(other)` -/
def Integer.«lcm» : MethodDef where
  name := "lcm"
  params := ["other"]
  body := (.ite (.isA (.var "other") "Integer") (.ite (.orOp (.binop .eq .self (.int 0)) (.binop .eq (.var "other") (.int 0))) (.int 0) (.seq (.assign "g" (.send .self "gcd" [(.var "other")])) (.seq (.assign "a" (.ite (.binop .lt .self (.int 0)) (.neg .self) .self)) (.seq (.assign "b" (.ite (.binop .lt (.var "other") (.int 0)) (.neg (.var "other")) (.var "other"))) (.binop .mul (.binop .div (.var "a") (.var "g")) (.var "b")))))) (.raiseC "TypeError" (.str "not an integer")))

/-- `class Integer` の `def gcdlcm(other)` -/
def Integer.«gcdlcm» : MethodDef where
  name := "gcdlcm"
  params := ["other"]
  body := (.ite (.isA (.var "other") "Integer") (.arr [(.send .self "gcd" [(.var "other")]), (.send .self "lcm" [(.var "other")])]) (.raiseC "TypeError" (.str "not an integer")))

/-- `class Integer` -/
def «Integer» : ClassDef where
  name := "Integer"
  members := [.defn Integer.«gcd», .defn Integer.«lcm», .defn Integer.«gcdlcm»]

/-- `tests/programs/int_gcd_open.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Integer»,
  .expr (.puts [(.send (.int 12) "gcd" [(.int 18)])]),
  .expr (.puts [(.send (.int (-12)) "gcd" [(.int 18)])]),
  .expr (.puts [(.send (.int 0) "gcd" [(.int (-7))])]),
  .expr (.puts [(.send (.int 4) "lcm" [(.int 6)])]),
  .expr (.puts [(.send (.int (-4)) "lcm" [(.int 6)])]),
  .expr (.puts [(.send (.int 0) "lcm" [(.int 5)])]),
  .expr (.pOut [(.send (.int 12) "gcdlcm" [(.int 18)])]),
  .expr (.rescue (.send (.int 12) "gcd" [(.float 15 (-1))]) [{ classes := ["TypeError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])])]

end SpinelSem.FromRuby.IntGcdOpen

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.IntGcdOpen.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `class Integer` の `def gcd(other)` を翻訳した Lean のコード。 -/
def Integer.«gcd» (call : Callee) : RubyM Value := do
  if (← isAM "Integer" (← var "other")).truthy then
    let _ ← assign "a" (← (if (← binop .lt (← selfVal) (← lit 0)).truthy then (do neg (← selfVal)) else (do selfVal)))
    let _ ← assign "b" (← (if (← binop .lt (← var "other") (← lit 0)).truthy then (do neg (← var "other")) else (do var "other")))
    let _ ← whileM (do binop .ne (← var "b") (← lit 0)) (do
      masgnM [(.var "a"), (.var "b")] [← var "b", ← binop .mod (← var "a") (← var "b")]
    )
    var "a"
  else
    raiseCM "TypeError" (← strLit "not an integer")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Integer.«gcd_eq» (call : Callee) : denote call IntGcdOpen.Integer.«gcd».body = Integer.«gcd» call := by
  simp only [IntGcdOpen.Integer.«gcd», Integer.«gcd», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class Integer` の `def lcm(other)` を翻訳した Lean のコード。 -/
def Integer.«lcm» (call : Callee) : RubyM Value := do
  if (← isAM "Integer" (← var "other")).truthy then
    if (← orM (do binop .eq (← selfVal) (← lit 0)) (do binop .eq (← var "other") (← lit 0))).truthy then
      lit 0
    else
      let _ ← assign "g" (← dispatch call (← selfVal) "gcd" [← var "other"])
      let _ ← assign "a" (← (if (← binop .lt (← selfVal) (← lit 0)).truthy then (do neg (← selfVal)) else (do selfVal)))
      let _ ← assign "b" (← (if (← binop .lt (← var "other") (← lit 0)).truthy then (do neg (← var "other")) else (do var "other")))
      binop .mul (← binop .div (← var "a") (← var "g")) (← var "b")
  else
    raiseCM "TypeError" (← strLit "not an integer")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Integer.«lcm_eq» (call : Callee) : denote call IntGcdOpen.Integer.«lcm».body = Integer.«lcm» call := by
  simp only [IntGcdOpen.Integer.«lcm», Integer.«lcm», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class Integer` の `def gcdlcm(other)` を翻訳した Lean のコード。 -/
def Integer.«gcdlcm» (call : Callee) : RubyM Value := do
  if (← isAM "Integer" (← var "other")).truthy then
    arrLit [← dispatch call (← selfVal) "gcd" [← var "other"], ← dispatch call (← selfVal) "lcm" [← var "other"]]
  else
    raiseCM "TypeError" (← strLit "not an integer")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Integer.«gcdlcm_eq» (call : Callee) : denote call IntGcdOpen.Integer.«gcdlcm».body = Integer.«gcdlcm» call := by
  simp only [IntGcdOpen.Integer.«gcdlcm», Integer.«gcdlcm», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.IntGcdOpen.Code
