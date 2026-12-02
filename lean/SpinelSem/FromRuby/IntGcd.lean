-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/int_gcd.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.IntGcd

open SpinelSem

/-- `def int_gcd(x, other)` -/
def «int_gcd» : MethodDef where
  name := "int_gcd"
  params := ["x", "other"]
  body := (.ite (.isA (.var "other") "Integer") (.seq (.assign "a" (.ite (.binop .lt (.var "x") (.int 0)) (.neg (.var "x")) (.var "x"))) (.seq (.assign "b" (.ite (.binop .lt (.var "other") (.int 0)) (.neg (.var "other")) (.var "other"))) (.seq (.whileLoop (.binop .ne (.var "b") (.int 0)) (.masgn [(.var "a"), (.var "b")] [(.var "b"), (.binop .mod (.var "a") (.var "b"))])) (.var "a")))) (.raiseC "TypeError" (.str "not an integer")))

/-- `def int_lcm(x, other)` -/
def «int_lcm» : MethodDef where
  name := "int_lcm"
  params := ["x", "other"]
  body := (.ite (.isA (.var "other") "Integer") (.ite (.orOp (.binop .eq (.var "x") (.int 0)) (.binop .eq (.var "other") (.int 0))) (.int 0) (.seq (.assign "g" (.call "int_gcd" [(.var "x"), (.var "other")])) (.seq (.assign "a" (.ite (.binop .lt (.var "x") (.int 0)) (.neg (.var "x")) (.var "x"))) (.seq (.assign "b" (.ite (.binop .lt (.var "other") (.int 0)) (.neg (.var "other")) (.var "other"))) (.binop .mul (.binop .div (.var "a") (.var "g")) (.var "b")))))) (.raiseC "TypeError" (.str "not an integer")))

/-- `def int_gcdlcm(x, other)` -/
def «int_gcdlcm» : MethodDef where
  name := "int_gcdlcm"
  params := ["x", "other"]
  body := (.ite (.isA (.var "other") "Integer") (.arr [(.call "int_gcd" [(.var "x"), (.var "other")]), (.call "int_lcm" [(.var "x"), (.var "other")])]) (.raiseC "TypeError" (.str "not an integer")))

/-- `tests/programs/int_gcd.rb` のプログラム全体。 -/
def program : Program := [
  .defn «int_gcd»,
  .defn «int_lcm»,
  .defn «int_gcdlcm»,
  .expr (.puts [(.call "int_gcd" [(.int 12), (.int 18)])]),
  .expr (.puts [(.call "int_gcd" [(.int (-12)), (.int 18)])]),
  .expr (.puts [(.call "int_gcd" [(.int 0), (.int (-7))])]),
  .expr (.puts [(.call "int_lcm" [(.int 4), (.int 6)])]),
  .expr (.puts [(.call "int_lcm" [(.int (-4)), (.int 6)])]),
  .expr (.puts [(.call "int_lcm" [(.int 0), (.int 5)])]),
  .expr (.pOut [(.call "int_gcdlcm" [(.int 12), (.int 18)])]),
  .expr (.rescue (.call "int_gcd" [(.int 12), (.float 15 (-1))]) [{ classes := ["TypeError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])])]

end SpinelSem.FromRuby.IntGcd

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.IntGcd.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def int_gcd(x, other)` を翻訳した Lean のコード（引数はローカル変数 `x`, `other`）。 -/
def «int_gcd» (call : Callee) : RubyM Value := do
  if (← isAM "Integer" (← var "other")).truthy then
    let _ ← assign "a" (← (if (← binop .lt (← var "x") (← lit 0)).truthy then (do neg (← var "x")) else (do var "x")))
    let _ ← assign "b" (← (if (← binop .lt (← var "other") (← lit 0)).truthy then (do neg (← var "other")) else (do var "other")))
    let _ ← whileM (do binop .ne (← var "b") (← lit 0)) (do
      masgnM [(.var "a"), (.var "b")] [← var "b", ← binop .mod (← var "a") (← var "b")]
    )
    var "a"
  else
    raiseCM "TypeError" (← strLit "not an integer")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «int_gcd_eq» (call : Callee) : denote call IntGcd.«int_gcd».body = «int_gcd» call := by
  simp only [IntGcd.«int_gcd», «int_gcd», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def int_lcm(x, other)` を翻訳した Lean のコード（引数はローカル変数 `x`, `other`）。 -/
def «int_lcm» (call : Callee) : RubyM Value := do
  if (← isAM "Integer" (← var "other")).truthy then
    if (← orM (do binop .eq (← var "x") (← lit 0)) (do binop .eq (← var "other") (← lit 0))).truthy then
      lit 0
    else
      let _ ← assign "g" (← call "int_gcd" [← var "x", ← var "other"])
      let _ ← assign "a" (← (if (← binop .lt (← var "x") (← lit 0)).truthy then (do neg (← var "x")) else (do var "x")))
      let _ ← assign "b" (← (if (← binop .lt (← var "other") (← lit 0)).truthy then (do neg (← var "other")) else (do var "other")))
      binop .mul (← binop .div (← var "a") (← var "g")) (← var "b")
  else
    raiseCM "TypeError" (← strLit "not an integer")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «int_lcm_eq» (call : Callee) : denote call IntGcd.«int_lcm».body = «int_lcm» call := by
  simp only [IntGcd.«int_lcm», «int_lcm», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def int_gcdlcm(x, other)` を翻訳した Lean のコード（引数はローカル変数 `x`, `other`）。 -/
def «int_gcdlcm» (call : Callee) : RubyM Value := do
  if (← isAM "Integer" (← var "other")).truthy then
    arrLit [← call "int_gcd" [← var "x", ← var "other"], ← call "int_lcm" [← var "x", ← var "other"]]
  else
    raiseCM "TypeError" (← strLit "not an integer")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «int_gcdlcm_eq» (call : Callee) : denote call IntGcd.«int_gcdlcm».body = «int_gcdlcm» call := by
  simp only [IntGcd.«int_gcdlcm», «int_gcdlcm», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.IntGcd.Code
