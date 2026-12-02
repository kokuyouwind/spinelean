-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/light_fib.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.LightFib

open SpinelSem

/-- `def next_light(s)` -/
def «next_light» : MethodDef where
  name := "next_light"
  params := ["s"]
  body := (.caseWhen (.var "s") [[(.sym "green")], [(.sym "yellow")]] [(.sym "yellow"), (.sym "red"), (.sym "green")])

/-- `def cycle(s, n)` -/
def «cycle» : MethodDef where
  name := "cycle"
  params := ["s", "n"]
  body := (.seq (.assign "i" (.int 0)) (.seq (.whileLoop (.binop .lt (.var "i") (.var "n")) (.seq (.assign "s" (.call "next_light" [(.var "s")])) (.assign "i" (.binop .add (.var "i") (.int 1))))) (.var "s")))

/-- `def fib_pair(n)` -/
def «fib_pair» : MethodDef where
  name := "fib_pair"
  params := ["n"]
  body := (.seq (.masgn [(.var "a"), (.var "b")] [(.int 0), (.int 1)]) (.seq (.assign "i" (.int 0)) (.seq (.whileLoop (.binop .lt (.var "i") (.var "n")) (.seq (.masgn [(.var "a"), (.var "b")] [(.var "b"), (.binop .add (.var "a") (.var "b"))]) (.assign "i" (.binop .add (.var "i") (.int 1))))) (.var "a"))))

/-- `tests/programs/light_fib.rb` のプログラム全体。 -/
def program : Program := [
  .expr (.constSet "STEPS" (.int 3)),
  .defn «next_light»,
  .defn «cycle»,
  .defn «fib_pair»,
  .expr (.pOut [(.call "next_light" [(.sym "green")])]),
  .expr (.pOut [(.call "cycle" [(.sym "red"), (.const "STEPS")])]),
  .expr (.puts [(.call "fib_pair" [(.int 10)])]),
  .expr (.masgn [(.var "x"), (.var "y")] [(.call "fib_pair" [(.int 5)]), (.call "fib_pair" [(.int 6)])]),
  .expr (.masgn [(.var "x"), (.var "y")] [(.var "y"), (.var "x")]),
  .expr (.puts [(.binop .sub (.var "x") (.var "y"))])]

end SpinelSem.FromRuby.LightFib

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.LightFib.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def next_light(s)` を翻訳した Lean のコード（引数はローカル変数 `s`）。 -/
def «next_light» (call : Callee) : RubyM Value := do
  caseM (← var "s") [[(.sym "green")], [(.sym "yellow")]] [
    (do
      symLit "yellow"
    ),
    (do
      symLit "red"
    ),
    (do
      symLit "green"
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «next_light_eq» (call : Callee) : denote call LightFib.«next_light».body = «next_light» call := by
  simp only [LightFib.«next_light», «next_light», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def cycle(s, n)` を翻訳した Lean のコード（引数はローカル変数 `s`, `n`）。 -/
def «cycle» (call : Callee) : RubyM Value := do
  let _ ← assign "i" (← lit 0)
  let _ ← whileM (do binop .lt (← var "i") (← var "n")) (do
    let _ ← assign "s" (← call "next_light" [← var "s"])
    assign "i" (← binop .add (← var "i") (← lit 1))
  )
  var "s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «cycle_eq» (call : Callee) : denote call LightFib.«cycle».body = «cycle» call := by
  simp only [LightFib.«cycle», «cycle», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def fib_pair(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «fib_pair» (call : Callee) : RubyM Value := do
  let _ ← masgnM [(.var "a"), (.var "b")] [← lit 0, ← lit 1]
  let _ ← assign "i" (← lit 0)
  let _ ← whileM (do binop .lt (← var "i") (← var "n")) (do
    let _ ← masgnM [(.var "a"), (.var "b")] [← var "b", ← binop .add (← var "a") (← var "b")]
    assign "i" (← binop .add (← var "i") (← lit 1))
  )
  var "a"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «fib_pair_eq» (call : Callee) : denote call LightFib.«fib_pair».body = «fib_pair» call := by
  simp only [LightFib.«fib_pair», «fib_pair», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.LightFib.Code
