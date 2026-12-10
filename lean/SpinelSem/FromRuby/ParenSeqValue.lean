-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/paren_seq_value.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ParenSeqValue

open SpinelSem

/-- `def sq_next(n)` -/
def «sq_next» : MethodDef where
  name := "sq_next"
  params := ["n"]
  body := (.seq (.assign "x" (.seq (.assign "y" (.binop .add (.var "n") (.int 1))) (.binop .mul (.var "y") (.var "y")))) (.binop .sub (.binop .add (.var "x") (.var "y")) (.var "y")))

/-- `def tri2(n)` -/
def «tri2» : MethodDef where
  name := "tri2"
  params := ["n"]
  body := (.seq (.assign "r" (.seq (.assign "s" (.int 0)) (.seq (.assign "i" (.int 0)) (.seq (.whileLoop (.binop .lt (.var "i") (.var "n")) (.seq (.assign "i" (.binop .add (.var "i") (.int 1))) (.assign "s" (.binop .add (.var "s") (.var "i"))))) (.binop .mul (.var "s") (.int 2)))))) (.var "r"))

/-- `def pick(n)` -/
def «pick» : MethodDef where
  name := "pick"
  params := ["n"]
  body := (.seq (.assign "q" (.ite (.binop .gt (.var "n") (.int 2)) (.seq (.assign "u" (.var "n")) (.binop .mul (.var "u") (.int 10))) (.seq (.assign "u" (.neg (.var "n"))) (.var "u")))) (.binop .add (.var "q") (.var "u")))

/-- `tests/programs/paren_seq_value.rb` のプログラム全体。 -/
def program : Program := [
  .defn «sq_next»,
  .defn «tri2»,
  .defn «pick»,
  .expr (.pOut [(.call "sq_next" [(.int 0)]), (.call "sq_next" [(.int 3)]), (.call "sq_next" [(.int (-5))])]),
  .expr (.pOut [(.call "tri2" [(.int 0)]), (.call "tri2" [(.int 1)]), (.call "tri2" [(.int 4)])]),
  .expr (.pOut [(.call "pick" [(.int 3)]), (.call "pick" [(.int 2)]), (.call "pick" [(.int (-1))])]),
  .expr (.pOut [(.seq (.assign "t" (.int 2)) (.binop .mul (.var "t") (.var "t"))), (.seq (.var "t") (.binop .add (.var "t") (.int 1)))])]

end SpinelSem.FromRuby.ParenSeqValue

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ParenSeqValue.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `def sq_next(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «sq_next» (call : Callee) : RubyM Value := do
  let _ ← assign "x" (← (do
    let _ ← assign "y" (← binop .add (← var "n") (← lit 1))
    binop .mul (← var "y") (← var "y")
  ))
  binop .sub (← binop .add (← var "x") (← var "y")) (← var "y")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «sq_next_eq» (call : Callee) : denote call ParenSeqValue.«sq_next».body = «sq_next» call := by
  simp only [ParenSeqValue.«sq_next», «sq_next», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `def tri2(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «tri2» (call : Callee) : RubyM Value := do
  let _ ← assign "r" (← (do
    let _ ← assign "s" (← lit 0)
    let _ ← assign "i" (← lit 0)
    let _ ← whileM (do binop .lt (← var "i") (← var "n")) (do
      let _ ← assign "i" (← binop .add (← var "i") (← lit 1))
      assign "s" (← binop .add (← var "s") (← var "i"))
    )
    binop .mul (← var "s") (← lit 2)
  ))
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «tri2_eq» (call : Callee) : denote call ParenSeqValue.«tri2».body = «tri2» call := by
  simp only [ParenSeqValue.«tri2», «tri2», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `def pick(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «pick» (call : Callee) : RubyM Value := do
  let _ ← assign "q" (← (if (← binop .gt (← var "n") (← lit 2)).truthy then (do (do
    let _ ← assign "u" (← var "n")
    binop .mul (← var "u") (← lit 10)
  )) else (do (do
    let _ ← assign "u" (← neg (← var "n"))
    var "u"
  ))))
  binop .add (← var "q") (← var "u")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «pick_eq» (call : Callee) : denote call ParenSeqValue.«pick».body = «pick» call := by
  simp only [ParenSeqValue.«pick», «pick», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ParenSeqValue.Code
