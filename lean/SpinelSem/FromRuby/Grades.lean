-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/grades.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.Grades

open SpinelSem

/-- `def grade(score)` -/
def «grade» : MethodDef where
  name := "grade"
  params := ["score"]
  body := (.caseWhen (.var "score") [[(.range 90 100 false)], [(.range 80 90 true)], [(.range 70 80 true)], [(.range 0 70 true)]] [(.str "A"), (.str "B"), (.str "C"), (.str "D"), (.str "invalid")])

/-- `def valid?(score)` -/
def «valid?» : MethodDef where
  name := "valid?"
  params := ["score"]
  body := (.send (.range (.int 0) (.int 100) false) "include?" [(.var "score")])

/-- `def range_sum(a, b)` -/
def «range_sum» : MethodDef where
  name := "range_sum"
  params := ["a", "b"]
  body := (.seq (.assign "s" (.int 0)) (.seq (.sendBlock (.range (.var "a") (.var "b") false) "each" [] ["i"] ["i"] (.assign "s" (.binop .add (.var "s") (.var "i")))) (.var "s")))

/-- `def clamp(x)` -/
def «clamp» : MethodDef where
  name := "clamp"
  params := ["x"]
  body := (.seq (.ite (.binop .lt (.var "x") (.int 0)) (.assign "x" (.int 0)) .nil) (.seq (.ite (.binop .le (.var "x") (.int 100)) .nil (.assign "x" (.int 100))) (.var "x")))

/-- `def digits(n)` -/
def «digits» : MethodDef where
  name := "digits"
  params := ["n"]
  body := (.seq (.assign "d" (.int 1)) (.seq (.whileLoop (.notOp (.binop .lt (.var "n") (.int 10))) (.seq (.assign "n" (.binop .div (.var "n") (.int 10))) (.assign "d" (.binop .add (.var "d") (.int 1))))) (.var "d")))

/-- `def round_up10(n)` -/
def «round_up10» : MethodDef where
  name := "round_up10"
  params := ["n"]
  body := (.seq (.whileLoop (.binop .ne (.binop .mod (.var "n") (.int 10)) (.int 0)) (.assign "n" (.binop .add (.var "n") (.int 1)))) (.var "n"))

/-- `tests/programs/grades.rb` のプログラム全体。 -/
def program : Program := [
  .defn «grade»,
  .defn «valid?»,
  .defn «range_sum»,
  .defn «clamp»,
  .defn «digits»,
  .defn «round_up10»,
  .expr (.puts [(.call "grade" [(.int 95)])]),
  .expr (.puts [(.call "grade" [(.int 80)])]),
  .expr (.puts [(.call "grade" [(.int 79)])]),
  .expr (.puts [(.call "grade" [(.int (-1))])]),
  .expr (.puts [(.call "grade" [(.int 101)])]),
  .expr (.puts [(.call "valid?" [(.int 100)])]),
  .expr (.puts [(.call "valid?" [(.int 101)])]),
  .expr (.puts [(.call "range_sum" [(.int 1), (.int 100)])]),
  .expr (.puts [(.call "range_sum" [(.int 5), (.int 4)])]),
  .expr (.puts [(.call "clamp" [(.int (-7))])]),
  .expr (.puts [(.call "clamp" [(.int 42)])]),
  .expr (.puts [(.call "clamp" [(.int 250)])]),
  .expr (.puts [(.call "digits" [(.int 0)])]),
  .expr (.puts [(.call "digits" [(.int 2027)])]),
  .expr (.puts [(.call "round_up10" [(.int 2027)])]),
  .expr (.puts [(.call "round_up10" [(.int 2030)])]),
  .expr (.puts [(.call "round_up10" [(.int (-15))])])]

end SpinelSem.FromRuby.Grades

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.Grades.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def grade(score)` を翻訳した Lean のコード（引数はローカル変数 `score`）。 -/
def «grade» (call : Callee) : RubyM Value := do
  caseM (← var "score") [[(.range 90 100 false)], [(.range 80 90 true)], [(.range 70 80 true)], [(.range 0 70 true)]] [
    (do
      strLit "A"
    ),
    (do
      strLit "B"
    ),
    (do
      strLit "C"
    ),
    (do
      strLit "D"
    ),
    (do
      strLit "invalid"
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «grade_eq» (call : Callee) : denote call Grades.«grade».body = «grade» call := by
  simp only [Grades.«grade», «grade», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def valid?(score)` を翻訳した Lean のコード（引数はローカル変数 `score`）。 -/
def «valid?» (call : Callee) : RubyM Value := do
  dispatch call (← rangeM false (← lit 0) (← lit 100)) "include?" [← var "score"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «valid?_eq» (call : Callee) : denote call Grades.«valid?».body = «valid?» call := by
  simp only [Grades.«valid?», «valid?», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def range_sum(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «range_sum» (call : Callee) : RubyM Value := do
  let _ ← assign "s" (← lit 0)
  let _ ← sendBlock call (← rangeM false (← var "a") (← var "b")) "each" [] (blockM ["i"] ["i"] (do
    assign "s" (← binop .add (← var "s") (← var "i"))
  ))
  var "s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_sum_eq» (call : Callee) : denote call Grades.«range_sum».body = «range_sum» call := by
  simp only [Grades.«range_sum», «range_sum», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def clamp(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «clamp» (call : Callee) : RubyM Value := do
  let _ ← if (← binop .lt (← var "x") (← lit 0)).truthy then (do
      assign "x" (← lit 0)
    ) else (do
      pure .nil
    )
  let _ ← if (← binop .le (← var "x") (← lit 100)).truthy then (do
      pure .nil
    ) else (do
      assign "x" (← lit 100)
    )
  var "x"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «clamp_eq» (call : Callee) : denote call Grades.«clamp».body = «clamp» call := by
  simp only [Grades.«clamp», «clamp», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def digits(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «digits» (call : Callee) : RubyM Value := do
  let _ ← assign "d" (← lit 1)
  let _ ← whileM (do notM (← binop .lt (← var "n") (← lit 10))) (do
    let _ ← assign "n" (← binop .div (← var "n") (← lit 10))
    assign "d" (← binop .add (← var "d") (← lit 1))
  )
  var "d"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «digits_eq» (call : Callee) : denote call Grades.«digits».body = «digits» call := by
  simp only [Grades.«digits», «digits», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def round_up10(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «round_up10» (call : Callee) : RubyM Value := do
  let _ ← whileM (do binop .ne (← binop .mod (← var "n") (← lit 10)) (← lit 0)) (do
    assign "n" (← binop .add (← var "n") (← lit 1))
  )
  var "n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «round_up10_eq» (call : Callee) : denote call Grades.«round_up10».body = «round_up10» call := by
  simp only [Grades.«round_up10», «round_up10», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.Grades.Code
