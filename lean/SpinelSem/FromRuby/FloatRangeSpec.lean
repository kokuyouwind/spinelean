-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/float_range_spec.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.FloatRangeSpec

open SpinelSem

/-- `def in_unit?(x)` -/
def «in_unit?» : MethodDef where
  name := "in_unit?"
  params := ["x"]
  body := (.send (.range (.float 0 (-1)) (.float 10 (-1)) false) "include?" [(.var "x")])

/-- `def grade(score)` -/
def «grade» : MethodDef where
  name := "grade"
  params := ["score"]
  body := (.caseWhen (.var "score") [[(.frange (.float false 0 (-1)) (.float false 600 (-1)) true)], [(.frange (.float false 600 (-1)) (.float false 800 (-1)) true)], [(.frange (.float false 800 (-1)) (.float false 1000 (-1)) false)]] [(.str "C"), (.str "B"), (.str "A"), (.str "?")])

/-- `def step_sum(a, b, s)` -/
def «step_sum» : MethodDef where
  name := "step_sum"
  params := ["a", "b", "s"]
  body := (.seq (.assign "t" (.float 0 (-1))) (.seq (.sendBlock (.range (.var "a") (.var "b") false) "step" [(.var "s")] ["x"] ["x"] (.assign "t" (.binop .add (.var "t") (.var "x")))) (.var "t")))

/-- `def iter_error(a, b)` -/
def «iter_error» : MethodDef where
  name := "iter_error"
  params := ["a", "b"]
  body := (.rescue (.seq (.send (.range (.var "a") (.var "b") false) "uniq" []) (.str "none")) [{ classes := ["TypeError"], var := some (.var "e") }] [(.send (.var "e") "message" [])])

/-- `tests/programs/float_range_spec.rb` のプログラム全体。 -/
def program : Program := [
  .defn «in_unit?»,
  .defn «grade»,
  .defn «step_sum»,
  .defn «iter_error»,
  .expr (.pOut [(.call "in_unit?" [(.float 5 (-1))])]),
  .expr (.pOut [(.call "in_unit?" [(.float 10 (-1))])]),
  .expr (.pOut [(.call "in_unit?" [(.int 1)])]),
  .expr (.pOut [(.call "in_unit?" [(.neg (.float 25 (-2)))])]),
  .expr (.pOut [(.call "grade" [(.float 595 (-1))])]),
  .expr (.pOut [(.call "grade" [(.float 600 (-1))])]),
  .expr (.pOut [(.call "grade" [(.float 7999 (-2))])]),
  .expr (.pOut [(.call "grade" [(.int 80)])]),
  .expr (.pOut [(.call "grade" [(.float 1005 (-1))])]),
  .expr (.pOut [(.call "step_sum" [(.float 0 (-1)), (.float 10 (-1)), (.float 25 (-2))])]),
  .expr (.pOut [(.call "step_sum" [(.float 10 (-1)), (.float 20 (-1)), (.float 3 (-1))])]),
  .expr (.pOut [(.call "step_sum" [(.int 1), (.float 25 (-1)), (.float 5 (-1))])]),
  .expr (.pOut [(.send (.send (.range (.float 0 (-1)) (.float 10 (-1)) false) "step" [(.float 25 (-2))]) "to_a" [])]),
  .expr (.pOut [(.call "iter_error" [(.float 10 (-1)), (.float 30 (-1))])]),
  .expr (.pOut [(.call "iter_error" [(.float 5 (-1)), (.int 1)])])]

end SpinelSem.FromRuby.FloatRangeSpec

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.FloatRangeSpec.Code

open SpinelSem

/-- `def in_unit?(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «in_unit?» (call : Callee) : RubyM Value := do
  dispatch call (← rangeM false (← floatLitM 0 (-1)) (← floatLitM 10 (-1))) "include?" [← var "x"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «in_unit?_eq» (call : Callee) : denote call FloatRangeSpec.«in_unit?».body = «in_unit?» call := by
  simp only [FloatRangeSpec.«in_unit?», «in_unit?», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `def grade(score)` を翻訳した Lean のコード（引数はローカル変数 `score`）。 -/
def «grade» (call : Callee) : RubyM Value := do
  caseM (← var "score") [[(.frange (.float false 0 (-1)) (.float false 600 (-1)) true)], [(.frange (.float false 600 (-1)) (.float false 800 (-1)) true)], [(.frange (.float false 800 (-1)) (.float false 1000 (-1)) false)]] [
    (do
      strLit "C"
    ),
    (do
      strLit "B"
    ),
    (do
      strLit "A"
    ),
    (do
      strLit "?"
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «grade_eq» (call : Callee) : denote call FloatRangeSpec.«grade».body = «grade» call := by
  simp only [FloatRangeSpec.«grade», «grade», denote_unfold] <;> rfl

/-- `def step_sum(a, b, s)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`, `s`）。 -/
def «step_sum» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← floatLitM 0 (-1))
  let _ ← sendBlock call (← rangeM false (← var "a") (← var "b")) "step" [← var "s"] (blockM ["x"] ["x"] (do
    assign "t" (← binop .add (← var "t") (← var "x"))
  ))
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «step_sum_eq» (call : Callee) : denote call FloatRangeSpec.«step_sum».body = «step_sum» call := by
  simp only [FloatRangeSpec.«step_sum», «step_sum», denote_unfold] <;> rfl

/-- `def iter_error(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «iter_error» (call : Callee) : RubyM Value := do
  rescueM (do
    let _ ← dispatch call (← rangeM false (← var "a") (← var "b")) "uniq" []
    strLit "none"
  ) [{ classes := ["TypeError"], var := some (.var "e") }] [
    (do
      dispatch call (← var "e") "message" []
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «iter_error_eq» (call : Callee) : denote call FloatRangeSpec.«iter_error».body = «iter_error» call := by
  simp only [FloatRangeSpec.«iter_error», «iter_error», denote_unfold] <;> rfl

end SpinelSem.FromRuby.FloatRangeSpec.Code
