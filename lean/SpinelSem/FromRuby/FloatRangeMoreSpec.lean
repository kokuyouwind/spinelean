-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/float_range_more_spec.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.FloatRangeMoreSpec

open SpinelSem

/-- `def int_sum(a, b)` -/
def «int_sum» : MethodDef where
  name := "int_sum"
  params := ["a", "b"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.sendBlock (.range (.var "a") (.var "b") false) "each" [] ["i"] ["i"] (.assign "t" (.binop .add (.var "t") (.var "i")))) (.var "t")))

/-- `def in10?(a, b)` -/
def «in10?» : MethodDef where
  name := "in10?"
  params := ["a", "b"]
  body := (.send (.range (.int 0) (.int 10) false) "cover?" [(.range (.var "a") (.var "b") false)])

/-- `def bounds(a, b)` -/
def «bounds» : MethodDef where
  name := "bounds"
  params := ["a", "b"]
  body := (.send (.range (.var "a") (.var "b") false) "minmax" [])

/-- `tests/programs/float_range_more_spec.rb` のプログラム全体。 -/
def program : Program := [
  .defn «int_sum»,
  .defn «in10?»,
  .defn «bounds»,
  .expr (.pOut [(.call "int_sum" [(.int 1), (.float 45 (-1))])]),
  .expr (.pOut [(.call "int_sum" [(.int 1), (.float 40 (-1))])]),
  .expr (.pOut [(.call "int_sum" [(.int 3), (.float 25 (-1))])]),
  .expr (.pOut [(.call "int_sum" [(.int (-2)), (.float 5 (-1))])]),
  .expr (.pOut [(.call "in10?" [(.int 1), (.float 25 (-1))])]),
  .expr (.pOut [(.call "in10?" [(.int 1), (.float 105 (-1))])]),
  .expr (.pOut [(.call "in10?" [(.int (-1)), (.float 5 (-1))])]),
  .expr (.pOut [(.call "bounds" [(.int 1), (.float 25 (-1))])]),
  .expr (.pOut [(.call "bounds" [(.int 3), (.float 25 (-1))])])]

end SpinelSem.FromRuby.FloatRangeMoreSpec

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.FloatRangeMoreSpec.Code

open SpinelSem

/-- `def int_sum(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «int_sum» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← sendBlock call (← rangeM false (← var "a") (← var "b")) "each" [] (blockM ["i"] ["i"] (do
    assign "t" (← binop .add (← var "t") (← var "i"))
  ))
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «int_sum_eq» (call : Callee) : denote call FloatRangeMoreSpec.«int_sum».body = «int_sum» call := by
  simp only [FloatRangeMoreSpec.«int_sum», «int_sum», denote_unfold] <;> rfl

/-- `def in10?(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «in10?» (call : Callee) : RubyM Value := do
  dispatch call (← rangeM false (← lit 0) (← lit 10)) "cover?" [← rangeM false (← var "a") (← var "b")]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «in10?_eq» (call : Callee) : denote call FloatRangeMoreSpec.«in10?».body = «in10?» call := by
  simp only [FloatRangeMoreSpec.«in10?», «in10?», denote_unfold] <;> rfl

/-- `def bounds(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «bounds» (call : Callee) : RubyM Value := do
  dispatch call (← rangeM false (← var "a") (← var "b")) "minmax" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «bounds_eq» (call : Callee) : denote call FloatRangeMoreSpec.«bounds».body = «bounds» call := by
  simp only [FloatRangeMoreSpec.«bounds», «bounds», denote_unfold] <;> rfl

end SpinelSem.FromRuby.FloatRangeMoreSpec.Code
