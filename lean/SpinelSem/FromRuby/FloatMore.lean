-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/float_more.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.FloatMore

open SpinelSem

/-- `def ratio(x)` -/
def «ratio» : MethodDef where
  name := "ratio"
  params := ["x"]
  body := (.send (.var "x") "clamp" [(.float 0 (-1)), (.float 10 (-1))])

/-- `def grade(x)` -/
def «grade» : MethodDef where
  name := "grade"
  params := ["x"]
  body := (.ite (.send (.var "x") "between?" [(.float 9 (-1)), (.float 10 (-1))]) (.str "A") (.ite (.send (.var "x") "between?" [(.float 5 (-1)), (.float 9 (-1))]) (.str "B") (.str "C")))

/-- `def frac(x)` -/
def «frac» : MethodDef where
  name := "frac"
  params := ["x"]
  body := (.interp [(.send (.var "x") "numerator" []), (.str "/"), (.send (.var "x") "denominator" [])])

/-- `tests/programs/float_more.rb` のプログラム全体。 -/
def program : Program := [
  .defn «ratio»,
  .defn «grade»,
  .defn «frac»,
  .expr (.pOut [(.call "ratio" [(.float 15 (-1))])]),
  .expr (.pOut [(.call "ratio" [(.neg (.float 25 (-2)))])]),
  .expr (.pOut [(.call "ratio" [(.float 75 (-2))])]),
  .expr (.pOut [(.send (.float 20 (-1)) "clamp" [(.int 2), (.int 3)])]),
  .expr (.pOut [(.send (.float 25 (-1)) "clamp" [(.int 3), (.int 4)])]),
  .expr (.puts [(.call "grade" [(.float 95 (-2))])]),
  .expr (.puts [(.call "grade" [(.float 5 (-1))])]),
  .expr (.puts [(.call "grade" [(.float 1 (-1))])]),
  .expr (.puts [(.call "frac" [(.float 75 (-2))])]),
  .expr (.puts [(.call "frac" [(.neg (.float 25 (-1)))])]),
  .expr (.puts [(.call "frac" [(.float 1 (-1))])]),
  .expr (.puts [(.call "frac" [(.float 10 17)])]),
  .expr (.pOut [(.send (.float 0 (-1)) "numerator" [])]),
  .expr (.pOut [(.send (.float 0 (-1)) "denominator" [])]),
  .expr (.assign "nan" (.binop .div (.float 0 (-1)) (.int 0))),
  .expr (.assign "inf" (.binop .div (.float 10 (-1)) (.int 0))),
  .expr (.pOut [(.send (.var "inf") "numerator" [])]),
  .expr (.pOut [(.send (.var "inf") "denominator" [])]),
  .expr (.pOut [(.send (.var "nan") "denominator" [])]),
  .expr (.pOut [(.send (.float 25 (-1)) "eql?" [(.float 25 (-1))])]),
  .expr (.pOut [(.send (.float 20 (-1)) "eql?" [(.int 2)])]),
  .expr (.pOut [(.send (.float 0 (-1)) "eql?" [(.neg (.float 0 (-1)))])]),
  .expr (.pOut [(.send (.var "nan") "eql?" [(.var "nan")])]),
  .expr (.pOut [(.send (.float 20 (-1)) "===" [(.int 2)])]),
  .expr (.pOut [(.send (.var "nan") "===" [(.var "nan")])]),
  .expr (.pOut [(.send (.float 25 (-1)) "real" [])]),
  .expr (.pOut [(.send (.float 25 (-1)) "conj" [])]),
  .expr (.pOut [(.send (.neg (.float 25 (-1))) "conjugate" [])]),
  .expr (.pOut [(.send (.float 25 (-1)) "imag" [])]),
  .expr (.pOut [(.send (.float 25 (-1)) "imaginary" [])]),
  .expr (.pOut [(.send (.float 25 (-1)) "real?" [])]),
  .expr (.pOut [(.send (.float 25 (-1)) "angle" [])]),
  .expr (.pOut [(.send (.neg (.float 25 (-1))) "arg" [])]),
  .expr (.pOut [(.send (.neg (.float 0 (-1))) "phase" [])]),
  .expr (.pOut [(.send (.var "nan") "angle" [])]),
  .expr (.pOut [(.send (.float 314159 (-5)) "truncate" [(.int 2)])]),
  .expr (.pOut [(.send (.neg (.float 314159 (-5))) "truncate" [(.int 2)])]),
  .expr (.pOut [(.send (.neg (.float 0 (-1))) "truncate" [(.int 1)])]),
  .expr (.pOut [(.send (.float 2675 (-3)) "round" [(.float 29 (-1))])]),
  .expr (.pOut [(.send (.float 2675 (-3)) "floor" [(.float 15 (-1))])]),
  .expr (.pOut [(.send (.float 2675 (-3)) "ceil" [(.float 15 (-1))])]),
  .expr (.pOut [(.send (.neg (.float 2675 (-3))) "truncate" [(.float 25 (-1))])]),
  .expr (.rescue (.pOut [(.send (.float 10 (-1)) "clamp" [(.float 30 (-1)), (.float 20 (-1))])]) [{ classes := ["ArgumentError"], var := none }] [(.puts [(.str "ArgumentError")])]),
  .expr (.rescue (.pOut [(.send (.float 10 (-1)) "between?" [(.var "nan"), (.float 20 (-1))])]) [{ classes := ["ArgumentError"], var := none }] [(.puts [(.str "ArgumentError")])])]

end SpinelSem.FromRuby.FloatMore

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.FloatMore.Code

open SpinelSem

/-- `def ratio(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «ratio» (call : Callee) : RubyM Value := do
  dispatch call (← var "x") "clamp" [← floatLitM 0 (-1), ← floatLitM 10 (-1)]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ratio_eq» (call : Callee) : denote call FloatMore.«ratio».body = «ratio» call := by
  simp only [FloatMore.«ratio», «ratio», denote_unfold] <;> rfl

/-- `def grade(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «grade» (call : Callee) : RubyM Value := do
  if (← dispatch call (← var "x") "between?" [← floatLitM 9 (-1), ← floatLitM 10 (-1)]).truthy then
    strLit "A"
  else
    if (← dispatch call (← var "x") "between?" [← floatLitM 5 (-1), ← floatLitM 9 (-1)]).truthy then
      strLit "B"
    else
      strLit "C"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «grade_eq» (call : Callee) : denote call FloatMore.«grade».body = «grade» call := by
  simp only [FloatMore.«grade», «grade», denote_unfold] <;> rfl

/-- `def frac(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «frac» (call : Callee) : RubyM Value := do
  interp [← dispatch call (← var "x") "numerator" [], ← strLit "/", ← dispatch call (← var "x") "denominator" []]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «frac_eq» (call : Callee) : denote call FloatMore.«frac».body = «frac» call := by
  simp only [FloatMore.«frac», «frac», denote_unfold] <;> rfl

end SpinelSem.FromRuby.FloatMore.Code
