-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/inf_range_step.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.InfRangeStep

open SpinelSem

/-- `def first_over(a, d, lim)` -/
def «first_over» : MethodDef where
  name := "first_over"
  params := ["a", "d", "lim"]
  body := (.seq (.assign "inf" (.binop .div (.float 10 (-1)) (.int 0))) (.sendBlock (.range (.var "a") (.var "inf") false) "step" [(.var "d")] ["x"] ["x"] (.ite (.binop .gt (.var "x") (.var "lim")) (.brk (.var "x")) .nil)))

/-- `def first_over_excl(a, d, lim)` -/
def «first_over_excl» : MethodDef where
  name := "first_over_excl"
  params := ["a", "d", "lim"]
  body := (.seq (.assign "inf" (.binop .div (.float 10 (-1)) (.int 0))) (.sendBlock (.range (.var "a") (.var "inf") true) "step" [(.var "d")] ["x"] ["x"] (.ite (.binop .gt (.var "x") (.var "lim")) (.brk (.var "x")) .nil)))

/-- `def first_over_quarter(lim)` -/
def «first_over_quarter» : MethodDef where
  name := "first_over_quarter"
  params := ["lim"]
  body := (.seq (.assign "inf" (.binop .div (.float 10 (-1)) (.int 0))) (.sendBlock (.range (.float 5 (-1)) (.var "inf") false) "step" [(.float 25 (-2))] ["x"] ["x"] (.ite (.binop .gt (.var "x") (.var "lim")) (.brk (.var "x")) .nil)))

/-- `def first_over_half(a, lim)` -/
def «first_over_half» : MethodDef where
  name := "first_over_half"
  params := ["a", "lim"]
  body := (.seq (.assign "inf" (.binop .div (.float 10 (-1)) (.int 0))) (.sendBlock (.range (.var "a") (.var "inf") false) "step" [(.float 5 (-1))] ["x"] ["x"] (.ite (.binop .gt (.var "x") (.var "lim")) (.brk (.var "x")) .nil)))

/-- `def first_under(a, d, lim)` -/
def «first_under» : MethodDef where
  name := "first_under"
  params := ["a", "d", "lim"]
  body := (.seq (.assign "ninf" (.binop .div (.neg (.float 10 (-1))) (.int 0))) (.sendBlock (.range (.var "a") (.var "ninf") false) "step" [(.var "d")] ["x"] ["x"] (.ite (.binop .lt (.var "x") (.var "lim")) (.brk (.var "x")) .nil)))

/-- `def neg_cover(b, x)` -/
def «neg_cover» : MethodDef where
  name := "neg_cover"
  params := ["b", "x"]
  body := (.seq (.assign "ninf" (.binop .div (.neg (.float 10 (-1))) (.int 0))) (.send (.range (.var "ninf") (.var "b") false) "cover?" [(.var "x")]))

/-- `def neg_include_excl(b, x)` -/
def «neg_include_excl» : MethodDef where
  name := "neg_include_excl"
  params := ["b", "x"]
  body := (.seq (.assign "ninf" (.binop .div (.neg (.float 10 (-1))) (.int 0))) (.send (.range (.var "ninf") (.var "b") true) "include?" [(.var "x")]))

/-- `def neg_each_count(a)` -/
def «neg_each_count» : MethodDef where
  name := "neg_each_count"
  params := ["a"]
  body := (.seq (.assign "ninf" (.binop .div (.neg (.float 10 (-1))) (.int 0))) (.seq (.assign "c" (.int 0)) (.seq (.sendBlock (.range (.var "a") (.var "ninf") false) "each" [] ["i"] ["i"] (.assign "c" (.binop .add (.var "c") (.int 1)))) (.var "c"))))

/-- `tests/programs/inf_range_step.rb` のプログラム全体。 -/
def program : Program := [
  .defn «first_over»,
  .defn «first_over_excl»,
  .defn «first_over_quarter»,
  .defn «first_over_half»,
  .defn «first_under»,
  .defn «neg_cover»,
  .defn «neg_include_excl»,
  .defn «neg_each_count»,
  .expr (.pOut [(.call "first_over" [(.int 1), (.int 3), (.int 10)])]),
  .expr (.pOut [(.call "first_over_excl" [(.int 2), (.int 3), (.int 9)])]),
  .expr (.pOut [(.call "first_over" [(.int (-3)), (.int 1), (.int (-3))])]),
  .expr (.pOut [(.call "first_over_quarter" [(.float 16 (-1))])]),
  .expr (.pOut [(.call "neg_cover" [(.int 3), (.int (-100))])]),
  .expr (.pOut [(.call "neg_cover" [(.int 3), (.int 4)])]),
  .expr (.pOut [(.call "neg_include_excl" [(.int 0), (.int (-1))])]),
  .expr (.pOut [(.call "neg_include_excl" [(.int 0), (.int 0)])]),
  .expr (.pOut [(.call "neg_each_count" [(.int 5)])]),
  .expr (.pOut [(.call "first_over_half" [(.int 1), (.int 2)])]),
  .expr (.pOut [(.call "first_under" [(.int 1), (.int (-2)), (.int (-6))])])]

end SpinelSem.FromRuby.InfRangeStep

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.InfRangeStep.Code

open SpinelSem

/-- `def first_over(a, d, lim)` を翻訳した Lean のコード（引数はローカル変数 `a`, `d`, `lim`）。 -/
def «first_over» (call : Callee) : RubyM Value := do
  let _ ← assign "inf" (← binop .div (← floatLitM 10 (-1)) (← lit 0))
  sendBlock call (← rangeM false (← var "a") (← var "inf")) "step" [← var "d"] (blockM ["x"] ["x"] (do
    if (← binop .gt (← var "x") (← var "lim")).truthy then
      breakM (← var "x")
    else
      pure .nil
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «first_over_eq» (call : Callee) : denote call InfRangeStep.«first_over».body = «first_over» call := by
  simp only [InfRangeStep.«first_over», «first_over», denote_unfold] <;> rfl

/-- `def first_over_excl(a, d, lim)` を翻訳した Lean のコード（引数はローカル変数 `a`, `d`, `lim`）。 -/
def «first_over_excl» (call : Callee) : RubyM Value := do
  let _ ← assign "inf" (← binop .div (← floatLitM 10 (-1)) (← lit 0))
  sendBlock call (← rangeM true (← var "a") (← var "inf")) "step" [← var "d"] (blockM ["x"] ["x"] (do
    if (← binop .gt (← var "x") (← var "lim")).truthy then
      breakM (← var "x")
    else
      pure .nil
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «first_over_excl_eq» (call : Callee) : denote call InfRangeStep.«first_over_excl».body = «first_over_excl» call := by
  simp only [InfRangeStep.«first_over_excl», «first_over_excl», denote_unfold] <;> rfl

/-- `def first_over_quarter(lim)` を翻訳した Lean のコード（引数はローカル変数 `lim`）。 -/
def «first_over_quarter» (call : Callee) : RubyM Value := do
  let _ ← assign "inf" (← binop .div (← floatLitM 10 (-1)) (← lit 0))
  sendBlock call (← rangeM false (← floatLitM 5 (-1)) (← var "inf")) "step" [← floatLitM 25 (-2)] (blockM ["x"] ["x"] (do
    if (← binop .gt (← var "x") (← var "lim")).truthy then
      breakM (← var "x")
    else
      pure .nil
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «first_over_quarter_eq» (call : Callee) : denote call InfRangeStep.«first_over_quarter».body = «first_over_quarter» call := by
  simp only [InfRangeStep.«first_over_quarter», «first_over_quarter», denote_unfold] <;> rfl

/-- `def first_over_half(a, lim)` を翻訳した Lean のコード（引数はローカル変数 `a`, `lim`）。 -/
def «first_over_half» (call : Callee) : RubyM Value := do
  let _ ← assign "inf" (← binop .div (← floatLitM 10 (-1)) (← lit 0))
  sendBlock call (← rangeM false (← var "a") (← var "inf")) "step" [← floatLitM 5 (-1)] (blockM ["x"] ["x"] (do
    if (← binop .gt (← var "x") (← var "lim")).truthy then
      breakM (← var "x")
    else
      pure .nil
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «first_over_half_eq» (call : Callee) : denote call InfRangeStep.«first_over_half».body = «first_over_half» call := by
  simp only [InfRangeStep.«first_over_half», «first_over_half», denote_unfold] <;> rfl

/-- `def first_under(a, d, lim)` を翻訳した Lean のコード（引数はローカル変数 `a`, `d`, `lim`）。 -/
def «first_under» (call : Callee) : RubyM Value := do
  let _ ← assign "ninf" (← binop .div (← neg (← floatLitM 10 (-1))) (← lit 0))
  sendBlock call (← rangeM false (← var "a") (← var "ninf")) "step" [← var "d"] (blockM ["x"] ["x"] (do
    if (← binop .lt (← var "x") (← var "lim")).truthy then
      breakM (← var "x")
    else
      pure .nil
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «first_under_eq» (call : Callee) : denote call InfRangeStep.«first_under».body = «first_under» call := by
  simp only [InfRangeStep.«first_under», «first_under», denote_unfold] <;> rfl

/-- `def neg_cover(b, x)` を翻訳した Lean のコード（引数はローカル変数 `b`, `x`）。 -/
def «neg_cover» (call : Callee) : RubyM Value := do
  let _ ← assign "ninf" (← binop .div (← neg (← floatLitM 10 (-1))) (← lit 0))
  dispatch call (← rangeM false (← var "ninf") (← var "b")) "cover?" [← var "x"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «neg_cover_eq» (call : Callee) : denote call InfRangeStep.«neg_cover».body = «neg_cover» call := by
  simp only [InfRangeStep.«neg_cover», «neg_cover», denote_unfold] <;> rfl

/-- `def neg_include_excl(b, x)` を翻訳した Lean のコード（引数はローカル変数 `b`, `x`）。 -/
def «neg_include_excl» (call : Callee) : RubyM Value := do
  let _ ← assign "ninf" (← binop .div (← neg (← floatLitM 10 (-1))) (← lit 0))
  dispatch call (← rangeM true (← var "ninf") (← var "b")) "include?" [← var "x"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «neg_include_excl_eq» (call : Callee) : denote call InfRangeStep.«neg_include_excl».body = «neg_include_excl» call := by
  simp only [InfRangeStep.«neg_include_excl», «neg_include_excl», denote_unfold] <;> rfl

/-- `def neg_each_count(a)` を翻訳した Lean のコード（引数はローカル変数 `a`）。 -/
def «neg_each_count» (call : Callee) : RubyM Value := do
  let _ ← assign "ninf" (← binop .div (← neg (← floatLitM 10 (-1))) (← lit 0))
  let _ ← assign "c" (← lit 0)
  let _ ← sendBlock call (← rangeM false (← var "a") (← var "ninf")) "each" [] (blockM ["i"] ["i"] (do
    assign "c" (← binop .add (← var "c") (← lit 1))
  ))
  var "c"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «neg_each_count_eq» (call : Callee) : denote call InfRangeStep.«neg_each_count».body = «neg_each_count» call := by
  simp only [InfRangeStep.«neg_each_count», «neg_each_count», denote_unfold] <;> rfl

end SpinelSem.FromRuby.InfRangeStep.Code
