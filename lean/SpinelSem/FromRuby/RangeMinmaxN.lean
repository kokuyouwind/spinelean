-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/range_minmax_n.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RangeMinmaxN

open SpinelSem

/-- `def top(n, k)` -/
def «top» : MethodDef where
  name := "top"
  params := ["n", "k"]
  body := (.send (.range (.int 1) (.var "n") false) "max" [(.var "k")])

/-- `def best_mod(a, b, m)` -/
def «best_mod» : MethodDef where
  name := "best_mod"
  params := ["a", "b", "m"]
  body := (.sendBlock (.range (.var "a") (.var "b") false) "max" [] ["x", "y"] ["x", "y"] (.send (.binop .mod (.var "x") (.var "m")) "<=>" [(.binop .mod (.var "y") (.var "m"))]))

/-- `def nearest(a, b, t)` -/
def «nearest» : MethodDef where
  name := "nearest"
  params := ["a", "b", "t"]
  body := (.sendBlock (.range (.var "a") (.var "b") false) "min" [] ["x", "y"] ["x", "y"] (.send (.send (.binop .sub (.var "x") (.var "t")) "abs" []) "<=>" [(.send (.binop .sub (.var "y") (.var "t")) "abs" [])]))

/-- `def total(n)` -/
def «total» : MethodDef where
  name := "total"
  params := ["n"]
  body := (.seq (.assign "s" (.int 0)) (.seq (.sendBlock (.range (.int 1) (.var "n") false) "each_entry" [] ["v"] ["v"] (.assign "s" (.binop .add (.var "s") (.var "v")))) (.var "s")))

/-- `tests/programs/range_minmax_n.rb` のプログラム全体。 -/
def program : Program := [
  .defn «top»,
  .defn «best_mod»,
  .defn «nearest»,
  .defn «total»,
  .expr (.pOut [(.call "top" [(.int 5), (.int 2)])]),
  .expr (.pOut [(.send (.range (.int 1) (.int 4) true) "min" [(.int 2)])]),
  .expr (.pOut [(.send (.range (.int 3) (.int 1) false) "max" [(.int 2)])]),
  .expr (.pOut [(.call "best_mod" [(.int 1), (.int 10), (.int 4)])]),
  .expr (.pOut [(.call "nearest" [(.int (-5)), (.int 5), (.int 3)])]),
  .expr (.pOut [(.call "total" [(.int 4)])]),
  .expr (.pOut [(.sendBlock (.range (.int 1) (.int 9) false) "each_entry" [] ["v"] ["v"] (.ite (.binop .gt (.var "v") (.int 2)) (.brk (.binop .mul (.var "v") (.int 10))) .nil))]),
  .expr (.rescue (.send (.range (.int 1) (.int 3) false) "max" [(.int (-1))]) [{ classes := ["ArgumentError"], var := none }] [(.puts [(.str "ArgumentError")])])]

end SpinelSem.FromRuby.RangeMinmaxN

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RangeMinmaxN.Code

open SpinelSem

/-- `def top(n, k)` を翻訳した Lean のコード（引数はローカル変数 `n`, `k`）。 -/
def «top» (call : Callee) : RubyM Value := do
  dispatch call (← rangeM false (← lit 1) (← var "n")) "max" [← var "k"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «top_eq» (call : Callee) : denote call RangeMinmaxN.«top».body = «top» call := by
  simp only [RangeMinmaxN.«top», «top», denote_unfold] <;> rfl

/-- `def best_mod(a, b, m)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`, `m`）。 -/
def «best_mod» (call : Callee) : RubyM Value := do
  sendBlock call (← rangeM false (← var "a") (← var "b")) "max" [] (blockM ["x", "y"] ["x", "y"] (do
    dispatch call (← binop .mod (← var "x") (← var "m")) "<=>" [← binop .mod (← var "y") (← var "m")]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «best_mod_eq» (call : Callee) : denote call RangeMinmaxN.«best_mod».body = «best_mod» call := by
  simp only [RangeMinmaxN.«best_mod», «best_mod», denote_unfold] <;> rfl

/-- `def nearest(a, b, t)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`, `t`）。 -/
def «nearest» (call : Callee) : RubyM Value := do
  sendBlock call (← rangeM false (← var "a") (← var "b")) "min" [] (blockM ["x", "y"] ["x", "y"] (do
    dispatch call (← dispatch call (← binop .sub (← var "x") (← var "t")) "abs" []) "<=>" [← dispatch call (← binop .sub (← var "y") (← var "t")) "abs" []]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «nearest_eq» (call : Callee) : denote call RangeMinmaxN.«nearest».body = «nearest» call := by
  simp only [RangeMinmaxN.«nearest», «nearest», denote_unfold] <;> rfl

/-- `def total(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «total» (call : Callee) : RubyM Value := do
  let _ ← assign "s" (← lit 0)
  let _ ← sendBlock call (← rangeM false (← lit 1) (← var "n")) "each_entry" [] (blockM ["v"] ["v"] (do
    assign "s" (← binop .add (← var "s") (← var "v"))
  ))
  var "s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «total_eq» (call : Callee) : denote call RangeMinmaxN.«total».body = «total» call := by
  simp only [RangeMinmaxN.«total», «total», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RangeMinmaxN.Code
