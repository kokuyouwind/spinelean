-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/endless_range_hit.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EndlessRangeHit

open SpinelSem

/-- `def count_to(a, m)` -/
def «count_to» : MethodDef where
  name := "count_to"
  params := ["a", "m"]
  body := (.seq (.assign "c" (.int 0)) (.seq (.sendBlock (.range (.var "a") .nil false) "each" [] ["i"] ["i"] (.seq (.assign "c" (.binop .add (.var "c") (.int 1))) (.ite (.binop .eq (.var "i") (.var "m")) (.brk .nil) .nil))) (.var "c")))

/-- `def count_down_to(b, m)` -/
def «count_down_to» : MethodDef where
  name := "count_down_to"
  params := ["b", "m"]
  body := (.seq (.assign "c" (.int 0)) (.seq (.sendBlock (.range .nil (.var "b") false) "reverse_each" [] ["i"] ["i"] (.seq (.assign "c" (.binop .add (.var "c") (.int 1))) (.ite (.binop .eq (.var "i") (.var "m")) (.brk .nil) .nil))) (.var "c")))

/-- `def step_hits(a, d, m)` -/
def «step_hits» : MethodDef where
  name := "step_hits"
  params := ["a", "d", "m"]
  body := (.seq (.assign "c" (.int 0)) (.seq (.sendBlock (.range (.var "a") .nil false) "step" [(.var "d")] ["x"] ["x"] (.seq (.assign "c" (.binop .add (.var "c") (.int 1))) (.ite (.binop .eq (.var "x") (.var "m")) (.brk .nil) .nil))) (.var "c")))

/-- `tests/programs/endless_range_hit.rb` のプログラム全体。 -/
def program : Program := [
  .defn «count_to»,
  .defn «count_down_to»,
  .defn «step_hits»,
  .expr (.pOut [(.call "count_to" [(.int 3), (.int 7)]), (.call "count_to" [(.int (-2)), (.int (-2))]), (.call "count_to" [(.int 0), (.int 100)])]),
  .expr (.pOut [(.call "count_down_to" [(.int 5), (.int 1)]), (.call "count_down_to" [(.int (-3)), (.int (-3))])]),
  .expr (.pOut [(.call "step_hits" [(.int 1), (.int 3), (.int 10)]), (.call "step_hits" [(.int 10), (.int (-4)), (.int (-6))]), (.call "step_hits" [(.int 4), (.int 2), (.int 4)])])]

end SpinelSem.FromRuby.EndlessRangeHit

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EndlessRangeHit.Code

open SpinelSem

/-- `def count_to(a, m)` を翻訳した Lean のコード（引数はローカル変数 `a`, `m`）。 -/
def «count_to» (call : Callee) : RubyM Value := do
  let _ ← assign "c" (← lit 0)
  let _ ← sendBlock call (← rangeM false (← var "a") .nil) "each" [] (blockM ["i"] ["i"] (do
    let _ ← assign "c" (← binop .add (← var "c") (← lit 1))
    if (← binop .eq (← var "i") (← var "m")).truthy then
      breakM .nil
    else
      pure .nil
  ))
  var "c"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «count_to_eq» (call : Callee) : denote call EndlessRangeHit.«count_to».body = «count_to» call := by
  simp only [EndlessRangeHit.«count_to», «count_to», denote_unfold] <;> rfl

/-- `def count_down_to(b, m)` を翻訳した Lean のコード（引数はローカル変数 `b`, `m`）。 -/
def «count_down_to» (call : Callee) : RubyM Value := do
  let _ ← assign "c" (← lit 0)
  let _ ← sendBlock call (← rangeM false .nil (← var "b")) "reverse_each" [] (blockM ["i"] ["i"] (do
    let _ ← assign "c" (← binop .add (← var "c") (← lit 1))
    if (← binop .eq (← var "i") (← var "m")).truthy then
      breakM .nil
    else
      pure .nil
  ))
  var "c"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «count_down_to_eq» (call : Callee) : denote call EndlessRangeHit.«count_down_to».body = «count_down_to» call := by
  simp only [EndlessRangeHit.«count_down_to», «count_down_to», denote_unfold] <;> rfl

/-- `def step_hits(a, d, m)` を翻訳した Lean のコード（引数はローカル変数 `a`, `d`, `m`）。 -/
def «step_hits» (call : Callee) : RubyM Value := do
  let _ ← assign "c" (← lit 0)
  let _ ← sendBlock call (← rangeM false (← var "a") .nil) "step" [← var "d"] (blockM ["x"] ["x"] (do
    let _ ← assign "c" (← binop .add (← var "c") (← lit 1))
    if (← binop .eq (← var "x") (← var "m")).truthy then
      breakM .nil
    else
      pure .nil
  ))
  var "c"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «step_hits_eq» (call : Callee) : denote call EndlessRangeHit.«step_hits».body = «step_hits» call := by
  simp only [EndlessRangeHit.«step_hits», «step_hits», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EndlessRangeHit.Code
