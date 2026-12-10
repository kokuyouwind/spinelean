-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/inf_range_hit.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.InfRangeHit

open SpinelSem

/-- `def count_to_inf(a, m)` -/
def «count_to_inf» : MethodDef where
  name := "count_to_inf"
  params := ["a", "m"]
  body := (.seq (.assign "inf" (.binop .div (.float 10 (-1)) (.int 0))) (.seq (.assign "c" (.int 0)) (.seq (.sendBlock (.range (.var "a") (.var "inf") false) "each" [] ["i"] ["i"] (.seq (.assign "c" (.binop .add (.var "c") (.int 1))) (.ite (.binop .eq (.var "i") (.var "m")) (.brk .nil) .nil))) (.var "c"))))

/-- `def count_to_inf_excl(a, m)` -/
def «count_to_inf_excl» : MethodDef where
  name := "count_to_inf_excl"
  params := ["a", "m"]
  body := (.seq (.assign "inf" (.binop .div (.float 10 (-1)) (.int 0))) (.seq (.assign "c" (.int 0)) (.seq (.sendBlock (.range (.var "a") (.var "inf") true) "each" [] ["i"] ["i"] (.seq (.assign "c" (.binop .add (.var "c") (.int 1))) (.ite (.binop .eq (.var "i") (.var "m")) (.brk .nil) .nil))) (.var "c"))))

/-- `tests/programs/inf_range_hit.rb` のプログラム全体。 -/
def program : Program := [
  .defn «count_to_inf»,
  .defn «count_to_inf_excl»,
  .expr (.pOut [(.call "count_to_inf" [(.int 3), (.int 7)]), (.call "count_to_inf" [(.int (-2)), (.int (-2))]), (.call "count_to_inf" [(.int 0), (.int 100)])]),
  .expr (.pOut [(.call "count_to_inf_excl" [(.int 1), (.int 4)])])]

end SpinelSem.FromRuby.InfRangeHit

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.InfRangeHit.Code

open SpinelSem

/-- `def count_to_inf(a, m)` を翻訳した Lean のコード（引数はローカル変数 `a`, `m`）。 -/
def «count_to_inf» (call : Callee) : RubyM Value := do
  let _ ← assign "inf" (← binop .div (← floatLitM 10 (-1)) (← lit 0))
  let _ ← assign "c" (← lit 0)
  let _ ← sendBlock call (← rangeM false (← var "a") (← var "inf")) "each" [] (blockM ["i"] ["i"] (do
    let _ ← assign "c" (← binop .add (← var "c") (← lit 1))
    if (← binop .eq (← var "i") (← var "m")).truthy then
      breakM .nil
    else
      pure .nil
  ))
  var "c"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «count_to_inf_eq» (call : Callee) : denote call InfRangeHit.«count_to_inf».body = «count_to_inf» call := by
  simp only [InfRangeHit.«count_to_inf», «count_to_inf», denote_unfold] <;> rfl

/-- `def count_to_inf_excl(a, m)` を翻訳した Lean のコード（引数はローカル変数 `a`, `m`）。 -/
def «count_to_inf_excl» (call : Callee) : RubyM Value := do
  let _ ← assign "inf" (← binop .div (← floatLitM 10 (-1)) (← lit 0))
  let _ ← assign "c" (← lit 0)
  let _ ← sendBlock call (← rangeM true (← var "a") (← var "inf")) "each" [] (blockM ["i"] ["i"] (do
    let _ ← assign "c" (← binop .add (← var "c") (← lit 1))
    if (← binop .eq (← var "i") (← var "m")).truthy then
      breakM .nil
    else
      pure .nil
  ))
  var "c"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «count_to_inf_excl_eq» (call : Callee) : denote call InfRangeHit.«count_to_inf_excl».body = «count_to_inf_excl» call := by
  simp only [InfRangeHit.«count_to_inf_excl», «count_to_inf_excl», denote_unfold] <;> rfl

end SpinelSem.FromRuby.InfRangeHit.Code
