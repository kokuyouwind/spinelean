-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/string_range_step_spec.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.StringRangeStepSpec

open SpinelSem

/-- `def join_step(a, b, k)` -/
def «join_step» : MethodDef where
  name := "join_step"
  params := ["a", "b", "k"]
  body := (.seq (.assign "s" (.str "")) (.seq (.sendBlock (.range (.var "a") (.var "b") false) "step" [(.var "k")] ["ch"] ["ch"] (.assign "s" (.binop .add (.var "s") (.var "ch")))) (.var "s")))

/-- `def count_step(a, b, k)` -/
def «count_step» : MethodDef where
  name := "count_step"
  params := ["a", "b", "k"]
  body := (.seq (.assign "n" (.int 0)) (.seq (.sendBlock (.range (.var "a") (.var "b") false) "step" [(.var "k")] ["t"] ["t"] (.assign "n" (.binop .add (.var "n") (.int 1)))) (.var "n")))

/-- `tests/programs/string_range_step_spec.rb` のプログラム全体。 -/
def program : Program := [
  .defn «join_step»,
  .defn «count_step»,
  .expr (.pOut [(.call "join_step" [(.str "a"), (.str "k"), (.int 3)])]),
  .expr (.pOut [(.call "join_step" [(.str "a"), (.str "e"), (.int 1)])]),
  .expr (.pOut [(.call "join_step" [(.str "e"), (.str "a"), (.int 2)])]),
  .expr (.pOut [(.call "join_step" [(.str "az"), (.str "bc"), (.int 2)])]),
  .expr (.pOut [(.call "count_step" [(.str "08"), (.str "20"), (.int 4)])]),
  .expr (.pOut [(.call "count_step" [(.str "1"), (.str "100"), (.int 7)])]),
  .expr (.pOut [(.call "count_step" [(.str "a"), (.str "zz"), (.int 26)])])]

end SpinelSem.FromRuby.StringRangeStepSpec

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.StringRangeStepSpec.Code

open SpinelSem

/-- `def join_step(a, b, k)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`, `k`）。 -/
def «join_step» (call : Callee) : RubyM Value := do
  let _ ← assign "s" (← strLit "")
  let _ ← sendBlock call (← rangeM false (← var "a") (← var "b")) "step" [← var "k"] (blockM ["ch"] ["ch"] (do
    assign "s" (← binop .add (← var "s") (← var "ch"))
  ))
  var "s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «join_step_eq» (call : Callee) : denote call StringRangeStepSpec.«join_step».body = «join_step» call := by
  simp only [StringRangeStepSpec.«join_step», «join_step», denote_unfold] <;> rfl

/-- `def count_step(a, b, k)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`, `k`）。 -/
def «count_step» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← lit 0)
  let _ ← sendBlock call (← rangeM false (← var "a") (← var "b")) "step" [← var "k"] (blockM ["t"] ["t"] (do
    assign "n" (← binop .add (← var "n") (← lit 1))
  ))
  var "n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «count_step_eq» (call : Callee) : denote call StringRangeStepSpec.«count_step».body = «count_step» call := by
  simp only [StringRangeStepSpec.«count_step», «count_step», denote_unfold] <;> rfl

end SpinelSem.FromRuby.StringRangeStepSpec.Code
