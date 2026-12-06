-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/string_plus_step_spec.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.StringPlusStepSpec

open SpinelSem

/-- `def count_plus(a, b, t)` -/
def «count_plus» : MethodDef where
  name := "count_plus"
  params := ["a", "b", "t"]
  body := (.seq (.assign "n" (.int 0)) (.seq (.sendBlock (.range (.var "a") (.var "b") false) "step" [(.var "t")] ["w"] ["w"] (.assign "n" (.binop .add (.var "n") (.int 1)))) (.var "n")))

/-- `def total_len(a, b, t)` -/
def «total_len» : MethodDef where
  name := "total_len"
  params := ["a", "b", "t"]
  body := (.seq (.assign "n" (.int 0)) (.seq (.sendBlock (.range (.var "a") (.var "b") false) "step" [(.var "t")] ["w"] ["w"] (.assign "n" (.binop .add (.var "n") (.send (.var "w") "length" [])))) (.var "n")))

/-- `tests/programs/string_plus_step_spec.rb` のプログラム全体。 -/
def program : Program := [
  .defn «count_plus»,
  .defn «total_len»,
  .expr (.pOut [(.call "count_plus" [(.str "a"), (.str "aaaa"), (.str "a")])]),
  .expr (.pOut [(.call "count_plus" [(.str "ab"), (.str "ab"), (.str "x")])]),
  .expr (.pOut [(.call "count_plus" [(.str "b"), (.str "a"), (.str "a")])]),
  .expr (.pOut [(.call "count_plus" [(.str "a"), (.str "aaaa"), (.str "aa")])]),
  .expr (.pOut [(.call "count_plus" [(.str "a"), (.str "ab"), (.str "c")])]),
  .expr (.pOut [(.call "total_len" [(.str "x"), (.str "xyzyzyz"), (.str "yz")])]),
  .expr (.pOut [(.call "total_len" [(.str ""), (.str "ababab"), (.str "ab")])])]

end SpinelSem.FromRuby.StringPlusStepSpec

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.StringPlusStepSpec.Code

open SpinelSem

/-- `def count_plus(a, b, t)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`, `t`）。 -/
def «count_plus» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← lit 0)
  let _ ← sendBlock call (← rangeM false (← var "a") (← var "b")) "step" [← var "t"] (blockM ["w"] ["w"] (do
    assign "n" (← binop .add (← var "n") (← lit 1))
  ))
  var "n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «count_plus_eq» (call : Callee) : denote call StringPlusStepSpec.«count_plus».body = «count_plus» call := by
  simp only [StringPlusStepSpec.«count_plus», «count_plus», denote_unfold] <;> rfl

/-- `def total_len(a, b, t)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`, `t`）。 -/
def «total_len» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← lit 0)
  let _ ← sendBlock call (← rangeM false (← var "a") (← var "b")) "step" [← var "t"] (blockM ["w"] ["w"] (do
    assign "n" (← binop .add (← var "n") (← dispatch call (← var "w") "length" []))
  ))
  var "n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «total_len_eq» (call : Callee) : denote call StringPlusStepSpec.«total_len».body = «total_len» call := by
  simp only [StringPlusStepSpec.«total_len», «total_len», denote_unfold] <;> rfl

end SpinelSem.FromRuby.StringPlusStepSpec.Code
