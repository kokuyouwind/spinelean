-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/string_step_endless_spec.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.StringStepEndlessSpec

open SpinelSem

/-- `def nth_step(a, k, m)` -/
def «nth_step» : MethodDef where
  name := "nth_step"
  params := ["a", "k", "m"]
  body := (.seq (.assign "c" (.int 0)) (.sendBlock (.range (.var "a") .nil false) "step" [(.var "k")] ["s"] ["s"] (.seq (.ite (.binop .eq (.var "c") (.var "m")) (.brk (.var "s")) .nil) (.assign "c" (.binop .add (.var "c") (.int 1))))))

/-- `def join_first(a, k, m)` -/
def «join_first» : MethodDef where
  name := "join_first"
  params := ["a", "k", "m"]
  body := (.seq (.assign "s" (.str "")) (.seq (.assign "c" (.int 0)) (.seq (.sendBlock (.range (.var "a") .nil false) "step" [(.var "k")] ["t"] ["t"] (.seq (.ite (.binop .eq (.var "c") (.var "m")) (.brk .nil) .nil) (.seq (.assign "s" (.binop .add (.var "s") (.var "t"))) (.assign "c" (.binop .add (.var "c") (.int 1)))))) (.var "s"))))

/-- `tests/programs/string_step_endless_spec.rb` のプログラム全体。 -/
def program : Program := [
  .defn «nth_step»,
  .defn «join_first»,
  .expr (.pOut [(.call "nth_step" [(.str "7"), (.int 3), (.int 4)])]),
  .expr (.pOut [(.call "nth_step" [(.str "007"), (.int 5), (.int 2)])]),
  .expr (.pOut [(.call "nth_step" [(.str "a"), (.int 2), (.int 3)])]),
  .expr (.pOut [(.call "nth_step" [(.str "az"), (.int 1), (.int 1)])]),
  .expr (.pOut [(.call "nth_step" [(.str "x"), (.int 1), (.int 0)])]),
  .expr (.pOut [(.call "join_first" [(.str "8"), (.int 1), (.int 4)])]),
  .expr (.pOut [(.call "join_first" [(.str "y"), (.int 3), (.int 3)])]),
  .expr (.pOut [(.call "join_first" [(.str "1"), (.int 10), (.int 0)])])]

end SpinelSem.FromRuby.StringStepEndlessSpec

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.StringStepEndlessSpec.Code

open SpinelSem

/-- `def nth_step(a, k, m)` を翻訳した Lean のコード（引数はローカル変数 `a`, `k`, `m`）。 -/
def «nth_step» (call : Callee) : RubyM Value := do
  let _ ← assign "c" (← lit 0)
  sendBlock call (← rangeM false (← var "a") .nil) "step" [← var "k"] (blockM ["s"] ["s"] (do
    let _ ← if (← binop .eq (← var "c") (← var "m")).truthy then (do
        breakM (← var "s")
      ) else (do
        pure .nil
      )
    assign "c" (← binop .add (← var "c") (← lit 1))
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «nth_step_eq» (call : Callee) : denote call StringStepEndlessSpec.«nth_step».body = «nth_step» call := by
  simp only [StringStepEndlessSpec.«nth_step», «nth_step», denote_unfold] <;> rfl

/-- `def join_first(a, k, m)` を翻訳した Lean のコード（引数はローカル変数 `a`, `k`, `m`）。 -/
def «join_first» (call : Callee) : RubyM Value := do
  let _ ← assign "s" (← strLit "")
  let _ ← assign "c" (← lit 0)
  let _ ← sendBlock call (← rangeM false (← var "a") .nil) "step" [← var "k"] (blockM ["t"] ["t"] (do
    let _ ← if (← binop .eq (← var "c") (← var "m")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← assign "s" (← binop .add (← var "s") (← var "t"))
    assign "c" (← binop .add (← var "c") (← lit 1))
  ))
  var "s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «join_first_eq» (call : Callee) : denote call StringStepEndlessSpec.«join_first».body = «join_first» call := by
  simp only [StringStepEndlessSpec.«join_first», «join_first», denote_unfold] <;> rfl

end SpinelSem.FromRuby.StringStepEndlessSpec.Code
