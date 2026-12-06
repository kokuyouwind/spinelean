-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/string_plus_endless_spec.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.StringPlusEndlessSpec

open SpinelSem

/-- `def first_long(a, t, n)` -/
def «first_long» : MethodDef where
  name := "first_long"
  params := ["a", "t", "n"]
  body := (.sendBlock (.range (.var "a") .nil false) "step" [(.var "t")] ["w"] ["w"] (.ite (.binop .ge (.send (.var "w") "length" []) (.var "n")) (.brk (.var "w")) .nil))

/-- `def count_upto_len(a, t, n)` -/
def «count_upto_len» : MethodDef where
  name := "count_upto_len"
  params := ["a", "t", "n"]
  body := (.seq (.assign "c" (.int 0)) (.seq (.sendBlock (.range (.var "a") .nil false) "step" [(.var "t")] ["w"] ["w"] (.seq (.ite (.binop .gt (.send (.var "w") "length" []) (.var "n")) (.brk .nil) .nil) (.assign "c" (.binop .add (.var "c") (.int 1))))) (.var "c")))

/-- `tests/programs/string_plus_endless_spec.rb` のプログラム全体。 -/
def program : Program := [
  .defn «first_long»,
  .defn «count_upto_len»,
  .expr (.pOut [(.call "first_long" [(.str "a"), (.str "bc"), (.int 6)])]),
  .expr (.pOut [(.call "first_long" [(.str "xyz"), (.str "q"), (.int 2)])]),
  .expr (.pOut [(.call "first_long" [(.str ""), (.str "ab"), (.int 5)])]),
  .expr (.pOut [(.call "count_upto_len" [(.str "a"), (.str "b"), (.int 4)])]),
  .expr (.pOut [(.call "count_upto_len" [(.str "ab"), (.str "cd"), (.int 1)])]),
  .expr (.pOut [(.call "count_upto_len" [(.str ""), (.str "xyz"), (.int 9)])])]

end SpinelSem.FromRuby.StringPlusEndlessSpec

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.StringPlusEndlessSpec.Code

open SpinelSem

/-- `def first_long(a, t, n)` を翻訳した Lean のコード（引数はローカル変数 `a`, `t`, `n`）。 -/
def «first_long» (call : Callee) : RubyM Value := do
  sendBlock call (← rangeM false (← var "a") .nil) "step" [← var "t"] (blockM ["w"] ["w"] (do
    if (← binop .ge (← dispatch call (← var "w") "length" []) (← var "n")).truthy then
      breakM (← var "w")
    else
      pure .nil
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «first_long_eq» (call : Callee) : denote call StringPlusEndlessSpec.«first_long».body = «first_long» call := by
  simp only [StringPlusEndlessSpec.«first_long», «first_long», denote_unfold] <;> rfl

/-- `def count_upto_len(a, t, n)` を翻訳した Lean のコード（引数はローカル変数 `a`, `t`, `n`）。 -/
def «count_upto_len» (call : Callee) : RubyM Value := do
  let _ ← assign "c" (← lit 0)
  let _ ← sendBlock call (← rangeM false (← var "a") .nil) "step" [← var "t"] (blockM ["w"] ["w"] (do
    let _ ← if (← binop .gt (← dispatch call (← var "w") "length" []) (← var "n")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    assign "c" (← binop .add (← var "c") (← lit 1))
  ))
  var "c"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «count_upto_len_eq» (call : Callee) : denote call StringPlusEndlessSpec.«count_upto_len».body = «count_upto_len» call := by
  simp only [StringPlusEndlessSpec.«count_upto_len», «count_upto_len», denote_unfold] <;> rfl

end SpinelSem.FromRuby.StringPlusEndlessSpec.Code
