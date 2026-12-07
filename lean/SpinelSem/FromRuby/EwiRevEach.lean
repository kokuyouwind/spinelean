-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/ewi_rev_each.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EwiRevEach

open SpinelSem

/-- `def ewi_last_over(xs, m)` -/
def «ewi_last_over» : MethodDef where
  name := "ewi_last_over"
  params := ["xs", "m"]
  body := (.seq (.assign "r" (.int (-1))) (.seq (.sendBlock (.send (.var "xs") "each_with_index" []) "reverse_each" [] ["x", "i"] ["x", "i"] (.ite (.binop .gt (.var "x") (.var "m")) (.seq (.assign "r" (.var "i")) (.brk .nil)) .nil)) (.var "r")))

/-- `tests/programs/ewi_rev_each.rb` のプログラム全体。 -/
def program : Program := [
  .defn «ewi_last_over»,
  .expr (.pOut [(.call "ewi_last_over" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)]), (.int 3)])]),
  .expr (.pOut [(.call "ewi_last_over" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)]), (.int 4)])]),
  .expr (.pOut [(.call "ewi_last_over" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)]), (.int 5)])]),
  .expr (.pOut [(.call "ewi_last_over" [(.arr []), (.int 0)])]),
  .expr (.pOut [(.call "ewi_last_over" [(.arr [(.int 7), (.int 2)]), (.int 2)])])]

end SpinelSem.FromRuby.EwiRevEach

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EwiRevEach.Code

open SpinelSem

/-- `def ewi_last_over(xs, m)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `m`）。 -/
def «ewi_last_over» (call : Callee) : RubyM Value := do
  let _ ← assign "r" (← lit (-1))
  let _ ← sendBlock call (← dispatch call (← var "xs") "each_with_index" []) "reverse_each" [] (blockM ["x", "i"] ["x", "i"] (do
    if (← binop .gt (← var "x") (← var "m")).truthy then
      let _ ← assign "r" (← var "i")
      breakM .nil
    else
      pure .nil
  ))
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ewi_last_over_eq» (call : Callee) : denote call EwiRevEach.«ewi_last_over».body = «ewi_last_over» call := by
  simp only [EwiRevEach.«ewi_last_over», «ewi_last_over», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EwiRevEach.Code
