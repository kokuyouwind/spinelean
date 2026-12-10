-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_cons_both.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashConsBoth

open SpinelSem

/-- `def cons_both(h, k)` -/
def «cons_both» : MethodDef where
  name := "cons_both"
  params := ["h", "k"]
  body := (.seq (.sendBlock (.var "h") "each_cons" [(.var "k")] ["w"] ["w", "x"] (.seq (.assign "x" (.send (.send (.var "w") "[]" [(.int (-1))]) "[]" [(.int 0)])) (.seq (.send (.var "h") "[]=" [(.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 0)]), (.send (.send (.var "w") "[]" [(.int (-1))]) "[]" [(.int 1)])]) (.ite (.send (.var "h") "key?" [(.binop .add (.var "x") (.int 1))]) (.send (.var "h") "[]=" [(.binop .add (.var "x") (.int 1)), (.binop .add (.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 1)]) (.send (.send (.var "w") "[]" [(.int (-1))]) "[]" [(.int 1)]))]) .nil)))) (.var "h"))

/-- `tests/programs/hash_cons_both.rb` のプログラム全体。 -/
def program : Program := [
  .defn «cons_both»,
  .expr (.pOut [(.call "cons_both" [(.hash [.nil, (.int 0), (.int 1), (.int 1), (.int 1), (.int 2), (.int 0), (.int 3), (.int 0), (.int 4), (.int 0), (.int 5), (.int 0)]), (.int 2)])]),
  .expr (.pOut [(.call "cons_both" [(.hash [.nil, (.int 0), (.int 1), (.int 1), (.int 2), (.int 2), (.int 3), (.int 3), (.int 0), (.int 4), (.int 0), (.int 5), (.int 0), (.int 6), (.int 0)]), (.int 3)])]),
  .expr (.pOut [(.call "cons_both" [(.hash [.nil, (.int 0), (.int 3), (.int 1), (.int 0), (.int 2), (.int 0), (.int 3), (.int 0)]), (.int 1)])]),
  .expr (.pOut [(.call "cons_both" [(.hash [.nil, (.int 0), (.int 4), (.int 1), (.int 5)]), (.int 2)]), (.call "cons_both" [(.hash [.nil, (.int 0), (.int 4)]), (.int 3)])])]

end SpinelSem.FromRuby.HashConsBoth

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashConsBoth.Code

open SpinelSem

/-- `def cons_both(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «cons_both» (call : Callee) : RubyM Value := do
  let _ ← sendBlock call (← var "h") "each_cons" [← var "k"] (blockM ["w"] ["w", "x"] (do
    let _ ← assign "x" (← dispatch call (← dispatch call (← var "w") "[]" [← lit (-1)]) "[]" [← lit 0])
    let _ ← dispatch call (← var "h") "[]=" [← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "[]" [← lit 0], ← dispatch call (← dispatch call (← var "w") "[]" [← lit (-1)]) "[]" [← lit 1]]
    if (← dispatch call (← var "h") "key?" [← binop .add (← var "x") (← lit 1)]).truthy then
      dispatch call (← var "h") "[]=" [← binop .add (← var "x") (← lit 1), ← binop .add (← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "[]" [← lit 1]) (← dispatch call (← dispatch call (← var "w") "[]" [← lit (-1)]) "[]" [← lit 1])]
    else
      pure .nil
  ))
  var "h"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «cons_both_eq» (call : Callee) : denote call HashConsBoth.«cons_both».body = «cons_both» call := by
  simp only [HashConsBoth.«cons_both», «cons_both», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashConsBoth.Code
