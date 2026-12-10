-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_cons_rewrite.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashConsRewrite

open SpinelSem

/-- `def cycle_vals(h, k)` -/
def «cycle_vals» : MethodDef where
  name := "cycle_vals"
  params := ["h", "k"]
  body := (.seq (.sendBlock (.var "h") "each_cons" [(.var "k")] ["w"] ["w", "x"] (.seq (.assign "x" (.binop .add (.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 0)]) (.var "k"))) (.ite (.send (.var "h") "key?" [(.var "x")]) (.send (.var "h") "[]=" [(.var "x"), (.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 1)])]) .nil))) (.var "h"))

/-- `tests/programs/hash_cons_rewrite.rb` のプログラム全体。 -/
def program : Program := [
  .defn «cycle_vals»,
  .expr (.pOut [(.call "cycle_vals" [(.hash [.nil, (.int 0), (.int 5), (.int 1), (.int 7), (.int 2), (.int 0), (.int 3), (.int 0), (.int 4), (.int 0)]), (.int 2)])]),
  .expr (.pOut [(.call "cycle_vals" [(.hash [.nil, (.int 0), (.int 5), (.int 1), (.int 7), (.int 2), (.int 9), (.int 3), (.int 0), (.int 4), (.int 0), (.int 5), (.int 1), (.int 6), (.int 2)]), (.int 3)])]),
  .expr (.pOut [(.call "cycle_vals" [(.hash [.nil, (.int 0), (.sym "a"), (.int 1), (.sym "b")]), (.int 2)]), (.call "cycle_vals" [(.hash [.nil, (.int 0), (.int 1)]), (.int 2)]), (.call "cycle_vals" [(.hash [.nil, (.int 0), (.int 3), (.int 1), (.int 4), (.int 2), (.int 5)]), (.int 1)])]),
  .expr (.assign "f" (.hash [.nil, (.int 0), (.int 1), (.int 1), (.int 1), (.int 2), (.int 0), (.int 3), (.int 0), (.int 4), (.int 0), (.int 5), (.int 0)])),
  .expr (.assign "ws" (.arr [])),
  .expr (.sendBlock (.var "f") "each_cons" [(.int 2)] ["w"] ["w", "x"] (.seq (.send (.var "ws") "<<" [(.var "w")]) (.seq (.assign "x" (.binop .add (.send (.send (.var "w") "[]" [(.int 1)]) "[]" [(.int 0)]) (.int 1))) (.ite (.send (.var "f") "key?" [(.var "x")]) (.send (.var "f") "[]=" [(.var "x"), (.binop .add (.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 1)]) (.send (.send (.var "w") "[]" [(.int 1)]) "[]" [(.int 1)]))]) .nil)))),
  .expr (.pOut [(.var "ws"), (.var "f")])]

end SpinelSem.FromRuby.HashConsRewrite

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashConsRewrite.Code

open SpinelSem

/-- `def cycle_vals(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «cycle_vals» (call : Callee) : RubyM Value := do
  let _ ← sendBlock call (← var "h") "each_cons" [← var "k"] (blockM ["w"] ["w", "x"] (do
    let _ ← assign "x" (← binop .add (← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "[]" [← lit 0]) (← var "k"))
    if (← dispatch call (← var "h") "key?" [← var "x"]).truthy then
      dispatch call (← var "h") "[]=" [← var "x", ← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "[]" [← lit 1]]
    else
      pure .nil
  ))
  var "h"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «cycle_vals_eq» (call : Callee) : denote call HashConsRewrite.«cycle_vals».body = «cycle_vals» call := by
  simp only [HashConsRewrite.«cycle_vals», «cycle_vals», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashConsRewrite.Code
