-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_slice_both.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashSliceBoth

open SpinelSem

/-- `def slice_both(h, k)` -/
def «slice_both» : MethodDef where
  name := "slice_both"
  params := ["h", "k"]
  body := (.seq (.sendBlock (.var "h") "each_slice" [(.var "k")] ["s"] ["s", "x"] (.seq (.assign "x" (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)])) (.seq (.send (.var "h") "[]=" [(.var "x"), (.send (.send (.var "s") "[]" [(.int (-1))]) "[]" [(.int 1)])]) (.ite (.send (.var "h") "key?" [(.binop .add (.var "x") (.var "k"))]) (.send (.var "h") "[]=" [(.binop .add (.var "x") (.var "k")), (.binop .add (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) (.send (.send (.var "s") "[]" [(.int (-1))]) "[]" [(.int 1)]))]) .nil)))) (.var "h"))

/-- `tests/programs/hash_slice_both.rb` のプログラム全体。 -/
def program : Program := [
  .defn «slice_both»,
  .expr (.pOut [(.call "slice_both" [(.hash [.nil, (.int 0), (.int 1), (.int 1), (.int 2), (.int 2), (.int 0), (.int 3), (.int 3), (.int 4), (.int 0), (.int 5), (.int 4)]), (.int 2)])]),
  .expr (.pOut [(.call "slice_both" [(.hash [.nil, (.int 0), (.int 1), (.int 1), (.int 2), (.int 2), (.int 3), (.int 3), (.int 0), (.int 4), (.int 5), (.int 5), (.int 6), (.int 6), (.int 0), (.int 7), (.int 8)]), (.int 3)])]),
  .expr (.pOut [(.call "slice_both" [(.hash [.nil, (.int 0), (.int 3), (.int 1), (.int 0), (.int 2), (.int 0), (.int 3), (.int 0)]), (.int 1)])]),
  .expr (.pOut [(.call "slice_both" [(.hash [.nil, (.int 0), (.int 4), (.int 1), (.int 5)]), (.int 2)]), (.call "slice_both" [(.hash [.nil, (.int 0), (.int 1), (.int 1), (.int 2), (.int 2), (.int 0)]), (.int 2)])]),
  .expr (.pOut [(.call "slice_both" [(.hash [.nil, (.int 0), (.int 7), (.int 1), (.int 8), (.int 2), (.int 9)]), (.int 5)]), (.call "slice_both" [(.hash [.nil, (.int 0), (.int 6)]), (.int 4)])])]

end SpinelSem.FromRuby.HashSliceBoth

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashSliceBoth.Code

open SpinelSem

/-- `def slice_both(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «slice_both» (call : Callee) : RubyM Value := do
  let _ ← sendBlock call (← var "h") "each_slice" [← var "k"] (blockM ["s"] ["s", "x"] (do
    let _ ← assign "x" (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0])
    let _ ← dispatch call (← var "h") "[]=" [← var "x", ← dispatch call (← dispatch call (← var "s") "[]" [← lit (-1)]) "[]" [← lit 1]]
    if (← dispatch call (← var "h") "key?" [← binop .add (← var "x") (← var "k")]).truthy then
      dispatch call (← var "h") "[]=" [← binop .add (← var "x") (← var "k"), ← binop .add (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) (← dispatch call (← dispatch call (← var "s") "[]" [← lit (-1)]) "[]" [← lit 1])]
    else
      pure .nil
  ))
  var "h"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «slice_both_eq» (call : Callee) : denote call HashSliceBoth.«slice_both».body = «slice_both» call := by
  simp only [HashSliceBoth.«slice_both», «slice_both», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashSliceBoth.Code
