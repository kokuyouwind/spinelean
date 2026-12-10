-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_slice_tail.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashSliceTail

open SpinelSem

/-- `def slice_tail(h, k)` -/
def «slice_tail» : MethodDef where
  name := "slice_tail"
  params := ["h", "k"]
  body := (.seq (.sendBlock (.var "h") "each_slice" [(.var "k")] ["s"] ["s", "x"] (.seq (.assign "x" (.binop .add (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) (.var "k"))) (.ite (.binop .lt (.send (.var "s") "length" []) (.var "k")) (.send (.var "h") "[]=" [(.var "x"), (.send (.var "s") "length" [])]) (.ite (.send (.var "h") "key?" [(.var "x")]) (.send (.var "h") "[]=" [(.var "x"), (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)])]) .nil)))) (.var "h"))

/-- `tests/programs/hash_slice_tail.rb` のプログラム全体。 -/
def program : Program := [
  .defn «slice_tail»,
  .expr (.pOut [(.call "slice_tail" [(.hash [.nil, (.int 0), (.int 5), (.int 1), (.int 7), (.int 2), (.int 0), (.int 3), (.int 0), (.int 4), (.int 0)]), (.int 2)])]),
  .expr (.pOut [(.call "slice_tail" [(.hash [.nil, (.int 0), (.int 5), (.int 1), (.int 7), (.int 2), (.int 9), (.int 3), (.int 0), (.int 4), (.int 1), (.int 5), (.int 2), (.int 6), (.int 3)]), (.int 3)])]),
  .expr (.pOut [(.call "slice_tail" [(.hash [.nil, (.int 0), (.int 1), (.int 1), (.int 2), (.int 2), (.int 3), (.int 3), (.int 4)]), (.int 2)]), (.call "slice_tail" [(.hash [.nil, (.int 0), (.int 1)]), (.int 1)])]),
  .expr (.rescue (.seq (.call "slice_tail" [(.hash [.nil, (.int 0), (.int 1)]), (.int 2)]) (.pOut [(.sym "added")])) [{ classes := ["RuntimeError"], var := none }] [(.pOut [(.sym "runtime_error")])])]

end SpinelSem.FromRuby.HashSliceTail

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashSliceTail.Code

open SpinelSem

/-- `def slice_tail(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «slice_tail» (call : Callee) : RubyM Value := do
  let _ ← sendBlock call (← var "h") "each_slice" [← var "k"] (blockM ["s"] ["s", "x"] (do
    let _ ← assign "x" (← binop .add (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) (← var "k"))
    if (← binop .lt (← dispatch call (← var "s") "length" []) (← var "k")).truthy then
      dispatch call (← var "h") "[]=" [← var "x", ← dispatch call (← var "s") "length" []]
    else
      if (← dispatch call (← var "h") "key?" [← var "x"]).truthy then
        dispatch call (← var "h") "[]=" [← var "x", ← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]]
      else
        pure .nil
  ))
  var "h"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «slice_tail_eq» (call : Callee) : denote call HashSliceTail.«slice_tail».body = «slice_tail» call := by
  simp only [HashSliceTail.«slice_tail», «slice_tail», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashSliceTail.Code
