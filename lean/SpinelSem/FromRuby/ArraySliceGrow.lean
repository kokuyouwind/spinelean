-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/array_slice_grow.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArraySliceGrow

open SpinelSem

/-- `def slice_grow(xs, k, m)` -/
def «slice_grow» : MethodDef where
  name := "slice_grow"
  params := ["xs", "k", "m"]
  body := (.seq (.assign "lens" (.arr [])) (.seq (.sendBlock (.var "xs") "each_slice" [(.var "k")] ["s"] ["s"] (.seq (.send (.var "lens") "<<" [(.send (.var "s") "length" [])]) (.ite (.binop .lt (.send (.var "xs") "length" []) (.var "m")) (.send (.var "xs") "<<" [(.int 0)]) .nil))) (.var "lens")))

/-- `def repeat_first(xs, k, m)` -/
def «repeat_first» : MethodDef where
  name := "repeat_first"
  params := ["xs", "k", "m"]
  body := (.seq (.sendBlock (.var "xs") "each_slice" [(.var "k")] ["s"] ["s"] (.ite (.binop .lt (.send (.var "xs") "size" []) (.var "m")) (.send (.var "xs") "<<" [(.send (.var "s") "[]" [(.int 0)])]) .nil)) (.var "xs"))

/-- `tests/programs/array_slice_grow.rb` のプログラム全体。 -/
def program : Program := [
  .defn «slice_grow»,
  .expr (.assign "a" (.arr [(.int 1), (.int 2)])),
  .expr (.pOut [(.call "slice_grow" [(.var "a"), (.int 5), (.int 4)]), (.var "a")]),
  .expr (.pOut [(.call "slice_grow" [(.arr [(.int 7)]), (.int 3), (.int 3)])]),
  .expr (.assign "b" (.arr [(.int 1), (.int 2), (.int 3)])),
  .expr (.pOut [(.call "slice_grow" [(.var "b"), (.int 2), (.int 5)]), (.var "b")]),
  .expr (.assign "c" (.arr [(.int 1), (.int 2), (.int 3), (.int 4)])),
  .expr (.pOut [(.call "slice_grow" [(.var "c"), (.int 2), (.int 6)]), (.var "c")]),
  .expr (.pOut [(.call "slice_grow" [(.arr []), (.int 3), (.int 2)])]),
  .defn «repeat_first»,
  .expr (.pOut [(.call "repeat_first" [(.arr [(.int 5)]), (.int 3), (.int 4)]), (.call "repeat_first" [(.arr [(.sym "a")]), (.int 1), (.int 3)]), (.call "repeat_first" [(.arr [(.int 7)]), (.int 2), (.int 1)])]),
  .expr (.pOut [(.call "repeat_first" [(.arr [(.int 1), (.int 2), (.int 3)]), (.int 2), (.int 5)])]),
  .expr (.assign "d" (.arr [(.int 1), (.int 2), (.int 3)])),
  .expr (.assign "r" (.arr [])),
  .expr (.sendBlock (.var "d") "each_slice" [(.int 2)] ["s"] ["s"] (.seq (.send (.var "r") "<<" [(.var "s")]) (.ite (.andOp (.binop .eq (.send (.var "s") "length" []) (.int 1)) (.binop .lt (.send (.var "d") "size" []) (.int 5))) (.seq (.send (.var "d") "<<" [(.int 8)]) (.send (.var "d") "<<" [(.int 9)])) .nil))),
  .expr (.pOut [(.var "r"), (.var "d")])]

end SpinelSem.FromRuby.ArraySliceGrow

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArraySliceGrow.Code

open SpinelSem

/-- `def slice_grow(xs, k, m)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `k`, `m`）。 -/
def «slice_grow» (call : Callee) : RubyM Value := do
  let _ ← assign "lens" (← arrLit [])
  let _ ← sendBlock call (← var "xs") "each_slice" [← var "k"] (blockM ["s"] ["s"] (do
    let _ ← dispatch call (← var "lens") "<<" [← dispatch call (← var "s") "length" []]
    if (← binop .lt (← dispatch call (← var "xs") "length" []) (← var "m")).truthy then
      dispatch call (← var "xs") "<<" [← lit 0]
    else
      pure .nil
  ))
  var "lens"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «slice_grow_eq» (call : Callee) : denote call ArraySliceGrow.«slice_grow».body = «slice_grow» call := by
  simp only [ArraySliceGrow.«slice_grow», «slice_grow», denote_unfold] <;> rfl

/-- `def repeat_first(xs, k, m)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `k`, `m`）。 -/
def «repeat_first» (call : Callee) : RubyM Value := do
  let _ ← sendBlock call (← var "xs") "each_slice" [← var "k"] (blockM ["s"] ["s"] (do
    if (← binop .lt (← dispatch call (← var "xs") "size" []) (← var "m")).truthy then
      dispatch call (← var "xs") "<<" [← dispatch call (← var "s") "[]" [← lit 0]]
    else
      pure .nil
  ))
  var "xs"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «repeat_first_eq» (call : Callee) : denote call ArraySliceGrow.«repeat_first».body = «repeat_first» call := by
  simp only [ArraySliceGrow.«repeat_first», «repeat_first», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ArraySliceGrow.Code
