-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/array_slice_pad_last.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArraySlicePadLast

open SpinelSem

/-- `def pad_last(xs, k)` -/
def «pad_last» : MethodDef where
  name := "pad_last"
  params := ["xs", "k"]
  body := (.seq (.assign "c" (.int 0)) (.seq (.sendBlock (.var "xs") "each_slice" [(.var "k")] ["s"] ["s"] (.seq (.assign "c" (.binop .add (.var "c") (.int 1))) (.ite (.binop .lt (.send (.var "s") "length" []) (.var "k")) (.send (.var "xs") "<<" [(.int 0)]) .nil))) (.var "c")))

/-- `tests/programs/array_slice_pad_last.rb` のプログラム全体。 -/
def program : Program := [
  .defn «pad_last»,
  .expr (.assign "a" (.arr [(.int 1), (.int 2), (.int 3), (.int 4), (.int 5)])),
  .expr (.pOut [(.call "pad_last" [(.var "a"), (.int 2)]), (.var "a")]),
  .expr (.assign "b" (.arr [(.int 1), (.int 2), (.int 3), (.int 4)])),
  .expr (.pOut [(.call "pad_last" [(.var "b"), (.int 2)]), (.var "b")]),
  .expr (.assign "e" (.arr [(.int 7), (.int 8)])),
  .expr (.pOut [(.call "pad_last" [(.var "e"), (.int 3)]), (.var "e")]),
  .expr (.assign "d" (.arr [(.int 1), (.int 2), (.int 3)])),
  .expr (.pOut [(.call "pad_last" [(.var "d"), (.int 5)]), (.var "d")]),
  .expr (.assign "f" (.arr [])),
  .expr (.pOut [(.call "pad_last" [(.var "f"), (.int 2)]), (.var "f")]),
  .expr (.assign "g" (.arr [(.int 1), (.int 2), (.int 3), (.int 4), (.int 5), (.int 6), (.int 7)])),
  .expr (.pOut [(.call "pad_last" [(.var "g"), (.int 3)]), (.var "g")])]

end SpinelSem.FromRuby.ArraySlicePadLast

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArraySlicePadLast.Code

open SpinelSem

/-- `def pad_last(xs, k)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `k`）。 -/
def «pad_last» (call : Callee) : RubyM Value := do
  let _ ← assign "c" (← lit 0)
  let _ ← sendBlock call (← var "xs") "each_slice" [← var "k"] (blockM ["s"] ["s"] (do
    let _ ← assign "c" (← binop .add (← var "c") (← lit 1))
    if (← binop .lt (← dispatch call (← var "s") "length" []) (← var "k")).truthy then
      dispatch call (← var "xs") "<<" [← lit 0]
    else
      pure .nil
  ))
  var "c"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «pad_last_eq» (call : Callee) : denote call ArraySlicePadLast.«pad_last».body = «pad_last» call := by
  simp only [ArraySlicePadLast.«pad_last», «pad_last», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ArraySlicePadLast.Code
