-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_slice_full_add.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashSliceFullAdd

open SpinelSem

/-- `def slice_full_add(h, k)` -/
def «slice_full_add» : MethodDef where
  name := "slice_full_add"
  params := ["h", "k"]
  body := (.seq (.assign "r" (.sym "done")) (.seq (.rescue (.sendBlock (.var "h") "each_slice" [(.var "k")] ["s"] ["s"] (.send (.var "h") "[]=" [(.binop .add (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) (.var "k")), (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)])])) [{ classes := ["RuntimeError"], var := none }] [(.assign "r" (.sym "runtime_error"))]) (.var "r")))

/-- `tests/programs/hash_slice_full_add.rb` のプログラム全体。 -/
def program : Program := [
  .defn «slice_full_add»,
  .expr (.assign "h" (.hash [.nil, (.int 0), (.int 5), (.int 1), (.int 7), (.int 2), (.int 0), (.int 3), (.int 0), (.int 4), (.int 0), (.int 5), (.int 0)])),
  .expr (.pOut [(.call "slice_full_add" [(.var "h"), (.int 2)]), (.var "h")]),
  .expr (.send (.var "h") "[]=" [(.int (-1)), (.int 1)]),
  .expr (.pOut [(.var "h")]),
  .expr (.assign "g" (.hash [.nil, (.int 0), (.int 5), (.int 1), (.int 7), (.int 2), (.int 9), (.int 3), (.int 0), (.int 4), (.int 1), (.int 5), (.int 2), (.int 6), (.int 3)])),
  .expr (.pOut [(.call "slice_full_add" [(.var "g"), (.int 3)]), (.var "g")]),
  .expr (.pOut [(.call "slice_full_add" [(.hash [.nil, (.int 0), (.int 1), (.int 1), (.int 2)]), (.int 2)]), (.call "slice_full_add" [(.hash [.nil, (.int 0), (.int 1), (.int 1), (.int 2)]), (.int 3)])]),
  .expr (.assign "e" (.hash [.nil, (.int 0), (.int 4)])),
  .expr (.pOut [(.call "slice_full_add" [(.var "e"), (.int 1)]), (.var "e")])]

end SpinelSem.FromRuby.HashSliceFullAdd

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashSliceFullAdd.Code

open SpinelSem

/-- `def slice_full_add(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «slice_full_add» (call : Callee) : RubyM Value := do
  let _ ← assign "r" (← symLit "done")
  let _ ← rescueM (do
    sendBlock call (← var "h") "each_slice" [← var "k"] (blockM ["s"] ["s"] (do
      dispatch call (← var "h") "[]=" [← binop .add (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) (← var "k"), ← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]]
    ))
  ) [{ classes := ["RuntimeError"], var := none }] [
    (do
      assign "r" (← symLit "runtime_error")
    )]
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «slice_full_add_eq» (call : Callee) : denote call HashSliceFullAdd.«slice_full_add».body = «slice_full_add» call := by
  simp only [HashSliceFullAdd.«slice_full_add», «slice_full_add», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashSliceFullAdd.Code
