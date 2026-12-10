-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_slice_any_break.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashSliceAnyBreak

open SpinelSem

/-- `def slice_any_break_add(h, n, k)` -/
def «slice_any_break_add» : MethodDef where
  name := "slice_any_break_add"
  params := ["h", "n", "k"]
  body := (.seq (.assign "r" (.sendBlock (.send (.var "h") "each_slice" [(.var "n")]) "any?" [] ["s"] ["s"] (.seq (.ite (.binop .lt (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) (.int 0)) (.brk .nil) .nil) (.binop .gt (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) (.var "k"))))) (.seq (.send (.var "h") "[]=" [(.var "k"), (.int 0)]) (.var "r")))

/-- `tests/programs/hash_slice_any_break.rb` のプログラム全体。 -/
def program : Program := [
  .defn «slice_any_break_add»,
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 1), (.int 3), (.int 7)])),
  .expr (.pOut [(.call "slice_any_break_add" [(.var "h"), (.int 2), (.int 6)])]),
  .expr (.pOut [(.send (.var "h") "size" [])]),
  .expr (.pOut [(.call "slice_any_break_add" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int (-1)), (.int 3), (.int 9)]), (.int 1), (.int 6)])]),
  .expr (.pOut [(.call "slice_any_break_add" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 9)]), (.int 2), (.int 6)])]),
  .expr (.pOut [(.call "slice_any_break_add" [(.hash [.nil]), (.int 3), (.int 0)])])]

end SpinelSem.FromRuby.HashSliceAnyBreak

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashSliceAnyBreak.Code

open SpinelSem

/-- `def slice_any_break_add(h, n, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `n`, `k`）。 -/
def «slice_any_break_add» (call : Callee) : RubyM Value := do
  let _ ← assign "r" (← sendBlock call (← dispatch call (← var "h") "each_slice" [← var "n"]) "any?" [] (blockM ["s"] ["s"] (do
    let _ ← if (← binop .lt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .gt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) (← var "k")
  )))
  let _ ← dispatch call (← var "h") "[]=" [← var "k", ← lit 0]
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «slice_any_break_add_eq» (call : Callee) : denote call HashSliceAnyBreak.«slice_any_break_add».body = «slice_any_break_add» call := by
  simp only [HashSliceAnyBreak.«slice_any_break_add», «slice_any_break_add», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashSliceAnyBreak.Code
