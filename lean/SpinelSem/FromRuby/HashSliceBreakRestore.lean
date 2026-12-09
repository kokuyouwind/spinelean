-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_slice_break_restore.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashSliceBreakRestore

open SpinelSem

/-- `def slice_count_then_add(h, n, m, k)` -/
def «slice_count_then_add» : MethodDef where
  name := "slice_count_then_add"
  params := ["h", "n", "m", "k"]
  body := (.seq (.assign "c" (.int 0)) (.seq (.sendBlock (.var "h") "each_slice" [(.var "n")] ["s"] ["s"] (.seq (.ite (.binop .ge (.var "c") (.var "m")) (.brk .nil) .nil) (.assign "c" (.binop .add (.var "c") (.int 1))))) (.seq (.send (.var "h") "[]=" [(.var "k"), (.int 0)]) (.var "c"))))

/-- `def cons_count_then_add(h, n, m, k)` -/
def «cons_count_then_add» : MethodDef where
  name := "cons_count_then_add"
  params := ["h", "n", "m", "k"]
  body := (.seq (.assign "c" (.int 0)) (.seq (.sendBlock (.var "h") "each_cons" [(.var "n")] ["w"] ["w"] (.seq (.ite (.binop .ge (.var "c") (.var "m")) (.brk .nil) .nil) (.assign "c" (.binop .add (.var "c") (.int 1))))) (.seq (.send (.var "h") "[]=" [(.var "k"), (.int 0)]) (.var "c"))))

/-- `tests/programs/hash_slice_break_restore.rb` のプログラム全体。 -/
def program : Program := [
  .defn «slice_count_then_add»,
  .defn «cons_count_then_add»,
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 2), (.int 3), (.int 4), (.int 5), (.int 6)])),
  .expr (.pOut [(.call "slice_count_then_add" [(.var "h"), (.int 2), (.int 1), (.int 7)])]),
  .expr (.pOut [(.send (.var "h") "size" [])]),
  .expr (.pOut [(.call "slice_count_then_add" [(.hash [.nil, (.int 1), (.int 2)]), (.int 1), (.int 5), (.int 3)]), (.call "slice_count_then_add" [(.hash [.nil]), (.int 2), (.int 0), (.int 1)])]),
  .expr (.assign "g" (.hash [.nil, (.int 1), (.int 2), (.int 3), (.int 4), (.int 5), (.int 6), (.int 7), (.int 8)])),
  .expr (.pOut [(.call "cons_count_then_add" [(.var "g"), (.int 2), (.int 2), (.int 9)])]),
  .expr (.pOut [(.send (.var "g") "size" [])]),
  .expr (.pOut [(.call "cons_count_then_add" [(.hash [.nil, (.int 1), (.int 2)]), (.int 2), (.int 1), (.int 3)]), (.call "cons_count_then_add" [(.hash [.nil, (.int 1), (.int 2), (.int 3), (.int 4)]), (.int 1), (.int 0), (.int 5)])])]

end SpinelSem.FromRuby.HashSliceBreakRestore

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashSliceBreakRestore.Code

open SpinelSem

/-- `def slice_count_then_add(h, n, m, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `n`, `m`, `k`）。 -/
def «slice_count_then_add» (call : Callee) : RubyM Value := do
  let _ ← assign "c" (← lit 0)
  let _ ← sendBlock call (← var "h") "each_slice" [← var "n"] (blockM ["s"] ["s"] (do
    let _ ← if (← binop .ge (← var "c") (← var "m")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    assign "c" (← binop .add (← var "c") (← lit 1))
  ))
  let _ ← dispatch call (← var "h") "[]=" [← var "k", ← lit 0]
  var "c"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «slice_count_then_add_eq» (call : Callee) : denote call HashSliceBreakRestore.«slice_count_then_add».body = «slice_count_then_add» call := by
  simp only [HashSliceBreakRestore.«slice_count_then_add», «slice_count_then_add», denote_unfold] <;> rfl

/-- `def cons_count_then_add(h, n, m, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `n`, `m`, `k`）。 -/
def «cons_count_then_add» (call : Callee) : RubyM Value := do
  let _ ← assign "c" (← lit 0)
  let _ ← sendBlock call (← var "h") "each_cons" [← var "n"] (blockM ["w"] ["w"] (do
    let _ ← if (← binop .ge (← var "c") (← var "m")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    assign "c" (← binop .add (← var "c") (← lit 1))
  ))
  let _ ← dispatch call (← var "h") "[]=" [← var "k", ← lit 0]
  var "c"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «cons_count_then_add_eq» (call : Callee) : denote call HashSliceBreakRestore.«cons_count_then_add».body = «cons_count_then_add» call := by
  simp only [HashSliceBreakRestore.«cons_count_then_add», «cons_count_then_add», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashSliceBreakRestore.Code
