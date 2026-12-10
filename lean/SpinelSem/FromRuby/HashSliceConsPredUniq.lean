-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_slice_cons_pred_uniq.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashSliceConsPredUniq

open SpinelSem

/-- `def slice_any_raise_add(h, n, k)` -/
def «slice_any_raise_add» : MethodDef where
  name := "slice_any_raise_add"
  params := ["h", "n", "k"]
  body := (.seq (.assign "found" .nil) (.seq (.rescue (.assign "found" (.sendBlock (.send (.var "h") "each_slice" [(.var "n")]) "any?" [] ["s"] ["s"] (.seq (.ite (.binop .lt (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) (.int 0)) (.raiseC "IndexError" (.str "IndexError")) .nil) (.binop .gt (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) (.var "k"))))) [{ classes := ["IndexError"], var := none }] [.nil]) (.seq (.send (.var "h") "[]=" [(.var "k"), (.int 0)]) (.var "found"))))

/-- `def cons_uniq_break_add(h, n, k)` -/
def «cons_uniq_break_add» : MethodDef where
  name := "cons_uniq_break_add"
  params := ["h", "n", "k"]
  body := (.seq (.assign "r" (.sendBlock (.send (.var "h") "each_cons" [(.var "n")]) "uniq" [] ["w"] ["w"] (.seq (.ite (.binop .lt (.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 1)]) (.int 0)) (.brk .nil) .nil) (.binop .gt (.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 0)]) (.var "k"))))) (.seq (.send (.var "h") "[]=" [(.var "k"), (.int 0)]) (.var "r")))

/-- `tests/programs/hash_slice_cons_pred_uniq.rb` のプログラム全体。 -/
def program : Program := [
  .defn «slice_any_raise_add»,
  .defn «cons_uniq_break_add»,
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 1), (.int 3), (.int 7)])),
  .expr (.pOut [(.call "slice_any_raise_add" [(.var "h"), (.int 2), (.int 6)])]),
  .expr (.pOut [(.send (.var "h") "size" [])]),
  .expr (.pOut [(.call "slice_any_raise_add" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int (-1)), (.int 3), (.int 9)]), (.int 1), (.int 6)])]),
  .expr (.pOut [(.call "slice_any_raise_add" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 9)]), (.int 2), (.int 6)])]),
  .expr (.pOut [(.call "slice_any_raise_add" [(.hash [.nil]), (.int 3), (.int 0)])]),
  .expr (.assign "g" (.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 1), (.int 3), (.int 7), (.int 4), (.int 2)])),
  .expr (.pOut [(.call "cons_uniq_break_add" [(.var "g"), (.int 2), (.int 1)])]),
  .expr (.pOut [(.send (.var "g") "size" [])]),
  .expr (.pOut [(.call "cons_uniq_break_add" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int (-1)), (.int 3), (.int 9)]), (.int 2), (.int 6)])]),
  .expr (.pOut [(.call "cons_uniq_break_add" [(.hash [.nil, (.int 1), (.int 5)]), (.int 2), (.int 0)])])]

end SpinelSem.FromRuby.HashSliceConsPredUniq

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashSliceConsPredUniq.Code

open SpinelSem

/-- `def slice_any_raise_add(h, n, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `n`, `k`）。 -/
def «slice_any_raise_add» (call : Callee) : RubyM Value := do
  let _ ← assign "found" .nil
  let _ ← rescueM (do
    assign "found" (← sendBlock call (← dispatch call (← var "h") "each_slice" [← var "n"]) "any?" [] (blockM ["s"] ["s"] (do
      let _ ← if (← binop .lt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) (← lit 0)).truthy then (do
          raiseCM "IndexError" (← strLit "IndexError")
        ) else (do
          pure .nil
        )
      binop .gt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) (← var "k")
    )))
  ) [{ classes := ["IndexError"], var := none }] [
    (do
      pure .nil
    )]
  let _ ← dispatch call (← var "h") "[]=" [← var "k", ← lit 0]
  var "found"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «slice_any_raise_add_eq» (call : Callee) : denote call HashSliceConsPredUniq.«slice_any_raise_add».body = «slice_any_raise_add» call := by
  simp only [HashSliceConsPredUniq.«slice_any_raise_add», «slice_any_raise_add», denote_unfold] <;> rfl

/-- `def cons_uniq_break_add(h, n, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `n`, `k`）。 -/
def «cons_uniq_break_add» (call : Callee) : RubyM Value := do
  let _ ← assign "r" (← sendBlock call (← dispatch call (← var "h") "each_cons" [← var "n"]) "uniq" [] (blockM ["w"] ["w"] (do
    let _ ← if (← binop .lt (← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "[]" [← lit 1]) (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .gt (← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "[]" [← lit 0]) (← var "k")
  )))
  let _ ← dispatch call (← var "h") "[]=" [← var "k", ← lit 0]
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «cons_uniq_break_add_eq» (call : Callee) : denote call HashSliceConsPredUniq.«cons_uniq_break_add».body = «cons_uniq_break_add» call := by
  simp only [HashSliceConsPredUniq.«cons_uniq_break_add», «cons_uniq_break_add», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashSliceConsPredUniq.Code
