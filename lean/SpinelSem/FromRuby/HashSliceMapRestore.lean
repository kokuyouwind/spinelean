-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_slice_map_restore.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashSliceMapRestore

open SpinelSem

/-- `def slice_map_raise_add(h, n, k)` -/
def «slice_map_raise_add» : MethodDef where
  name := "slice_map_raise_add"
  params := ["h", "n", "k"]
  body := (.seq (.assign "r" .nil) (.seq (.rescue (.assign "r" (.sendBlock (.send (.var "h") "each_slice" [(.var "n")]) "map" [] ["s"] ["s"] (.seq (.ite (.binop .gt (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) (.var "k")) (.raiseC "IndexError" (.str "IndexError")) .nil) (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)])))) [{ classes := ["IndexError"], var := none }] [.nil]) (.seq (.send (.var "h") "[]=" [(.var "k"), (.int 0)]) (.var "r"))))

/-- `def cons_map_break_add(h, n, k)` -/
def «cons_map_break_add» : MethodDef where
  name := "cons_map_break_add"
  params := ["h", "n", "k"]
  body := (.seq (.assign "r" (.sendBlock (.send (.var "h") "each_cons" [(.var "n")]) "map" [] ["w"] ["w"] (.seq (.ite (.binop .gt (.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 1)]) (.var "k")) (.brk .nil) .nil) (.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 0)])))) (.seq (.send (.var "h") "[]=" [(.var "k"), (.int 0)]) (.var "r")))

/-- `tests/programs/hash_slice_map_restore.rb` のプログラム全体。 -/
def program : Program := [
  .defn «slice_map_raise_add»,
  .defn «cons_map_break_add»,
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 1), (.int 3), (.int 7)])),
  .expr (.pOut [(.call "slice_map_raise_add" [(.var "h"), (.int 2), (.int 6)])]),
  .expr (.pOut [(.send (.var "h") "size" [])]),
  .expr (.pOut [(.call "slice_map_raise_add" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 9), (.int 3), (.int (-1))]), (.int 2), (.int 6)])]),
  .expr (.pOut [(.call "slice_map_raise_add" [(.hash [.nil]), (.int 3), (.int 0)])]),
  .expr (.assign "g" (.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 1), (.int 3), (.int 7), (.int 4), (.int 2)])),
  .expr (.pOut [(.call "cons_map_break_add" [(.var "g"), (.int 2), (.int 6)])]),
  .expr (.pOut [(.send (.var "g") "size" [])]),
  .expr (.pOut [(.call "cons_map_break_add" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int (-1)), (.int 3), (.int 9)]), (.int 2), (.int 6)])]),
  .expr (.pOut [(.call "cons_map_break_add" [(.hash [.nil, (.int 1), (.int 5)]), (.int 2), (.int 0)])])]

end SpinelSem.FromRuby.HashSliceMapRestore

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashSliceMapRestore.Code

open SpinelSem

/-- `def slice_map_raise_add(h, n, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `n`, `k`）。 -/
def «slice_map_raise_add» (call : Callee) : RubyM Value := do
  let _ ← assign "r" .nil
  let _ ← rescueM (do
    assign "r" (← sendBlock call (← dispatch call (← var "h") "each_slice" [← var "n"]) "map" [] (blockM ["s"] ["s"] (do
      let _ ← if (← binop .gt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) (← var "k")).truthy then (do
          raiseCM "IndexError" (← strLit "IndexError")
        ) else (do
          pure .nil
        )
      dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]
    )))
  ) [{ classes := ["IndexError"], var := none }] [
    (do
      pure .nil
    )]
  let _ ← dispatch call (← var "h") "[]=" [← var "k", ← lit 0]
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «slice_map_raise_add_eq» (call : Callee) : denote call HashSliceMapRestore.«slice_map_raise_add».body = «slice_map_raise_add» call := by
  simp only [HashSliceMapRestore.«slice_map_raise_add», «slice_map_raise_add», denote_unfold] <;> rfl

/-- `def cons_map_break_add(h, n, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `n`, `k`）。 -/
def «cons_map_break_add» (call : Callee) : RubyM Value := do
  let _ ← assign "r" (← sendBlock call (← dispatch call (← var "h") "each_cons" [← var "n"]) "map" [] (blockM ["w"] ["w"] (do
    let _ ← if (← binop .gt (← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "[]" [← lit 1]) (← var "k")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "[]" [← lit 0]
  )))
  let _ ← dispatch call (← var "h") "[]=" [← var "k", ← lit 0]
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «cons_map_break_add_eq» (call : Callee) : denote call HashSliceMapRestore.«cons_map_break_add».body = «cons_map_break_add» call := by
  simp only [HashSliceMapRestore.«cons_map_break_add», «cons_map_break_add», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashSliceMapRestore.Code
