-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_slice_cons_find_rewrite.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashSliceConsFindRewrite

open SpinelSem

/-- `def cycle_find(h, k, t)` -/
def «cycle_find» : MethodDef where
  name := "cycle_find"
  params := ["h", "k", "t"]
  body := (.sendBlock (.send (.var "h") "each_cons" [(.var "k")]) "find" [] ["w"] ["w", "x"] (.seq (.assign "x" (.binop .add (.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 0)]) (.var "k"))) (.seq (.ite (.send (.var "h") "key?" [(.var "x")]) (.send (.var "h") "[]=" [(.var "x"), (.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 1)])]) .nil) (.binop .gt (.send (.send (.var "w") "[]" [(.binop .sub (.var "k") (.int 1))]) "[]" [(.int 1)]) (.var "t")))))

/-- `def cycle_find_index(h, k, t)` -/
def «cycle_find_index» : MethodDef where
  name := "cycle_find_index"
  params := ["h", "k", "t"]
  body := (.sendBlock (.send (.var "h") "each_cons" [(.var "k")]) "find_index" [] ["w"] ["w", "x"] (.seq (.assign "x" (.binop .add (.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 0)]) (.var "k"))) (.seq (.ite (.send (.var "h") "key?" [(.var "x")]) (.send (.var "h") "[]=" [(.var "x"), (.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 1)])]) .nil) (.binop .gt (.send (.send (.var "w") "[]" [(.binop .sub (.var "k") (.int 1))]) "[]" [(.int 1)]) (.var "t")))))

/-- `def carry_find(h, k, t)` -/
def «carry_find» : MethodDef where
  name := "carry_find"
  params := ["h", "k", "t"]
  body := (.sendBlock (.send (.var "h") "each_slice" [(.var "k")]) "find" [] ["s"] ["s", "x"] (.seq (.assign "x" (.binop .add (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) (.var "k"))) (.seq (.ite (.send (.var "h") "key?" [(.var "x")]) (.send (.var "h") "[]=" [(.var "x"), (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)])]) .nil) (.binop .gt (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) (.var "t")))))

/-- `tests/programs/hash_slice_cons_find_rewrite.rb` のプログラム全体。 -/
def program : Program := [
  .defn «cycle_find»,
  .defn «cycle_find_index»,
  .defn «carry_find»,
  .expr (.assign "h" (.hash [.nil, (.int 0), (.int 5), (.int 1), (.int (-7)), (.int 2), (.int 0), (.int 3), (.int 0), (.int 4), (.int 0)])),
  .expr (.pOut [(.call "cycle_find" [(.var "h"), (.int 2), (.int 0)])]),
  .expr (.pOut [(.var "h")]),
  .expr (.pOut [(.call "cycle_find" [(.hash [.nil, (.int 0), (.int 1), (.int 1), (.int 2), (.int 2), (.int (-3)), (.int 3), (.int (-4)), (.int 4), (.int 5), (.int 5), (.int (-6))]), (.int 3), (.int 1)])]),
  .expr (.pOut [(.call "cycle_find" [(.hash [.nil, (.int 0), (.int 1), (.int 1), (.int 2), (.int 2), (.int 9), (.int 3), (.int 9)]), (.int 2), (.int 5)])]),
  .expr (.pOut [(.call "cycle_find" [(.hash [.nil, (.int 0), (.int 1)]), (.int 2), (.int 0)])]),
  .expr (.assign "h" (.hash [.nil, (.int 0), (.int (-2)), (.int 1), (.int 3), (.int 2), (.int 0), (.int 3), (.int 0), (.int 4), (.int 0), (.int 5), (.int 0)])),
  .expr (.pOut [(.call "cycle_find_index" [(.var "h"), (.int 3), (.int 2)])]),
  .expr (.pOut [(.var "h")]),
  .expr (.pOut [(.call "cycle_find_index" [(.hash [.nil, (.int 0), (.int 4), (.int 1), (.int 3), (.int 2), (.int 9), (.int 3), (.int 9)]), (.int 2), (.int 5)])]),
  .expr (.pOut [(.call "cycle_find_index" [(.hash [.nil, (.int 0), (.int 1), (.int 1), (.int 1), (.int 2), (.int 8)]), (.int 2), (.int 0)])]),
  .expr (.assign "h" (.hash [.nil, (.int 0), (.int 4), (.int 1), (.int 3), (.int 2), (.int 0), (.int 3), (.int 9), (.int 4), (.int 0)])),
  .expr (.pOut [(.call "carry_find" [(.var "h"), (.int 2), (.int 3)])]),
  .expr (.pOut [(.var "h")]),
  .expr (.pOut [(.call "carry_find" [(.hash [.nil, (.int 0), (.int (-1)), (.int 1), (.int 3), (.int 2), (.int 5), (.int 3), (.int 7), (.int 4), (.int 2)]), (.int 2), (.int 0)])])]

end SpinelSem.FromRuby.HashSliceConsFindRewrite

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashSliceConsFindRewrite.Code

open SpinelSem

/-- `def cycle_find(h, k, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `t`）。 -/
def «cycle_find» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "h") "each_cons" [← var "k"]) "find" [] (blockM ["w"] ["w", "x"] (do
    let _ ← assign "x" (← binop .add (← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "[]" [← lit 0]) (← var "k"))
    let _ ← if (← dispatch call (← var "h") "key?" [← var "x"]).truthy then (do
        dispatch call (← var "h") "[]=" [← var "x", ← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "[]" [← lit 1]]
      ) else (do
        pure .nil
      )
    binop .gt (← dispatch call (← dispatch call (← var "w") "[]" [← binop .sub (← var "k") (← lit 1)]) "[]" [← lit 1]) (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «cycle_find_eq» (call : Callee) : denote call HashSliceConsFindRewrite.«cycle_find».body = «cycle_find» call := by
  simp only [HashSliceConsFindRewrite.«cycle_find», «cycle_find», denote_unfold] <;> rfl

/-- `def cycle_find_index(h, k, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `t`）。 -/
def «cycle_find_index» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "h") "each_cons" [← var "k"]) "find_index" [] (blockM ["w"] ["w", "x"] (do
    let _ ← assign "x" (← binop .add (← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "[]" [← lit 0]) (← var "k"))
    let _ ← if (← dispatch call (← var "h") "key?" [← var "x"]).truthy then (do
        dispatch call (← var "h") "[]=" [← var "x", ← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "[]" [← lit 1]]
      ) else (do
        pure .nil
      )
    binop .gt (← dispatch call (← dispatch call (← var "w") "[]" [← binop .sub (← var "k") (← lit 1)]) "[]" [← lit 1]) (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «cycle_find_index_eq» (call : Callee) : denote call HashSliceConsFindRewrite.«cycle_find_index».body = «cycle_find_index» call := by
  simp only [HashSliceConsFindRewrite.«cycle_find_index», «cycle_find_index», denote_unfold] <;> rfl

/-- `def carry_find(h, k, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `t`）。 -/
def «carry_find» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "h") "each_slice" [← var "k"]) "find" [] (blockM ["s"] ["s", "x"] (do
    let _ ← assign "x" (← binop .add (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) (← var "k"))
    let _ ← if (← dispatch call (← var "h") "key?" [← var "x"]).truthy then (do
        dispatch call (← var "h") "[]=" [← var "x", ← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]]
      ) else (do
        pure .nil
      )
    binop .gt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «carry_find_eq» (call : Callee) : denote call HashSliceConsFindRewrite.«carry_find».body = «carry_find» call := by
  simp only [HashSliceConsFindRewrite.«carry_find», «carry_find», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashSliceConsFindRewrite.Code
