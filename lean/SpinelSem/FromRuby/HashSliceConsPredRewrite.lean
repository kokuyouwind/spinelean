-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_slice_cons_pred_rewrite.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashSliceConsPredRewrite

open SpinelSem

/-- `def cycle_count(h, k)` -/
def «cycle_count» : MethodDef where
  name := "cycle_count"
  params := ["h", "k"]
  body := (.sendBlock (.send (.var "h") "each_cons" [(.var "k")]) "count" [] ["w"] ["w", "x"] (.seq (.assign "x" (.binop .add (.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 0)]) (.var "k"))) (.seq (.ite (.send (.var "h") "key?" [(.var "x")]) (.send (.var "h") "[]=" [(.var "x"), (.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 1)])]) .nil) (.binop .gt (.send (.send (.var "w") "[]" [(.binop .sub (.var "k") (.int 1))]) "[]" [(.int 1)]) (.int 0)))))

/-- `def cycle_all(h, k, t)` -/
def «cycle_all» : MethodDef where
  name := "cycle_all"
  params := ["h", "k", "t"]
  body := (.sendBlock (.send (.var "h") "each_cons" [(.var "k")]) "all?" [] ["w"] ["w", "x"] (.seq (.assign "x" (.binop .add (.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 0)]) (.var "k"))) (.seq (.ite (.send (.var "h") "key?" [(.var "x")]) (.send (.var "h") "[]=" [(.var "x"), (.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 1)])]) .nil) (.binop .le (.send (.send (.var "w") "[]" [(.binop .sub (.var "k") (.int 1))]) "[]" [(.int 1)]) (.var "t")))))

/-- `def carry_count(h, k)` -/
def «carry_count» : MethodDef where
  name := "carry_count"
  params := ["h", "k"]
  body := (.sendBlock (.send (.var "h") "each_slice" [(.var "k")]) "count" [] ["s"] ["s", "x"] (.seq (.assign "x" (.binop .add (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) (.var "k"))) (.seq (.ite (.send (.var "h") "key?" [(.var "x")]) (.send (.var "h") "[]=" [(.var "x"), (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)])]) .nil) (.binop .gt (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) (.int 0)))))

/-- `tests/programs/hash_slice_cons_pred_rewrite.rb` のプログラム全体。 -/
def program : Program := [
  .defn «cycle_count»,
  .defn «cycle_all»,
  .defn «carry_count»,
  .expr (.assign "h" (.hash [.nil, (.int 0), (.int 5), (.int 1), (.int (-7)), (.int 2), (.int 0), (.int 3), (.int 0), (.int 4), (.int 0)])),
  .expr (.pOut [(.call "cycle_count" [(.var "h"), (.int 2)])]),
  .expr (.pOut [(.var "h")]),
  .expr (.pOut [(.call "cycle_count" [(.hash [.nil, (.int 0), (.int 1), (.int 1), (.int 2), (.int 2), (.int (-3)), (.int 3), (.int (-4)), (.int 4), (.int 5), (.int 5), (.int (-6))]), (.int 3)])]),
  .expr (.pOut [(.call "cycle_count" [(.hash [.nil, (.int 0), (.int 1)]), (.int 2)])]),
  .expr (.pOut [(.call "cycle_all" [(.hash [.nil, (.int 0), (.int 1), (.int 1), (.int 2), (.int 2), (.int 9), (.int 3), (.int 9)]), (.int 2), (.int 2)])]),
  .expr (.pOut [(.call "cycle_all" [(.hash [.nil, (.int 0), (.int 1), (.int 1), (.int 3), (.int 2), (.int 0), (.int 3), (.int 0)]), (.int 2), (.int 2)])]),
  .expr (.assign "h" (.hash [.nil, (.int 0), (.int 4), (.int 1), (.int 3), (.int 2), (.int 0), (.int 3), (.int 9), (.int 4), (.int 0)])),
  .expr (.pOut [(.call "carry_count" [(.var "h"), (.int 2)])]),
  .expr (.pOut [(.var "h")]),
  .expr (.pOut [(.call "carry_count" [(.hash [.nil, (.int 0), (.int (-1)), (.int 1), (.int 3), (.int 2), (.int 5), (.int 3), (.int 7), (.int 4), (.int 2)]), (.int 2)])]),
  .expr (.pOut [(.call "carry_count" [(.hash [.nil, (.int 0), (.int 1), (.int 1), (.int 3), (.int 2), (.int (-5)), (.int 3), (.int 7), (.int 4), (.int (-2)), (.int 5), (.int 1), (.int 6), (.int (-1))]), (.int 3)])])]

end SpinelSem.FromRuby.HashSliceConsPredRewrite

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashSliceConsPredRewrite.Code

open SpinelSem

/-- `def cycle_count(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «cycle_count» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "h") "each_cons" [← var "k"]) "count" [] (blockM ["w"] ["w", "x"] (do
    let _ ← assign "x" (← binop .add (← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "[]" [← lit 0]) (← var "k"))
    let _ ← if (← dispatch call (← var "h") "key?" [← var "x"]).truthy then (do
        dispatch call (← var "h") "[]=" [← var "x", ← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "[]" [← lit 1]]
      ) else (do
        pure .nil
      )
    binop .gt (← dispatch call (← dispatch call (← var "w") "[]" [← binop .sub (← var "k") (← lit 1)]) "[]" [← lit 1]) (← lit 0)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «cycle_count_eq» (call : Callee) : denote call HashSliceConsPredRewrite.«cycle_count».body = «cycle_count» call := by
  simp only [HashSliceConsPredRewrite.«cycle_count», «cycle_count», denote_unfold] <;> rfl

/-- `def cycle_all(h, k, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `t`）。 -/
def «cycle_all» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "h") "each_cons" [← var "k"]) "all?" [] (blockM ["w"] ["w", "x"] (do
    let _ ← assign "x" (← binop .add (← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "[]" [← lit 0]) (← var "k"))
    let _ ← if (← dispatch call (← var "h") "key?" [← var "x"]).truthy then (do
        dispatch call (← var "h") "[]=" [← var "x", ← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "[]" [← lit 1]]
      ) else (do
        pure .nil
      )
    binop .le (← dispatch call (← dispatch call (← var "w") "[]" [← binop .sub (← var "k") (← lit 1)]) "[]" [← lit 1]) (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «cycle_all_eq» (call : Callee) : denote call HashSliceConsPredRewrite.«cycle_all».body = «cycle_all» call := by
  simp only [HashSliceConsPredRewrite.«cycle_all», «cycle_all», denote_unfold] <;> rfl

/-- `def carry_count(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «carry_count» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "h") "each_slice" [← var "k"]) "count" [] (blockM ["s"] ["s", "x"] (do
    let _ ← assign "x" (← binop .add (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) (← var "k"))
    let _ ← if (← dispatch call (← var "h") "key?" [← var "x"]).truthy then (do
        dispatch call (← var "h") "[]=" [← var "x", ← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]]
      ) else (do
        pure .nil
      )
    binop .gt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) (← lit 0)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «carry_count_eq» (call : Callee) : denote call HashSliceConsPredRewrite.«carry_count».body = «carry_count» call := by
  simp only [HashSliceConsPredRewrite.«carry_count», «carry_count», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashSliceConsPredRewrite.Code
