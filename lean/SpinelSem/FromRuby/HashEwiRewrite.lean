-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_ewi_rewrite.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashEwiRewrite

open SpinelSem

/-- `def cycle_ewi_count(h, k)` -/
def «cycle_ewi_count» : MethodDef where
  name := "cycle_ewi_count"
  params := ["h", "k"]
  body := (.sendBlock (.send (.send (.var "h") "each_cons" [(.var "k")]) "each_with_index" []) "count" [] ["w", "i"] ["w", "i", "x"] (.seq (.assign "x" (.binop .add (.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 0)]) (.var "k"))) (.seq (.ite (.send (.var "h") "key?" [(.var "x")]) (.send (.var "h") "[]=" [(.var "x"), (.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 1)])]) .nil) (.binop .gt (.send (.send (.var "w") "[]" [(.binop .sub (.var "k") (.int 1))]) "[]" [(.int 1)]) (.var "i")))))

/-- `def cycle_wi0_find_index(h, k)` -/
def «cycle_wi0_find_index» : MethodDef where
  name := "cycle_wi0_find_index"
  params := ["h", "k"]
  body := (.sendBlock (.send (.send (.var "h") "each_cons" [(.var "k")]) "with_index" []) "find_index" [] ["w", "i"] ["w", "i", "x"] (.seq (.assign "x" (.binop .add (.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 0)]) (.var "k"))) (.seq (.ite (.send (.var "h") "key?" [(.var "x")]) (.send (.var "h") "[]=" [(.var "x"), (.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 1)])]) .nil) (.binop .gt (.send (.send (.var "w") "[]" [(.binop .sub (.var "k") (.int 1))]) "[]" [(.int 1)]) (.var "i")))))

/-- `def cycle_wi0_find(h, k)` -/
def «cycle_wi0_find» : MethodDef where
  name := "cycle_wi0_find"
  params := ["h", "k"]
  body := (.sendBlock (.send (.send (.var "h") "each_cons" [(.var "k")]) "with_index" []) "find" [] ["w", "i"] ["w", "i", "x"] (.seq (.assign "x" (.binop .add (.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 0)]) (.var "k"))) (.seq (.ite (.send (.var "h") "key?" [(.var "x")]) (.send (.var "h") "[]=" [(.var "x"), (.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 1)])]) .nil) (.binop .gt (.send (.send (.var "w") "[]" [(.binop .sub (.var "k") (.int 1))]) "[]" [(.int 1)]) (.var "i")))))

/-- `def carry_ewi_any(h, k)` -/
def «carry_ewi_any» : MethodDef where
  name := "carry_ewi_any"
  params := ["h", "k"]
  body := (.sendBlock (.send (.send (.var "h") "each_slice" [(.var "k")]) "each_with_index" []) "any?" [] ["s", "i"] ["s", "i", "x"] (.seq (.assign "x" (.binop .add (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) (.var "k"))) (.seq (.ite (.send (.var "h") "key?" [(.var "x")]) (.send (.var "h") "[]=" [(.var "x"), (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)])]) .nil) (.binop .lt (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) (.var "i")))))

/-- `tests/programs/hash_ewi_rewrite.rb` のプログラム全体。 -/
def program : Program := [
  .defn «cycle_ewi_count»,
  .defn «cycle_wi0_find_index»,
  .defn «cycle_wi0_find»,
  .defn «carry_ewi_any»,
  .expr (.assign "h" (.hash [.nil, (.int 0), (.int 5), (.int 1), (.int (-7)), (.int 2), (.int 0), (.int 3), (.int 0), (.int 4), (.int 0)])),
  .expr (.pOut [(.call "cycle_ewi_count" [(.var "h"), (.int 2)])]),
  .expr (.pOut [(.var "h")]),
  .expr (.pOut [(.call "cycle_ewi_count" [(.hash [.nil, (.int 0), (.int 1), (.int 1), (.int 2), (.int 2), (.int (-3)), (.int 3), (.int (-4)), (.int 4), (.int 5), (.int 5), (.int (-6))]), (.int 3)])]),
  .expr (.pOut [(.call "cycle_ewi_count" [(.hash [.nil, (.int 0), (.int 1)]), (.int 2)])]),
  .expr (.assign "h" (.hash [.nil, (.int 0), (.int (-5)), (.int 1), (.int (-9)), (.int 2), (.int 9), (.int 3), (.int 9), (.int 4), (.int 9)])),
  .expr (.pOut [(.call "cycle_wi0_find_index" [(.var "h"), (.int 2)])]),
  .expr (.pOut [(.var "h")]),
  .expr (.pOut [(.call "cycle_wi0_find_index" [(.hash [.nil, (.int 0), (.int 4), (.int 1), (.int 1), (.int 2), (.int 9), (.int 3), (.int 9)]), (.int 2)])]),
  .expr (.pOut [(.call "cycle_wi0_find_index" [(.hash [.nil, (.int 0), (.int 5), (.int 1), (.int (-2)), (.int 2), (.int (-3)), (.int 3), (.int 0), (.int 4), (.int 0), (.int 5), (.int 0)]), (.int 3)])]),
  .expr (.assign "h" (.hash [.nil, (.int 0), (.int (-5)), (.int 1), (.int (-9)), (.int 2), (.int 9), (.int 3), (.int 9), (.int 4), (.int 9)])),
  .expr (.pOut [(.call "cycle_wi0_find" [(.var "h"), (.int 2)])]),
  .expr (.pOut [(.var "h")]),
  .expr (.pOut [(.call "cycle_wi0_find" [(.hash [.nil, (.int 0), (.int 4), (.int 1), (.int 1), (.int 2), (.int 9), (.int 3), (.int 9)]), (.int 2)])]),
  .expr (.pOut [(.call "cycle_wi0_find" [(.hash [.nil, (.int 0), (.int 1), (.int 1), (.int 0), (.int 2), (.int 0)]), (.int 2)])]),
  .expr (.assign "h" (.hash [.nil, (.int 0), (.int 1), (.int 1), (.int 3), (.int 2), (.int 0), (.int 3), (.int 9), (.int 4), (.int 0), (.int 5), (.int 7)])),
  .expr (.pOut [(.call "carry_ewi_any" [(.var "h"), (.int 2)])]),
  .expr (.pOut [(.var "h")]),
  .expr (.pOut [(.call "carry_ewi_any" [(.hash [.nil, (.int 0), (.int 5), (.int 1), (.int 0), (.int 2), (.int (-5)), (.int 3), (.int 0), (.int 4), (.int (-2)), (.int 5), (.int 0)]), (.int 2)])]),
  .expr (.pOut [(.call "carry_ewi_any" [(.hash [.nil, (.int 0), (.int (-1))]), (.int 3)])])]

end SpinelSem.FromRuby.HashEwiRewrite

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashEwiRewrite.Code

open SpinelSem

/-- `def cycle_ewi_count(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «cycle_ewi_count» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "h") "each_cons" [← var "k"]) "each_with_index" []) "count" [] (blockM ["w", "i"] ["w", "i", "x"] (do
    let _ ← assign "x" (← binop .add (← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "[]" [← lit 0]) (← var "k"))
    let _ ← if (← dispatch call (← var "h") "key?" [← var "x"]).truthy then (do
        dispatch call (← var "h") "[]=" [← var "x", ← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "[]" [← lit 1]]
      ) else (do
        pure .nil
      )
    binop .gt (← dispatch call (← dispatch call (← var "w") "[]" [← binop .sub (← var "k") (← lit 1)]) "[]" [← lit 1]) (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «cycle_ewi_count_eq» (call : Callee) : denote call HashEwiRewrite.«cycle_ewi_count».body = «cycle_ewi_count» call := by
  simp only [HashEwiRewrite.«cycle_ewi_count», «cycle_ewi_count», denote_unfold] <;> rfl

/-- `def cycle_wi0_find_index(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «cycle_wi0_find_index» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "h") "each_cons" [← var "k"]) "with_index" []) "find_index" [] (blockM ["w", "i"] ["w", "i", "x"] (do
    let _ ← assign "x" (← binop .add (← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "[]" [← lit 0]) (← var "k"))
    let _ ← if (← dispatch call (← var "h") "key?" [← var "x"]).truthy then (do
        dispatch call (← var "h") "[]=" [← var "x", ← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "[]" [← lit 1]]
      ) else (do
        pure .nil
      )
    binop .gt (← dispatch call (← dispatch call (← var "w") "[]" [← binop .sub (← var "k") (← lit 1)]) "[]" [← lit 1]) (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «cycle_wi0_find_index_eq» (call : Callee) : denote call HashEwiRewrite.«cycle_wi0_find_index».body = «cycle_wi0_find_index» call := by
  simp only [HashEwiRewrite.«cycle_wi0_find_index», «cycle_wi0_find_index», denote_unfold] <;> rfl

/-- `def cycle_wi0_find(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «cycle_wi0_find» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "h") "each_cons" [← var "k"]) "with_index" []) "find" [] (blockM ["w", "i"] ["w", "i", "x"] (do
    let _ ← assign "x" (← binop .add (← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "[]" [← lit 0]) (← var "k"))
    let _ ← if (← dispatch call (← var "h") "key?" [← var "x"]).truthy then (do
        dispatch call (← var "h") "[]=" [← var "x", ← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "[]" [← lit 1]]
      ) else (do
        pure .nil
      )
    binop .gt (← dispatch call (← dispatch call (← var "w") "[]" [← binop .sub (← var "k") (← lit 1)]) "[]" [← lit 1]) (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «cycle_wi0_find_eq» (call : Callee) : denote call HashEwiRewrite.«cycle_wi0_find».body = «cycle_wi0_find» call := by
  simp only [HashEwiRewrite.«cycle_wi0_find», «cycle_wi0_find», denote_unfold] <;> rfl

/-- `def carry_ewi_any(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «carry_ewi_any» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "h") "each_slice" [← var "k"]) "each_with_index" []) "any?" [] (blockM ["s", "i"] ["s", "i", "x"] (do
    let _ ← assign "x" (← binop .add (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) (← var "k"))
    let _ ← if (← dispatch call (← var "h") "key?" [← var "x"]).truthy then (do
        dispatch call (← var "h") "[]=" [← var "x", ← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]]
      ) else (do
        pure .nil
      )
    binop .lt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «carry_ewi_any_eq» (call : Callee) : denote call HashEwiRewrite.«carry_ewi_any».body = «carry_ewi_any» call := by
  simp only [HashEwiRewrite.«carry_ewi_any», «carry_ewi_any», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashEwiRewrite.Code
