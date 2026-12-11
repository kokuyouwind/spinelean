-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_wi_rewrite.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashWiRewrite

open SpinelSem

/-- `def cycle_wi_count(h, k, o)` -/
def «cycle_wi_count» : MethodDef where
  name := "cycle_wi_count"
  params := ["h", "k", "o"]
  body := (.sendBlock (.send (.send (.var "h") "each_cons" [(.var "k")]) "with_index" [(.var "o")]) "count" [] ["w", "i"] ["w", "i", "x"] (.seq (.assign "x" (.binop .add (.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 0)]) (.var "k"))) (.seq (.ite (.send (.var "h") "key?" [(.var "x")]) (.send (.var "h") "[]=" [(.var "x"), (.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 1)])]) .nil) (.binop .gt (.send (.send (.var "w") "[]" [(.binop .sub (.var "k") (.int 1))]) "[]" [(.int 1)]) (.var "i")))))

/-- `def cycle_wi_find_index(h, k, o)` -/
def «cycle_wi_find_index» : MethodDef where
  name := "cycle_wi_find_index"
  params := ["h", "k", "o"]
  body := (.sendBlock (.send (.send (.var "h") "each_cons" [(.var "k")]) "with_index" [(.var "o")]) "find_index" [] ["w", "i"] ["w", "i", "x"] (.seq (.assign "x" (.binop .add (.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 0)]) (.var "k"))) (.seq (.ite (.send (.var "h") "key?" [(.var "x")]) (.send (.var "h") "[]=" [(.var "x"), (.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 1)])]) .nil) (.binop .gt (.send (.send (.var "w") "[]" [(.binop .sub (.var "k") (.int 1))]) "[]" [(.int 1)]) (.var "i")))))

/-- `def carry_wi_any(h, k)` -/
def «carry_wi_any» : MethodDef where
  name := "carry_wi_any"
  params := ["h", "k"]
  body := (.sendBlock (.send (.send (.var "h") "each_slice" [(.var "k")]) "with_index" [(.int 1)]) "any?" [] ["s", "i"] ["s", "i", "x"] (.seq (.assign "x" (.binop .add (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) (.var "k"))) (.seq (.ite (.send (.var "h") "key?" [(.var "x")]) (.send (.var "h") "[]=" [(.var "x"), (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)])]) .nil) (.binop .lt (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) (.var "i")))))

/-- `tests/programs/hash_wi_rewrite.rb` のプログラム全体。 -/
def program : Program := [
  .defn «cycle_wi_count»,
  .defn «cycle_wi_find_index»,
  .defn «carry_wi_any»,
  .expr (.assign "h" (.hash [.nil, (.int 0), (.int 5), (.int 1), (.int (-7)), (.int 2), (.int 0), (.int 3), (.int 0), (.int 4), (.int 0)])),
  .expr (.pOut [(.call "cycle_wi_count" [(.var "h"), (.int 2), (.int 0)])]),
  .expr (.pOut [(.var "h")]),
  .expr (.pOut [(.call "cycle_wi_count" [(.hash [.nil, (.int 0), (.int 1), (.int 1), (.int 2), (.int 2), (.int (-3)), (.int 3), (.int (-4)), (.int 4), (.int 5), (.int 5), (.int (-6))]), (.int 3), (.int (-1))])]),
  .expr (.pOut [(.call "cycle_wi_count" [(.hash [.nil, (.int 0), (.int 1)]), (.int 2), (.int 0)])]),
  .expr (.assign "h" (.hash [.nil, (.int 0), (.int (-5)), (.int 1), (.int (-9)), (.int 2), (.int 9), (.int 3), (.int 9), (.int 4), (.int 9)])),
  .expr (.pOut [(.call "cycle_wi_find_index" [(.var "h"), (.int 2), (.int (-3))])]),
  .expr (.pOut [(.var "h")]),
  .expr (.pOut [(.call "cycle_wi_find_index" [(.hash [.nil, (.int 0), (.int 4), (.int 1), (.int 1), (.int 2), (.int 9), (.int 3), (.int 9)]), (.int 2), (.int 1)])]),
  .expr (.pOut [(.call "cycle_wi_find_index" [(.hash [.nil, (.int 0), (.int 5), (.int 1), (.int (-2)), (.int 2), (.int (-3)), (.int 3), (.int 0), (.int 4), (.int 0), (.int 5), (.int 0)]), (.int 3), (.int 0)])]),
  .expr (.assign "h" (.hash [.nil, (.int 0), (.int 1), (.int 1), (.int 3), (.int 2), (.int 0), (.int 3), (.int 9), (.int 4), (.int 0), (.int 5), (.int 7)])),
  .expr (.pOut [(.call "carry_wi_any" [(.var "h"), (.int 2)])]),
  .expr (.pOut [(.var "h")]),
  .expr (.pOut [(.call "carry_wi_any" [(.hash [.nil, (.int 0), (.int 5), (.int 1), (.int 0), (.int 2), (.int (-5)), (.int 3), (.int 0), (.int 4), (.int (-2)), (.int 5), (.int 0)]), (.int 2)])]),
  .expr (.pOut [(.call "carry_wi_any" [(.hash [.nil, (.int 0), (.int (-1))]), (.int 3)])])]

end SpinelSem.FromRuby.HashWiRewrite

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashWiRewrite.Code

open SpinelSem

/-- `def cycle_wi_count(h, k, o)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `o`）。 -/
def «cycle_wi_count» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "h") "each_cons" [← var "k"]) "with_index" [← var "o"]) "count" [] (blockM ["w", "i"] ["w", "i", "x"] (do
    let _ ← assign "x" (← binop .add (← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "[]" [← lit 0]) (← var "k"))
    let _ ← if (← dispatch call (← var "h") "key?" [← var "x"]).truthy then (do
        dispatch call (← var "h") "[]=" [← var "x", ← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "[]" [← lit 1]]
      ) else (do
        pure .nil
      )
    binop .gt (← dispatch call (← dispatch call (← var "w") "[]" [← binop .sub (← var "k") (← lit 1)]) "[]" [← lit 1]) (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «cycle_wi_count_eq» (call : Callee) : denote call HashWiRewrite.«cycle_wi_count».body = «cycle_wi_count» call := by
  simp only [HashWiRewrite.«cycle_wi_count», «cycle_wi_count», denote_unfold] <;> rfl

/-- `def cycle_wi_find_index(h, k, o)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `o`）。 -/
def «cycle_wi_find_index» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "h") "each_cons" [← var "k"]) "with_index" [← var "o"]) "find_index" [] (blockM ["w", "i"] ["w", "i", "x"] (do
    let _ ← assign "x" (← binop .add (← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "[]" [← lit 0]) (← var "k"))
    let _ ← if (← dispatch call (← var "h") "key?" [← var "x"]).truthy then (do
        dispatch call (← var "h") "[]=" [← var "x", ← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "[]" [← lit 1]]
      ) else (do
        pure .nil
      )
    binop .gt (← dispatch call (← dispatch call (← var "w") "[]" [← binop .sub (← var "k") (← lit 1)]) "[]" [← lit 1]) (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «cycle_wi_find_index_eq» (call : Callee) : denote call HashWiRewrite.«cycle_wi_find_index».body = «cycle_wi_find_index» call := by
  simp only [HashWiRewrite.«cycle_wi_find_index», «cycle_wi_find_index», denote_unfold] <;> rfl

/-- `def carry_wi_any(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «carry_wi_any» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "h") "each_slice" [← var "k"]) "with_index" [← lit 1]) "any?" [] (blockM ["s", "i"] ["s", "i", "x"] (do
    let _ ← assign "x" (← binop .add (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) (← var "k"))
    let _ ← if (← dispatch call (← var "h") "key?" [← var "x"]).truthy then (do
        dispatch call (← var "h") "[]=" [← var "x", ← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]]
      ) else (do
        pure .nil
      )
    binop .lt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «carry_wi_any_eq» (call : Callee) : denote call HashWiRewrite.«carry_wi_any».body = «carry_wi_any» call := by
  simp only [HashWiRewrite.«carry_wi_any», «carry_wi_any», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashWiRewrite.Code
