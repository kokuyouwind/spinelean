-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_slice_wi_rewrite.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashSliceWiRewrite

open SpinelSem

/-- `def carry_wi_all(h, k)` -/
def «carry_wi_all» : MethodDef where
  name := "carry_wi_all"
  params := ["h", "k"]
  body := (.sendBlock (.send (.send (.var "h") "each_slice" [(.var "k")]) "with_index" [(.int 1)]) "all?" [] ["s", "i"] ["s", "i", "x"] (.seq (.assign "x" (.binop .add (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) (.var "k"))) (.seq (.ite (.send (.var "h") "key?" [(.var "x")]) (.send (.var "h") "[]=" [(.var "x"), (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)])]) .nil) (.binop .lt (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) (.var "i")))))

/-- `def carry_wi_none(h, k)` -/
def «carry_wi_none» : MethodDef where
  name := "carry_wi_none"
  params := ["h", "k"]
  body := (.sendBlock (.send (.send (.var "h") "each_slice" [(.var "k")]) "with_index" [(.int 1)]) "none?" [] ["s", "i"] ["s", "i", "x"] (.seq (.assign "x" (.binop .add (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) (.var "k"))) (.seq (.ite (.send (.var "h") "key?" [(.var "x")]) (.send (.var "h") "[]=" [(.var "x"), (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)])]) .nil) (.binop .lt (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) (.var "i")))))

/-- `def carry_wi_find_index(h, k)` -/
def «carry_wi_find_index» : MethodDef where
  name := "carry_wi_find_index"
  params := ["h", "k"]
  body := (.sendBlock (.send (.send (.var "h") "each_slice" [(.var "k")]) "with_index" [(.int 1)]) "find_index" [] ["s", "i"] ["s", "i", "x"] (.seq (.assign "x" (.binop .add (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) (.var "k"))) (.seq (.ite (.send (.var "h") "key?" [(.var "x")]) (.send (.var "h") "[]=" [(.var "x"), (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)])]) .nil) (.binop .lt (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) (.var "i")))))

/-- `def carry_wi_find(h, k)` -/
def «carry_wi_find» : MethodDef where
  name := "carry_wi_find"
  params := ["h", "k"]
  body := (.sendBlock (.send (.send (.var "h") "each_slice" [(.var "k")]) "with_index" [(.int 1)]) "find" [] ["s", "i"] ["s", "i", "x"] (.seq (.assign "x" (.binop .add (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) (.var "k"))) (.seq (.ite (.send (.var "h") "key?" [(.var "x")]) (.send (.var "h") "[]=" [(.var "x"), (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)])]) .nil) (.binop .lt (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) (.var "i")))))

/-- `tests/programs/hash_slice_wi_rewrite.rb` のプログラム全体。 -/
def program : Program := [
  .defn «carry_wi_all»,
  .defn «carry_wi_none»,
  .defn «carry_wi_find_index»,
  .defn «carry_wi_find»,
  .expr (.assign "h" (.hash [.nil, (.int 0), (.int 0), (.int 1), (.int 3), (.int 2), (.int 9), (.int 3), (.int 9), (.int 4), (.int 9)])),
  .expr (.pOut [(.call "carry_wi_all" [(.var "h"), (.int 2)])]),
  .expr (.pOut [(.var "h")]),
  .expr (.pOut [(.call "carry_wi_all" [(.hash [.nil, (.int 0), (.int 2), (.int 1), (.int 0), (.int 2), (.int (-5)), (.int 3), (.int 0), (.int 4), (.int (-2)), (.int 5), (.int 0)]), (.int 2)])]),
  .expr (.pOut [(.call "carry_wi_all" [(.hash [.nil, (.int 0), (.int 7)]), (.int 3)])]),
  .expr (.assign "h" (.hash [.nil, (.int 0), (.int 3), (.int 1), (.int 0), (.int 2), (.int (-9)), (.int 3), (.int 0), (.int 4), (.int (-9)), (.int 5), (.int 0)])),
  .expr (.pOut [(.call "carry_wi_none" [(.var "h"), (.int 2)])]),
  .expr (.pOut [(.var "h")]),
  .expr (.pOut [(.call "carry_wi_none" [(.hash [.nil, (.int 0), (.int 2), (.int 1), (.int 0), (.int 2), (.int 9), (.int 3), (.int 0), (.int 4), (.int 9), (.int 5), (.int 0)]), (.int 2)])]),
  .expr (.pOut [(.call "carry_wi_none" [(.hash [.nil, (.int 0), (.int 1), (.int 1), (.int 2)]), (.int 3)])]),
  .expr (.assign "h" (.hash [.nil, (.int 0), (.int 2), (.int 1), (.int 0), (.int 2), (.int (-9)), (.int 3), (.int 0), (.int 4), (.int (-9)), (.int 5), (.int 0), (.int 6), (.int (-9))])),
  .expr (.pOut [(.call "carry_wi_find_index" [(.var "h"), (.int 2)])]),
  .expr (.pOut [(.var "h")]),
  .expr (.pOut [(.call "carry_wi_find_index" [(.hash [.nil, (.int 0), (.int 5), (.int 1), (.int 0), (.int 2), (.int (-9)), (.int 3), (.int 0)]), (.int 2)])]),
  .expr (.pOut [(.call "carry_wi_find_index" [(.hash [.nil, (.int 0), (.int (-3)), (.int 1), (.int 1)]), (.int 1)])]),
  .expr (.assign "h" (.hash [.nil, (.int 0), (.int 1), (.int 1), (.int 4), (.int 2), (.int (-9)), (.int 3), (.int 6), (.int 4), (.int 9)])),
  .expr (.pOut [(.call "carry_wi_find" [(.var "h"), (.int 2)])]),
  .expr (.pOut [(.var "h")]),
  .expr (.pOut [(.call "carry_wi_find" [(.hash [.nil, (.int 0), (.int 3), (.int 1), (.int 0), (.int 2), (.int (-9))]), (.int 2)])]),
  .expr (.pOut [(.call "carry_wi_find" [(.hash [.nil, (.int 0), (.int 0), (.int 1), (.int 8), (.int 2), (.int 1)]), (.int 3)])])]

end SpinelSem.FromRuby.HashSliceWiRewrite

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashSliceWiRewrite.Code

open SpinelSem

/-- `def carry_wi_all(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «carry_wi_all» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "h") "each_slice" [← var "k"]) "with_index" [← lit 1]) "all?" [] (blockM ["s", "i"] ["s", "i", "x"] (do
    let _ ← assign "x" (← binop .add (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) (← var "k"))
    let _ ← if (← dispatch call (← var "h") "key?" [← var "x"]).truthy then (do
        dispatch call (← var "h") "[]=" [← var "x", ← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]]
      ) else (do
        pure .nil
      )
    binop .lt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «carry_wi_all_eq» (call : Callee) : denote call HashSliceWiRewrite.«carry_wi_all».body = «carry_wi_all» call := by
  simp only [HashSliceWiRewrite.«carry_wi_all», «carry_wi_all», denote_unfold] <;> rfl

/-- `def carry_wi_none(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «carry_wi_none» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "h") "each_slice" [← var "k"]) "with_index" [← lit 1]) "none?" [] (blockM ["s", "i"] ["s", "i", "x"] (do
    let _ ← assign "x" (← binop .add (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) (← var "k"))
    let _ ← if (← dispatch call (← var "h") "key?" [← var "x"]).truthy then (do
        dispatch call (← var "h") "[]=" [← var "x", ← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]]
      ) else (do
        pure .nil
      )
    binop .lt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «carry_wi_none_eq» (call : Callee) : denote call HashSliceWiRewrite.«carry_wi_none».body = «carry_wi_none» call := by
  simp only [HashSliceWiRewrite.«carry_wi_none», «carry_wi_none», denote_unfold] <;> rfl

/-- `def carry_wi_find_index(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «carry_wi_find_index» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "h") "each_slice" [← var "k"]) "with_index" [← lit 1]) "find_index" [] (blockM ["s", "i"] ["s", "i", "x"] (do
    let _ ← assign "x" (← binop .add (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) (← var "k"))
    let _ ← if (← dispatch call (← var "h") "key?" [← var "x"]).truthy then (do
        dispatch call (← var "h") "[]=" [← var "x", ← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]]
      ) else (do
        pure .nil
      )
    binop .lt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «carry_wi_find_index_eq» (call : Callee) : denote call HashSliceWiRewrite.«carry_wi_find_index».body = «carry_wi_find_index» call := by
  simp only [HashSliceWiRewrite.«carry_wi_find_index», «carry_wi_find_index», denote_unfold] <;> rfl

/-- `def carry_wi_find(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «carry_wi_find» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "h") "each_slice" [← var "k"]) "with_index" [← lit 1]) "find" [] (blockM ["s", "i"] ["s", "i", "x"] (do
    let _ ← assign "x" (← binop .add (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) (← var "k"))
    let _ ← if (← dispatch call (← var "h") "key?" [← var "x"]).truthy then (do
        dispatch call (← var "h") "[]=" [← var "x", ← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]]
      ) else (do
        pure .nil
      )
    binop .lt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «carry_wi_find_eq» (call : Callee) : denote call HashSliceWiRewrite.«carry_wi_find».body = «carry_wi_find» call := by
  simp only [HashSliceWiRewrite.«carry_wi_find», «carry_wi_find», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashSliceWiRewrite.Code
