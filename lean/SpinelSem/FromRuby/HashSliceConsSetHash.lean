-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_slice_cons_set_hash.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashSliceConsSetHash

open SpinelSem

/-- `def hash_slice_heads(h, k)` -/
def «hash_slice_heads» : MethodDef where
  name := "hash_slice_heads"
  params := ["h", "k"]
  body := (.seq (.assign "g" (.hash [.nil])) (.seq (.sendBlock (.var "h") "each_slice" [(.var "k")] ["w"] ["w"] (.send (.var "g") "[]=" [(.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 0)]), (.send (.var "w") "length" [])])) (.var "g")))

/-- `def hash_cons_tails(h, k)` -/
def «hash_cons_tails» : MethodDef where
  name := "hash_cons_tails"
  params := ["h", "k"]
  body := (.seq (.assign "g" (.hash [.nil])) (.seq (.sendBlock (.var "h") "each_cons" [(.var "k")] ["w"] ["w"] (.send (.var "g") "[]=" [(.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 0)]), (.send (.send (.var "w") "[]" [(.int (-1))]) "[]" [(.int 1)])])) (.var "g")))

/-- `tests/programs/hash_slice_cons_set_hash.rb` のプログラム全体。 -/
def program : Program := [
  .defn «hash_slice_heads»,
  .defn «hash_cons_tails»,
  .expr (.pOut [(.call "hash_slice_heads" [(.hash [.nil, (.int 1), (.int 2), (.int 5), (.int (-4)), (.int 3), (.int 6), (.int 7), (.int (-8)), (.int 9), (.int 1)]), (.int 2)]), (.call "hash_slice_heads" [(.hash [.nil, (.int 1), (.int 2), (.int 3), (.int 4)]), (.int 3)])]),
  .expr (.pOut [(.call "hash_slice_heads" [(.hash [.nil]), (.int 2)]), (.call "hash_slice_heads" [(.hash [.nil, (.int 10), (.int 1), (.int 20), (.int (-300)), (.int 30), (.int 3), (.int 40), (.int 4)]), (.int 3)])]),
  .expr (.pOut [(.call "hash_cons_tails" [(.hash [.nil, (.int 1), (.int 2), (.int 5), (.int (-4)), (.int 3), (.int 6), (.int 7), (.int (-8)), (.int 9), (.int 1)]), (.int 2)]), (.call "hash_cons_tails" [(.hash [.nil, (.int 1), (.int 2), (.int 3), (.int 4)]), (.int 3)])]),
  .expr (.pOut [(.call "hash_cons_tails" [(.hash [.nil]), (.int 2)]), (.call "hash_cons_tails" [(.hash [.nil, (.int 10), (.int 1), (.int 20), (.int (-300)), (.int 30), (.int 3), (.int 40), (.int 4)]), (.int 1)])])]

end SpinelSem.FromRuby.HashSliceConsSetHash

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashSliceConsSetHash.Code

open SpinelSem

/-- `def hash_slice_heads(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «hash_slice_heads» (call : Callee) : RubyM Value := do
  let _ ← assign "g" (← hashLit [.nil])
  let _ ← sendBlock call (← var "h") "each_slice" [← var "k"] (blockM ["w"] ["w"] (do
    dispatch call (← var "g") "[]=" [← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "[]" [← lit 0], ← dispatch call (← var "w") "length" []]
  ))
  var "g"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_slice_heads_eq» (call : Callee) : denote call HashSliceConsSetHash.«hash_slice_heads».body = «hash_slice_heads» call := by
  simp only [HashSliceConsSetHash.«hash_slice_heads», «hash_slice_heads», denote_unfold] <;> rfl

/-- `def hash_cons_tails(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «hash_cons_tails» (call : Callee) : RubyM Value := do
  let _ ← assign "g" (← hashLit [.nil])
  let _ ← sendBlock call (← var "h") "each_cons" [← var "k"] (blockM ["w"] ["w"] (do
    dispatch call (← var "g") "[]=" [← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "[]" [← lit 0], ← dispatch call (← dispatch call (← var "w") "[]" [← lit (-1)]) "[]" [← lit 1]]
  ))
  var "g"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_cons_tails_eq» (call : Callee) : denote call HashSliceConsSetHash.«hash_cons_tails».body = «hash_cons_tails» call := by
  simp only [HashSliceConsSetHash.«hash_cons_tails», «hash_cons_tails», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashSliceConsSetHash.Code
