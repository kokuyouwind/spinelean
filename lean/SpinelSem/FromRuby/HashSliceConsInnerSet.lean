-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_slice_cons_inner_set.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashSliceConsInnerSet

open SpinelSem

/-- `def hash_slice_inner_set(h, k)` -/
def «hash_slice_inner_set» : MethodDef where
  name := "hash_slice_inner_set"
  params := ["h", "k"]
  body := (.seq (.assign "g" (.hash [.nil])) (.seq (.sendBlock (.var "h") "each_slice" [(.var "k")] ["w"] ["w"] (.sendBlock (.var "w") "each" [] ["kv"] ["kv"] (.seq (.ite (.binop .lt (.send (.var "kv") "[]" [(.int 1)]) (.int 0)) (.brk .nil) .nil) (.send (.var "g") "[]=" [(.send (.var "kv") "[]" [(.int 0)]), (.send (.var "kv") "[]" [(.int 1)])])))) (.var "g")))

/-- `def hash_cons_inner_set(h, k)` -/
def «hash_cons_inner_set» : MethodDef where
  name := "hash_cons_inner_set"
  params := ["h", "k"]
  body := (.seq (.assign "g" (.hash [.nil])) (.seq (.sendBlock (.var "h") "each_cons" [(.var "k")] ["w"] ["w"] (.sendBlock (.var "w") "each" [] ["kv"] ["kv"] (.seq (.ite (.binop .lt (.send (.var "kv") "[]" [(.int 1)]) (.int 0)) (.brk .nil) .nil) (.send (.var "g") "[]=" [(.send (.var "kv") "[]" [(.int 1)]), (.send (.var "kv") "[]" [(.int 0)])])))) (.var "g")))

/-- `tests/programs/hash_slice_cons_inner_set.rb` のプログラム全体。 -/
def program : Program := [
  .defn «hash_slice_inner_set»,
  .defn «hash_cons_inner_set»,
  .expr (.pOut [(.call "hash_slice_inner_set" [(.hash [.nil, (.int 1), (.int 2), (.int 5), (.int (-4)), (.int 3), (.int 6), (.int 7), (.int (-8)), (.int 9), (.int 1)]), (.int 2)]), (.call "hash_slice_inner_set" [(.hash [.nil, (.int 1), (.int 2), (.int 3), (.int 4)]), (.int 3)])]),
  .expr (.pOut [(.call "hash_slice_inner_set" [(.hash [.nil]), (.int 2)]), (.call "hash_slice_inner_set" [(.hash [.nil, (.int 10), (.int 1), (.int 20), (.int (-300)), (.int 30), (.int 3), (.int 40), (.int 4)]), (.int 3)])]),
  .expr (.pOut [(.call "hash_cons_inner_set" [(.hash [.nil, (.int 1), (.int 2), (.int 5), (.int (-4)), (.int 3), (.int 6), (.int 7), (.int (-8)), (.int 9), (.int 1)]), (.int 2)]), (.call "hash_cons_inner_set" [(.hash [.nil, (.int 1), (.int 2), (.int 3), (.int 2)]), (.int 1)])]),
  .expr (.pOut [(.call "hash_cons_inner_set" [(.hash [.nil]), (.int 2)]), (.call "hash_cons_inner_set" [(.hash [.nil, (.int 10), (.int 1), (.int 20), (.int (-300)), (.int 30), (.int 3), (.int 40), (.int 4)]), (.int 3)])])]

end SpinelSem.FromRuby.HashSliceConsInnerSet

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashSliceConsInnerSet.Code

open SpinelSem

/-- `def hash_slice_inner_set(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «hash_slice_inner_set» (call : Callee) : RubyM Value := do
  let _ ← assign "g" (← hashLit [.nil])
  let _ ← sendBlock call (← var "h") "each_slice" [← var "k"] (blockM ["w"] ["w"] (do
    sendBlock call (← var "w") "each" [] (blockM ["kv"] ["kv"] (do
      let _ ← if (← binop .lt (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 0)).truthy then (do
          breakM .nil
        ) else (do
          pure .nil
        )
      dispatch call (← var "g") "[]=" [← dispatch call (← var "kv") "[]" [← lit 0], ← dispatch call (← var "kv") "[]" [← lit 1]]
    ))
  ))
  var "g"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_slice_inner_set_eq» (call : Callee) : denote call HashSliceConsInnerSet.«hash_slice_inner_set».body = «hash_slice_inner_set» call := by
  simp only [HashSliceConsInnerSet.«hash_slice_inner_set», «hash_slice_inner_set», denote_unfold] <;> rfl

/-- `def hash_cons_inner_set(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «hash_cons_inner_set» (call : Callee) : RubyM Value := do
  let _ ← assign "g" (← hashLit [.nil])
  let _ ← sendBlock call (← var "h") "each_cons" [← var "k"] (blockM ["w"] ["w"] (do
    sendBlock call (← var "w") "each" [] (blockM ["kv"] ["kv"] (do
      let _ ← if (← binop .lt (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 0)).truthy then (do
          breakM .nil
        ) else (do
          pure .nil
        )
      dispatch call (← var "g") "[]=" [← dispatch call (← var "kv") "[]" [← lit 1], ← dispatch call (← var "kv") "[]" [← lit 0]]
    ))
  ))
  var "g"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_cons_inner_set_eq» (call : Callee) : denote call HashSliceConsInnerSet.«hash_cons_inner_set».body = «hash_cons_inner_set» call := by
  simp only [HashSliceConsInnerSet.«hash_cons_inner_set», «hash_cons_inner_set», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashSliceConsInnerSet.Code
