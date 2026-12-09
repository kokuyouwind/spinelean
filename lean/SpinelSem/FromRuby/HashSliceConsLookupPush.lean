-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_slice_cons_lookup_push.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashSliceConsLookupPush

open SpinelSem

/-- `def hash_slice_lookup_push(h, k)` -/
def «hash_slice_lookup_push» : MethodDef where
  name := "hash_slice_lookup_push"
  params := ["h", "k"]
  body := (.seq (.assign "r" (.arr [])) (.seq (.sendBlock (.var "h") "each_slice" [(.var "k")] ["w"] ["w", "x"] (.seq (.assign "x" (.sendBlock (.var "w") "each" [] ["kv"] ["kv"] (.seq (.ite (.binop .lt (.send (.var "h") "[]" [(.send (.var "kv") "[]" [(.int 0)])]) (.int 0)) (.brk (.send (.var "kv") "[]" [(.int 0)])) .nil) (.send (.var "r") "<<" [(.send (.var "h") "[]" [(.send (.var "kv") "[]" [(.int 0)])])])))) (.ite (.isA (.var "x") "Integer") (.send (.var "r") "<<" [(.var "x")]) .nil))) (.var "r")))

/-- `def hash_cons_lookup_push(h, k)` -/
def «hash_cons_lookup_push» : MethodDef where
  name := "hash_cons_lookup_push"
  params := ["h", "k"]
  body := (.seq (.assign "r" (.arr [])) (.seq (.sendBlock (.var "h") "each_cons" [(.var "k")] ["w"] ["w", "x"] (.seq (.assign "x" (.sendBlock (.var "w") "each" [] ["kv"] ["kv"] (.seq (.ite (.binop .lt (.send (.var "h") "[]" [(.send (.var "kv") "[]" [(.int 0)])]) (.int 0)) (.brk (.send (.var "kv") "[]" [(.int 0)])) .nil) (.send (.var "r") "<<" [(.send (.var "h") "[]" [(.send (.var "kv") "[]" [(.int 0)])])])))) (.ite (.isA (.var "x") "Integer") (.send (.var "r") "<<" [(.var "x")]) .nil))) (.var "r")))

/-- `tests/programs/hash_slice_cons_lookup_push.rb` のプログラム全体。 -/
def program : Program := [
  .defn «hash_slice_lookup_push»,
  .defn «hash_cons_lookup_push»,
  .expr (.pOut [(.call "hash_slice_lookup_push" [(.hash [.nil, (.int 1), (.int 2), (.int 5), (.int (-4)), (.int 3), (.int 6), (.int 7), (.int (-8)), (.int 9), (.int 1)]), (.int 2)]), (.call "hash_slice_lookup_push" [(.hash [.nil, (.int 1), (.int 2), (.int 3), (.int 4)]), (.int 3)])]),
  .expr (.pOut [(.call "hash_slice_lookup_push" [(.hash [.nil]), (.int 2)]), (.call "hash_slice_lookup_push" [(.hash [.nil, (.int 10), (.int 1), (.int 20), (.int (-300)), (.int 30), (.int 3), (.int 40), (.int 4)]), (.int 3)])]),
  .expr (.pOut [(.call "hash_cons_lookup_push" [(.hash [.nil, (.int 1), (.int 2), (.int 5), (.int (-4)), (.int 3), (.int 6), (.int 7), (.int (-8)), (.int 9), (.int 1)]), (.int 2)]), (.call "hash_cons_lookup_push" [(.hash [.nil, (.int 1), (.int 2), (.int 3), (.int 4)]), (.int 3)])]),
  .expr (.pOut [(.call "hash_cons_lookup_push" [(.hash [.nil]), (.int 2)]), (.call "hash_cons_lookup_push" [(.hash [.nil, (.int 10), (.int 1), (.int 20), (.int (-300)), (.int 30), (.int 3), (.int 40), (.int 4)]), (.int 3)])])]

end SpinelSem.FromRuby.HashSliceConsLookupPush

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashSliceConsLookupPush.Code

open SpinelSem

/-- `def hash_slice_lookup_push(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «hash_slice_lookup_push» (call : Callee) : RubyM Value := do
  let _ ← assign "r" (← arrLit [])
  let _ ← sendBlock call (← var "h") "each_slice" [← var "k"] (blockM ["w"] ["w", "x"] (do
    let _ ← assign "x" (← sendBlock call (← var "w") "each" [] (blockM ["kv"] ["kv"] (do
      let _ ← if (← binop .lt (← dispatch call (← var "h") "[]" [← dispatch call (← var "kv") "[]" [← lit 0]]) (← lit 0)).truthy then (do
          breakM (← dispatch call (← var "kv") "[]" [← lit 0])
        ) else (do
          pure .nil
        )
      dispatch call (← var "r") "<<" [← dispatch call (← var "h") "[]" [← dispatch call (← var "kv") "[]" [← lit 0]]]
    )))
    if (← isAM "Integer" (← var "x")).truthy then
      dispatch call (← var "r") "<<" [← var "x"]
    else
      pure .nil
  ))
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_slice_lookup_push_eq» (call : Callee) : denote call HashSliceConsLookupPush.«hash_slice_lookup_push».body = «hash_slice_lookup_push» call := by
  simp only [HashSliceConsLookupPush.«hash_slice_lookup_push», «hash_slice_lookup_push», denote_unfold] <;> rfl

/-- `def hash_cons_lookup_push(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «hash_cons_lookup_push» (call : Callee) : RubyM Value := do
  let _ ← assign "r" (← arrLit [])
  let _ ← sendBlock call (← var "h") "each_cons" [← var "k"] (blockM ["w"] ["w", "x"] (do
    let _ ← assign "x" (← sendBlock call (← var "w") "each" [] (blockM ["kv"] ["kv"] (do
      let _ ← if (← binop .lt (← dispatch call (← var "h") "[]" [← dispatch call (← var "kv") "[]" [← lit 0]]) (← lit 0)).truthy then (do
          breakM (← dispatch call (← var "kv") "[]" [← lit 0])
        ) else (do
          pure .nil
        )
      dispatch call (← var "r") "<<" [← dispatch call (← var "h") "[]" [← dispatch call (← var "kv") "[]" [← lit 0]]]
    )))
    if (← isAM "Integer" (← var "x")).truthy then
      dispatch call (← var "r") "<<" [← var "x"]
    else
      pure .nil
  ))
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_cons_lookup_push_eq» (call : Callee) : denote call HashSliceConsLookupPush.«hash_cons_lookup_push».body = «hash_cons_lookup_push» call := by
  simp only [HashSliceConsLookupPush.«hash_cons_lookup_push», «hash_cons_lookup_push», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashSliceConsLookupPush.Code
