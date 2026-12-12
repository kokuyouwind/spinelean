-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_ewo_hash_memo.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashEwoHashMemo

open SpinelSem

/-- `def hash_copy_until(h, t)` -/
def «hash_copy_until» : MethodDef where
  name := "hash_copy_until"
  params := ["h", "t"]
  body := (.seq (.assign "m" (.hash [.nil])) (.seq (.sendBlock (.send (.var "h") "each_with_object" [(.var "m")]) "any?" [] ["kv", "w"] ["kv", "w"] (.seq (.ite (.binop .lt (.send (.var "kv") "[]" [(.int 1)]) (.int 0)) (.brk .nil) .nil) (.seq (.send (.var "w") "[]=" [(.send (.var "kv") "[]" [(.int 0)]), (.send (.var "kv") "[]" [(.int 1)])]) (.binop .gt (.send (.var "kv") "[]" [(.int 1)]) (.var "t"))))) (.send (.var "m") "size" [])))

/-- `def hash_count_over_first_h(h)` -/
def «hash_count_over_first_h» : MethodDef where
  name := "hash_count_over_first_h"
  params := ["h"]
  body := (.seq (.assign "m" (.hash [.nil])) (.sendBlock (.send (.var "h") "each_with_object" [(.var "m")]) "count" [] ["kv", "w"] ["kv", "w"] (.seq (.ite (.binop .lt (.send (.var "kv") "[]" [(.int 1)]) (.int 0)) (.brk (.int (-1))) .nil) (.seq (.send (.var "w") "[]=" [(.send (.var "w") "size" []), (.send (.var "kv") "[]" [(.int 1)])]) (.binop .gt (.send (.var "kv") "[]" [(.int 1)]) (.send (.var "w") "[]" [(.int 0)]))))))

/-- `def hash_copy_index(h, u, t)` -/
def «hash_copy_index» : MethodDef where
  name := "hash_copy_index"
  params := ["h", "u", "t"]
  body := (.seq (.assign "m" (.hash [.nil])) (.seq (.sendBlock (.send (.var "h") "each_with_object" [(.var "m")]) "find_index" [] ["kv", "w"] ["kv", "w"] (.seq (.ite (.binop .gt (.send (.var "kv") "[]" [(.int 1)]) (.var "t")) (.brk .nil) .nil) (.seq (.send (.var "w") "[]=" [(.send (.var "kv") "[]" [(.int 0)]), (.send (.var "kv") "[]" [(.int 1)])]) (.binop .eq (.send (.var "kv") "[]" [(.int 0)]) (.var "u"))))) (.send (.var "m") "size" [])))

/-- `def hash_keys_find(h, t)` -/
def «hash_keys_find» : MethodDef where
  name := "hash_keys_find"
  params := ["h", "t"]
  body := (.seq (.assign "m" (.hash [.nil])) (.sendBlock (.send (.var "h") "each_with_object" [(.var "m")]) "find" [] ["kv", "w"] ["kv", "w"] (.seq (.ite (.binop .lt (.send (.var "kv") "[]" [(.int 1)]) (.int 0)) (.brk .nil) .nil) (.seq (.send (.var "w") "[]=" [(.send (.var "w") "size" []), (.send (.var "kv") "[]" [(.int 0)])]) (.binop .gt (.send (.var "kv") "[]" [(.int 1)]) (.var "t"))))))

/-- `tests/programs/hash_ewo_hash_memo.rb` のプログラム全体。 -/
def program : Program := [
  .defn «hash_copy_until»,
  .defn «hash_count_over_first_h»,
  .defn «hash_copy_index»,
  .defn «hash_keys_find»,
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 3), (.int 2), (.int 1), (.int 3), (.int 4), (.int 4), (.int 1), (.int 5), (.int 5)])),
  .expr (.assign "g" (.hash [.nil, (.int 1), (.int 3), (.int 2), (.int 9), (.int 3), (.int (-1)), (.int 4), (.int 7)])),
  .expr (.assign "e" (.hash [.nil])),
  .expr (.pOut [(.call "hash_copy_until" [(.var "h"), (.int 9)])]),
  .expr (.pOut [(.call "hash_copy_until" [(.var "h"), (.int 3)])]),
  .expr (.pOut [(.call "hash_copy_until" [(.var "g"), (.int 99)])]),
  .expr (.pOut [(.call "hash_copy_until" [(.var "e"), (.int 0)])]),
  .expr (.pOut [(.call "hash_count_over_first_h" [(.var "h")])]),
  .expr (.pOut [(.call "hash_count_over_first_h" [(.var "g")])]),
  .expr (.pOut [(.call "hash_count_over_first_h" [(.var "e")])]),
  .expr (.pOut [(.call "hash_copy_index" [(.var "h"), (.int 3), (.int 9)])]),
  .expr (.pOut [(.call "hash_copy_index" [(.var "h"), (.int 3), (.int 3)])]),
  .expr (.pOut [(.call "hash_copy_index" [(.var "h"), (.int 7), (.int 9)])]),
  .expr (.pOut [(.call "hash_keys_find" [(.var "h"), (.int 3)])]),
  .expr (.pOut [(.call "hash_keys_find" [(.var "h"), (.int 9)])]),
  .expr (.pOut [(.call "hash_keys_find" [(.var "g"), (.int 5)])]),
  .expr (.pOut [(.call "hash_keys_find" [(.var "e"), (.int 5)])])]

end SpinelSem.FromRuby.HashEwoHashMemo

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashEwoHashMemo.Code

open SpinelSem

/-- `def hash_copy_until(h, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `t`）。 -/
def «hash_copy_until» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← hashLit [.nil])
  let _ ← sendBlock call (← dispatch call (← var "h") "each_with_object" [← var "m"]) "any?" [] (blockM ["kv", "w"] ["kv", "w"] (do
    let _ ← if (← binop .lt (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "w") "[]=" [← dispatch call (← var "kv") "[]" [← lit 0], ← dispatch call (← var "kv") "[]" [← lit 1]]
    binop .gt (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "t")
  ))
  dispatch call (← var "m") "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_copy_until_eq» (call : Callee) : denote call HashEwoHashMemo.«hash_copy_until».body = «hash_copy_until» call := by
  simp only [HashEwoHashMemo.«hash_copy_until», «hash_copy_until», denote_unfold] <;> rfl

/-- `def hash_count_over_first_h(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «hash_count_over_first_h» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← hashLit [.nil])
  sendBlock call (← dispatch call (← var "h") "each_with_object" [← var "m"]) "count" [] (blockM ["kv", "w"] ["kv", "w"] (do
    let _ ← if (← binop .lt (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 0)).truthy then (do
        breakM (← lit (-1))
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "w") "[]=" [← dispatch call (← var "w") "size" [], ← dispatch call (← var "kv") "[]" [← lit 1]]
    binop .gt (← dispatch call (← var "kv") "[]" [← lit 1]) (← dispatch call (← var "w") "[]" [← lit 0])
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_count_over_first_h_eq» (call : Callee) : denote call HashEwoHashMemo.«hash_count_over_first_h».body = «hash_count_over_first_h» call := by
  simp only [HashEwoHashMemo.«hash_count_over_first_h», «hash_count_over_first_h», denote_unfold] <;> rfl

/-- `def hash_copy_index(h, u, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `u`, `t`）。 -/
def «hash_copy_index» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← hashLit [.nil])
  let _ ← sendBlock call (← dispatch call (← var "h") "each_with_object" [← var "m"]) "find_index" [] (blockM ["kv", "w"] ["kv", "w"] (do
    let _ ← if (← binop .gt (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "w") "[]=" [← dispatch call (← var "kv") "[]" [← lit 0], ← dispatch call (← var "kv") "[]" [← lit 1]]
    binop .eq (← dispatch call (← var "kv") "[]" [← lit 0]) (← var "u")
  ))
  dispatch call (← var "m") "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_copy_index_eq» (call : Callee) : denote call HashEwoHashMemo.«hash_copy_index».body = «hash_copy_index» call := by
  simp only [HashEwoHashMemo.«hash_copy_index», «hash_copy_index», denote_unfold] <;> rfl

/-- `def hash_keys_find(h, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `t`）。 -/
def «hash_keys_find» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← hashLit [.nil])
  sendBlock call (← dispatch call (← var "h") "each_with_object" [← var "m"]) "find" [] (blockM ["kv", "w"] ["kv", "w"] (do
    let _ ← if (← binop .lt (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "w") "[]=" [← dispatch call (← var "w") "size" [], ← dispatch call (← var "kv") "[]" [← lit 0]]
    binop .gt (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_keys_find_eq» (call : Callee) : denote call HashEwoHashMemo.«hash_keys_find».body = «hash_keys_find» call := by
  simp only [HashEwoHashMemo.«hash_keys_find», «hash_keys_find», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashEwoHashMemo.Code
