-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_ewo_hash_memo_rewrite.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashEwoHashMemoRewrite

open SpinelSem

/-- `def hash_mod_until(h, k, t)` -/
def «hash_mod_until» : MethodDef where
  name := "hash_mod_until"
  params := ["h", "k", "t"]
  body := (.seq (.assign "m" (.hash [.nil])) (.seq (.sendBlock (.send (.var "h") "each_with_object" [(.var "m")]) "any?" [] ["kv", "w"] ["kv", "w"] (.seq (.ite (.binop .lt (.send (.var "kv") "[]" [(.int 1)]) (.int 0)) (.brk .nil) .nil) (.seq (.send (.var "w") "[]=" [(.binop .mod (.send (.var "kv") "[]" [(.int 0)]) (.var "k")), (.send (.var "kv") "[]" [(.int 1)])]) (.binop .gt (.send (.var "kv") "[]" [(.int 1)]) (.var "t"))))) (.send (.var "m") "size" [])))

/-- `def hash_parity_seen_count(h)` -/
def «hash_parity_seen_count» : MethodDef where
  name := "hash_parity_seen_count"
  params := ["h"]
  body := (.seq (.assign "m" (.hash [(.int 0)])) (.sendBlock (.send (.var "h") "each_with_object" [(.var "m")]) "count" [] ["kv", "w"] ["kv", "w", "r"] (.seq (.ite (.binop .lt (.send (.var "kv") "[]" [(.int 1)]) (.int 0)) (.brk (.int (-1))) .nil) (.seq (.assign "r" (.binop .mod (.send (.var "kv") "[]" [(.int 1)]) (.int 2))) (.seq (.send (.var "w") "[]=" [(.var "r"), (.binop .add (.send (.var "w") "[]" [(.var "r")]) (.int 1))]) (.binop .gt (.send (.var "w") "[]" [(.var "r")]) (.int 1)))))))

/-- `def hash_residues_index(h)` -/
def «hash_residues_index» : MethodDef where
  name := "hash_residues_index"
  params := ["h"]
  body := (.seq (.assign "m" (.hash [.nil])) (.sendBlock (.send (.var "h") "each_with_object" [(.var "m")]) "find_index" [] ["kv", "w"] ["kv", "w"] (.seq (.ite (.binop .lt (.send (.var "kv") "[]" [(.int 1)]) (.int 0)) (.brk .nil) .nil) (.seq (.send (.var "w") "[]=" [(.binop .mod (.send (.var "kv") "[]" [(.int 1)]) (.int 3)), (.send (.var "kv") "[]" [(.int 0)])]) (.binop .eq (.send (.var "w") "size" []) (.int 3))))))

/-- `def hash_parity_last_find(h, t)` -/
def «hash_parity_last_find» : MethodDef where
  name := "hash_parity_last_find"
  params := ["h", "t"]
  body := (.seq (.assign "m" (.hash [.nil])) (.sendBlock (.send (.var "h") "each_with_object" [(.var "m")]) "find" [] ["kv", "w"] ["kv", "w"] (.seq (.ite (.binop .lt (.send (.var "kv") "[]" [(.int 1)]) (.int 0)) (.brk .nil) .nil) (.seq (.send (.var "w") "[]=" [(.binop .mod (.send (.var "kv") "[]" [(.int 1)]) (.int 2)), (.send (.var "kv") "[]" [(.int 0)])]) (.binop .gt (.send (.var "kv") "[]" [(.int 1)]) (.var "t"))))))

/-- `tests/programs/hash_ewo_hash_memo_rewrite.rb` のプログラム全体。 -/
def program : Program := [
  .defn «hash_mod_until»,
  .defn «hash_parity_seen_count»,
  .defn «hash_residues_index»,
  .defn «hash_parity_last_find»,
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 3), (.int 2), (.int 1), (.int 3), (.int 4), (.int 4), (.int 1), (.int 5), (.int 5)])),
  .expr (.assign "g" (.hash [.nil, (.int 1), (.int 3), (.int 2), (.int 9), (.int 3), (.int (-1)), (.int 4), (.int 7)])),
  .expr (.assign "r" (.hash [.nil, (.int 3), (.int 6), (.int 4), (.int 1), (.int 5), (.int 8), (.int 6), (.int 2)])),
  .expr (.assign "e" (.hash [.nil])),
  .expr (.pOut [(.call "hash_mod_until" [(.var "h"), (.int 2), (.int 9)])]),
  .expr (.pOut [(.call "hash_mod_until" [(.var "h"), (.int 3), (.int 3)])]),
  .expr (.pOut [(.call "hash_mod_until" [(.var "g"), (.int 2), (.int 99)])]),
  .expr (.pOut [(.call "hash_mod_until" [(.var "e"), (.int 2), (.int 0)])]),
  .expr (.pOut [(.call "hash_parity_seen_count" [(.var "h")])]),
  .expr (.pOut [(.call "hash_parity_seen_count" [(.var "g")])]),
  .expr (.pOut [(.call "hash_parity_seen_count" [(.var "e")])]),
  .expr (.pOut [(.call "hash_residues_index" [(.var "r")])]),
  .expr (.pOut [(.call "hash_residues_index" [(.var "h")])]),
  .expr (.pOut [(.call "hash_residues_index" [(.var "g")])]),
  .expr (.pOut [(.call "hash_parity_last_find" [(.var "h"), (.int 3)])]),
  .expr (.pOut [(.call "hash_parity_last_find" [(.var "h"), (.int 9)])]),
  .expr (.pOut [(.call "hash_parity_last_find" [(.var "g"), (.int 5)])]),
  .expr (.pOut [(.call "hash_parity_last_find" [(.var "e"), (.int 5)])])]

end SpinelSem.FromRuby.HashEwoHashMemoRewrite

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashEwoHashMemoRewrite.Code

open SpinelSem

/-- `def hash_mod_until(h, k, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `t`）。 -/
def «hash_mod_until» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← hashLit [.nil])
  let _ ← sendBlock call (← dispatch call (← var "h") "each_with_object" [← var "m"]) "any?" [] (blockM ["kv", "w"] ["kv", "w"] (do
    let _ ← if (← binop .lt (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "w") "[]=" [← binop .mod (← dispatch call (← var "kv") "[]" [← lit 0]) (← var "k"), ← dispatch call (← var "kv") "[]" [← lit 1]]
    binop .gt (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "t")
  ))
  dispatch call (← var "m") "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_mod_until_eq» (call : Callee) : denote call HashEwoHashMemoRewrite.«hash_mod_until».body = «hash_mod_until» call := by
  simp only [HashEwoHashMemoRewrite.«hash_mod_until», «hash_mod_until», denote_unfold] <;> rfl

/-- `def hash_parity_seen_count(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «hash_parity_seen_count» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← hashLit [← lit 0])
  sendBlock call (← dispatch call (← var "h") "each_with_object" [← var "m"]) "count" [] (blockM ["kv", "w"] ["kv", "w", "r"] (do
    let _ ← if (← binop .lt (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 0)).truthy then (do
        breakM (← lit (-1))
      ) else (do
        pure .nil
      )
    let _ ← assign "r" (← binop .mod (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 2))
    let _ ← dispatch call (← var "w") "[]=" [← var "r", ← binop .add (← dispatch call (← var "w") "[]" [← var "r"]) (← lit 1)]
    binop .gt (← dispatch call (← var "w") "[]" [← var "r"]) (← lit 1)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_parity_seen_count_eq» (call : Callee) : denote call HashEwoHashMemoRewrite.«hash_parity_seen_count».body = «hash_parity_seen_count» call := by
  simp only [HashEwoHashMemoRewrite.«hash_parity_seen_count», «hash_parity_seen_count», denote_unfold] <;> rfl

/-- `def hash_residues_index(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «hash_residues_index» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← hashLit [.nil])
  sendBlock call (← dispatch call (← var "h") "each_with_object" [← var "m"]) "find_index" [] (blockM ["kv", "w"] ["kv", "w"] (do
    let _ ← if (← binop .lt (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "w") "[]=" [← binop .mod (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 3), ← dispatch call (← var "kv") "[]" [← lit 0]]
    binop .eq (← dispatch call (← var "w") "size" []) (← lit 3)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_residues_index_eq» (call : Callee) : denote call HashEwoHashMemoRewrite.«hash_residues_index».body = «hash_residues_index» call := by
  simp only [HashEwoHashMemoRewrite.«hash_residues_index», «hash_residues_index», denote_unfold] <;> rfl

/-- `def hash_parity_last_find(h, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `t`）。 -/
def «hash_parity_last_find» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← hashLit [.nil])
  sendBlock call (← dispatch call (← var "h") "each_with_object" [← var "m"]) "find" [] (blockM ["kv", "w"] ["kv", "w"] (do
    let _ ← if (← binop .lt (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "w") "[]=" [← binop .mod (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 2), ← dispatch call (← var "kv") "[]" [← lit 0]]
    binop .gt (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_parity_last_find_eq» (call : Callee) : denote call HashEwoHashMemoRewrite.«hash_parity_last_find».body = «hash_parity_last_find» call := by
  simp only [HashEwoHashMemoRewrite.«hash_parity_last_find», «hash_parity_last_find», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashEwoHashMemoRewrite.Code
