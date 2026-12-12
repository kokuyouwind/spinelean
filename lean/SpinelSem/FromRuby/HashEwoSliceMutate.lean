-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_ewo_slice_mutate.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashEwoSliceMutate

open SpinelSem

/-- `def hash_ewo_slice_last_any(h, k, t)` -/
def «hash_ewo_slice_last_any» : MethodDef where
  name := "hash_ewo_slice_last_any"
  params := ["h", "k", "t"]
  body := (.sendBlock (.send (.send (.var "h") "each_with_object" [(.arr [])]) "each_slice" [(.var "k")]) "any?" [] ["s"] ["s"] (.seq (.ite (.binop .lt (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.int 0)) (.brk .nil) .nil) (.seq (.send (.var "s") "[]=" [(.int 0), (.send (.var "s") "last" [])]) (.binop .gt (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.var "t")))))

/-- `def hash_ewo_slice_double_count(h, k, t)` -/
def «hash_ewo_slice_double_count» : MethodDef where
  name := "hash_ewo_slice_double_count"
  params := ["h", "k", "t"]
  body := (.sendBlock (.send (.send (.var "h") "each_with_object" [(.arr [])]) "each_slice" [(.var "k")]) "count" [] ["s"] ["s"] (.seq (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]=" [(.int 1), (.binop .mul (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.int 2))]) (.binop .gt (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.var "t"))))

/-- `def hash_ewo_slice_key_index(h, k, u, t)` -/
def «hash_ewo_slice_key_index» : MethodDef where
  name := "hash_ewo_slice_key_index"
  params := ["h", "k", "u", "t"]
  body := (.sendBlock (.send (.send (.var "h") "each_with_object" [(.arr [])]) "each_slice" [(.var "k")]) "find_index" [] ["s"] ["s"] (.seq (.ite (.binop .gt (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.var "t")) (.brk .nil) .nil) (.seq (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]=" [(.int 0), (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 1)])]) (.binop .eq (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 0)]) (.var "u")))))

/-- `def hash_ewo_slice_dup_find(h, k, t)` -/
def «hash_ewo_slice_dup_find» : MethodDef where
  name := "hash_ewo_slice_dup_find"
  params := ["h", "k", "t"]
  body := (.sendBlock (.send (.send (.var "h") "each_with_object" [(.arr [])]) "each_slice" [(.var "k")]) "find" [] ["s"] ["s"] (.seq (.ite (.binop .lt (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.int 0)) (.brk .nil) .nil) (.seq (.send (.var "s") "<<" [(.send (.var "s") "[]" [(.int 0)])]) (.binop .gt (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.var "t")))))

/-- `tests/programs/hash_ewo_slice_mutate.rb` のプログラム全体。 -/
def program : Program := [
  .defn «hash_ewo_slice_last_any»,
  .defn «hash_ewo_slice_double_count»,
  .defn «hash_ewo_slice_key_index»,
  .defn «hash_ewo_slice_dup_find»,
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 3), (.int 2), (.int 1), (.int 3), (.int 4), (.int 4), (.int 1), (.int 5), (.int 5)])),
  .expr (.assign "g" (.hash [.nil, (.int 1), (.int 3), (.int 2), (.int 9), (.int 3), (.int (-1)), (.int 4), (.int 7)])),
  .expr (.pOut [(.call "hash_ewo_slice_last_any" [(.var "h"), (.int 2), (.int 4)])]),
  .expr (.pOut [(.call "hash_ewo_slice_last_any" [(.var "h"), (.int 2), (.int 5)])]),
  .expr (.pOut [(.call "hash_ewo_slice_last_any" [(.var "g"), (.int 2), (.int 99)])]),
  .expr (.pOut [(.call "hash_ewo_slice_double_count" [(.var "h"), (.int 2), (.int 5)])]),
  .expr (.pOut [(.call "hash_ewo_slice_double_count" [(.var "g"), (.int 3), (.int 5)])]),
  .expr (.pOut [(.call "hash_ewo_slice_key_index" [(.var "h"), (.int 2), (.int 4), (.int 9)])]),
  .expr (.pOut [(.call "hash_ewo_slice_key_index" [(.var "h"), (.int 2), (.int 4), (.int 3)])]),
  .expr (.pOut [(.call "hash_ewo_slice_dup_find" [(.var "h"), (.int 2), (.int 3)])]),
  .expr (.pOut [(.call "hash_ewo_slice_dup_find" [(.var "g"), (.int 2), (.int 99)])]),
  .expr (.pOut [(.var "h")])]

end SpinelSem.FromRuby.HashEwoSliceMutate

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashEwoSliceMutate.Code

open SpinelSem

/-- `def hash_ewo_slice_last_any(h, k, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `t`）。 -/
def «hash_ewo_slice_last_any» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "h") "each_with_object" [← arrLit []]) "each_slice" [← var "k"]) "any?" [] (blockM ["s"] ["s"] (do
    let _ ← if (← binop .lt (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 1]) (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "s") "[]=" [← lit 0, ← dispatch call (← var "s") "last" []]
    binop .gt (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 1]) (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_ewo_slice_last_any_eq» (call : Callee) : denote call HashEwoSliceMutate.«hash_ewo_slice_last_any».body = «hash_ewo_slice_last_any» call := by
  simp only [HashEwoSliceMutate.«hash_ewo_slice_last_any», «hash_ewo_slice_last_any», denote_unfold] <;> rfl

/-- `def hash_ewo_slice_double_count(h, k, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `t`）。 -/
def «hash_ewo_slice_double_count» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "h") "each_with_object" [← arrLit []]) "each_slice" [← var "k"]) "count" [] (blockM ["s"] ["s"] (do
    let _ ← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]=" [← lit 1, ← binop .mul (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 1]) (← lit 2)]
    binop .gt (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 1]) (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_ewo_slice_double_count_eq» (call : Callee) : denote call HashEwoSliceMutate.«hash_ewo_slice_double_count».body = «hash_ewo_slice_double_count» call := by
  simp only [HashEwoSliceMutate.«hash_ewo_slice_double_count», «hash_ewo_slice_double_count», denote_unfold] <;> rfl

/-- `def hash_ewo_slice_key_index(h, k, u, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `u`, `t`）。 -/
def «hash_ewo_slice_key_index» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "h") "each_with_object" [← arrLit []]) "each_slice" [← var "k"]) "find_index" [] (blockM ["s"] ["s"] (do
    let _ ← if (← binop .gt (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 1]) (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]=" [← lit 0, ← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 1]]
    binop .eq (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 0]) (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_ewo_slice_key_index_eq» (call : Callee) : denote call HashEwoSliceMutate.«hash_ewo_slice_key_index».body = «hash_ewo_slice_key_index» call := by
  simp only [HashEwoSliceMutate.«hash_ewo_slice_key_index», «hash_ewo_slice_key_index», denote_unfold] <;> rfl

/-- `def hash_ewo_slice_dup_find(h, k, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `t`）。 -/
def «hash_ewo_slice_dup_find» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "h") "each_with_object" [← arrLit []]) "each_slice" [← var "k"]) "find" [] (blockM ["s"] ["s"] (do
    let _ ← if (← binop .lt (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 1]) (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "s") "<<" [← dispatch call (← var "s") "[]" [← lit 0]]
    binop .gt (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 1]) (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_ewo_slice_dup_find_eq» (call : Callee) : denote call HashEwoSliceMutate.«hash_ewo_slice_dup_find».body = «hash_ewo_slice_dup_find» call := by
  simp only [HashEwoSliceMutate.«hash_ewo_slice_dup_find», «hash_ewo_slice_dup_find», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashEwoSliceMutate.Code
