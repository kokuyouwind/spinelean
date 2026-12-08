-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_slice_cons_direct.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashSliceConsDirect

open SpinelSem

/-- `def hash_slice_vals_upto(h, k, m)` -/
def «hash_slice_vals_upto» : MethodDef where
  name := "hash_slice_vals_upto"
  params := ["h", "k", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.sendBlock (.var "h") "each_slice" [(.var "k")] ["s"] ["s"] (.sendBlock (.var "s") "each" [] ["kv"] ["kv"] (.seq (.ite (.binop .gt (.send (.var "kv") "[]" [(.int 0)]) (.var "m")) (.brk .nil) .nil) (.assign "t" (.binop .add (.var "t") (.send (.var "kv") "[]" [(.int 1)])))))) (.var "t")))

/-- `def hash_cons_keys_first(h, k, m)` -/
def «hash_cons_keys_first» : MethodDef where
  name := "hash_cons_keys_first"
  params := ["h", "k", "m"]
  body := (.seq (.assign "c" (.int 0)) (.seq (.assign "t" (.int 0)) (.seq (.sendBlock (.var "h") "each_cons" [(.var "k")] ["w"] ["w"] (.seq (.ite (.binop .ge (.var "c") (.var "m")) (.brk .nil) .nil) (.seq (.assign "c" (.binop .add (.var "c") (.int 1))) (.sendBlock (.var "w") "each" [] ["kv"] ["kv"] (.assign "t" (.binop .add (.var "t") (.send (.var "kv") "[]" [(.int 0)]))))))) (.var "t"))))

/-- `tests/programs/hash_slice_cons_direct.rb` のプログラム全体。 -/
def program : Program := [
  .defn «hash_slice_vals_upto»,
  .defn «hash_cons_keys_first»,
  .expr (.pOut [(.call "hash_slice_vals_upto" [(.hash [.nil, (.int 1), (.int 2), (.int 5), (.int 4), (.int 3), (.int 6), (.int 7), (.int 8), (.int 2), (.int 10)]), (.int 2), (.int 4)]), (.call "hash_slice_vals_upto" [(.hash [.nil, (.int 1), (.int 2), (.int 3), (.int 4)]), (.int 3), (.int 0)])]),
  .expr (.pOut [(.call "hash_slice_vals_upto" [(.hash [.nil]), (.int 2), (.int 1)]), (.call "hash_slice_vals_upto" [(.hash [.nil, (.int 1), (.int 1), (.int 2), (.int 20), (.int 3), (.int 300), (.int 4), (.int 4000)]), (.int 3), (.int 10)])]),
  .expr (.pOut [(.call "hash_cons_keys_first" [(.hash [.nil, (.int 1), (.int 2), (.int 3), (.int 4), (.int 5), (.int 6), (.int 7), (.int 8), (.int 9), (.int 10)]), (.int 2), (.int 2)]), (.call "hash_cons_keys_first" [(.hash [.nil, (.int 1), (.int 2), (.int 3), (.int 4)]), (.int 3), (.int 5)])]),
  .expr (.pOut [(.call "hash_cons_keys_first" [(.hash [.nil, (.int 10), (.int 1), (.int 20), (.int 2), (.int 30), (.int 3), (.int 40), (.int 4)]), (.int 3), (.int 0)]), (.call "hash_cons_keys_first" [(.hash [.nil, (.int 10), (.int 1), (.int 20), (.int 2), (.int 30), (.int 3), (.int 40), (.int 4)]), (.int 3), (.int 9)])])]

end SpinelSem.FromRuby.HashSliceConsDirect

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashSliceConsDirect.Code

open SpinelSem

/-- `def hash_slice_vals_upto(h, k, m)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `m`）。 -/
def «hash_slice_vals_upto» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← sendBlock call (← var "h") "each_slice" [← var "k"] (blockM ["s"] ["s"] (do
    sendBlock call (← var "s") "each" [] (blockM ["kv"] ["kv"] (do
      let _ ← if (← binop .gt (← dispatch call (← var "kv") "[]" [← lit 0]) (← var "m")).truthy then (do
          breakM .nil
        ) else (do
          pure .nil
        )
      assign "t" (← binop .add (← var "t") (← dispatch call (← var "kv") "[]" [← lit 1]))
    ))
  ))
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_slice_vals_upto_eq» (call : Callee) : denote call HashSliceConsDirect.«hash_slice_vals_upto».body = «hash_slice_vals_upto» call := by
  simp only [HashSliceConsDirect.«hash_slice_vals_upto», «hash_slice_vals_upto», denote_unfold] <;> rfl

/-- `def hash_cons_keys_first(h, k, m)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `m`）。 -/
def «hash_cons_keys_first» (call : Callee) : RubyM Value := do
  let _ ← assign "c" (← lit 0)
  let _ ← assign "t" (← lit 0)
  let _ ← sendBlock call (← var "h") "each_cons" [← var "k"] (blockM ["w"] ["w"] (do
    let _ ← if (← binop .ge (← var "c") (← var "m")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← assign "c" (← binop .add (← var "c") (← lit 1))
    sendBlock call (← var "w") "each" [] (blockM ["kv"] ["kv"] (do
      assign "t" (← binop .add (← var "t") (← dispatch call (← var "kv") "[]" [← lit 0]))
    ))
  ))
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_cons_keys_first_eq» (call : Callee) : denote call HashSliceConsDirect.«hash_cons_keys_first».body = «hash_cons_keys_first» call := by
  simp only [HashSliceConsDirect.«hash_cons_keys_first», «hash_cons_keys_first», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashSliceConsDirect.Code
