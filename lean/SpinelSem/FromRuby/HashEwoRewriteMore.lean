-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_ewo_rewrite_more.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashEwoRewriteMore

open SpinelSem

/-- `def any_rewrite(h, k)` -/
def «any_rewrite» : MethodDef where
  name := "any_rewrite"
  params := ["h", "k"]
  body := (.sendBlock (.send (.var "h") "each_with_object" [(.var "k")]) "any?" [] ["kv", "m"] ["kv", "m"] (.seq (.ite (.binop .lt (.send (.var "kv") "[]" [(.int 1)]) (.int 0)) (.send (.var "h") "[]=" [(.var "m"), (.int 0)]) .nil) (.binop .gt (.send (.var "kv") "[]" [(.int 1)]) (.var "m"))))

/-- `def find_index_rewrite(h, k)` -/
def «find_index_rewrite» : MethodDef where
  name := "find_index_rewrite"
  params := ["h", "k"]
  body := (.sendBlock (.send (.var "h") "each_with_object" [(.var "k")]) "find_index" [] ["kv", "m"] ["kv", "m"] (.seq (.ite (.binop .lt (.send (.var "kv") "[]" [(.int 1)]) (.int 0)) (.send (.var "h") "[]=" [(.var "m"), (.int 0)]) .nil) (.binop .gt (.send (.var "kv") "[]" [(.int 1)]) (.var "m"))))

/-- `def count_rewrite(h, k)` -/
def «count_rewrite» : MethodDef where
  name := "count_rewrite"
  params := ["h", "k"]
  body := (.sendBlock (.send (.var "h") "each_with_object" [(.var "k")]) "count" [] ["kv", "m"] ["kv", "m"] (.seq (.ite (.binop .lt (.send (.var "kv") "[]" [(.int 1)]) (.int 0)) (.send (.var "h") "[]=" [(.var "m"), (.int 0)]) .nil) (.binop .gt (.send (.var "kv") "[]" [(.int 1)]) (.var "m"))))

/-- `tests/programs/hash_ewo_rewrite_more.rb` のプログラム全体。 -/
def program : Program := [
  .defn «any_rewrite»,
  .defn «find_index_rewrite»,
  .defn «count_rewrite»,
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int (-1)), (.int 2), (.int 9)])),
  .expr (.pOut [(.call "any_rewrite" [(.var "h"), (.int 2)])]),
  .expr (.pOut [(.var "h")]),
  .expr (.assign "h" (.hash [.nil, (.int 2), (.int 9), (.int 1), (.int (-1))])),
  .expr (.pOut [(.call "any_rewrite" [(.var "h"), (.int 2)])]),
  .expr (.pOut [(.var "h")]),
  .expr (.pOut [(.call "any_rewrite" [(.hash [.nil, (.int 1), (.int 1), (.int 2), (.int 2)]), (.int 2)])]),
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int (-1)), (.int 3), (.int 1), (.int 2), (.int 9)])),
  .expr (.pOut [(.call "find_index_rewrite" [(.var "h"), (.int 2)])]),
  .expr (.pOut [(.var "h")]),
  .expr (.assign "h" (.hash [.nil, (.int 3), (.int 1), (.int 2), (.int 9), (.int 1), (.int (-1))])),
  .expr (.pOut [(.call "find_index_rewrite" [(.var "h"), (.int 2)])]),
  .expr (.pOut [(.var "h")]),
  .expr (.pOut [(.call "find_index_rewrite" [(.hash [.nil, (.int 2), (.int (-5)), (.int 1), (.int 1)]), (.int 2)])]),
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int (-1)), (.int 2), (.int 9), (.int 3), (.int 5), (.int 4), (.int 1)])),
  .expr (.pOut [(.call "count_rewrite" [(.var "h"), (.int 2)])]),
  .expr (.pOut [(.var "h")]),
  .expr (.assign "h" (.hash [.nil, (.int 2), (.int 9), (.int 3), (.int 5), (.int 1), (.int (-1))])),
  .expr (.pOut [(.call "count_rewrite" [(.var "h"), (.int 2)])]),
  .expr (.pOut [(.var "h")])]

end SpinelSem.FromRuby.HashEwoRewriteMore

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashEwoRewriteMore.Code

open SpinelSem

/-- `def any_rewrite(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «any_rewrite» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "h") "each_with_object" [← var "k"]) "any?" [] (blockM ["kv", "m"] ["kv", "m"] (do
    let _ ← if (← binop .lt (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 0)).truthy then (do
        dispatch call (← var "h") "[]=" [← var "m", ← lit 0]
      ) else (do
        pure .nil
      )
    binop .gt (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "m")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «any_rewrite_eq» (call : Callee) : denote call HashEwoRewriteMore.«any_rewrite».body = «any_rewrite» call := by
  simp only [HashEwoRewriteMore.«any_rewrite», «any_rewrite», denote_unfold] <;> rfl

/-- `def find_index_rewrite(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «find_index_rewrite» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "h") "each_with_object" [← var "k"]) "find_index" [] (blockM ["kv", "m"] ["kv", "m"] (do
    let _ ← if (← binop .lt (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 0)).truthy then (do
        dispatch call (← var "h") "[]=" [← var "m", ← lit 0]
      ) else (do
        pure .nil
      )
    binop .gt (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "m")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «find_index_rewrite_eq» (call : Callee) : denote call HashEwoRewriteMore.«find_index_rewrite».body = «find_index_rewrite» call := by
  simp only [HashEwoRewriteMore.«find_index_rewrite», «find_index_rewrite», denote_unfold] <;> rfl

/-- `def count_rewrite(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «count_rewrite» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "h") "each_with_object" [← var "k"]) "count" [] (blockM ["kv", "m"] ["kv", "m"] (do
    let _ ← if (← binop .lt (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 0)).truthy then (do
        dispatch call (← var "h") "[]=" [← var "m", ← lit 0]
      ) else (do
        pure .nil
      )
    binop .gt (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "m")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «count_rewrite_eq» (call : Callee) : denote call HashEwoRewriteMore.«count_rewrite».body = «count_rewrite» call := by
  simp only [HashEwoRewriteMore.«count_rewrite», «count_rewrite», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashEwoRewriteMore.Code
