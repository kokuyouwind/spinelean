-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_ewo_pred_rewrite.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashEwoPredRewrite

open SpinelSem

/-- `def all_rewrite(h, k)` -/
def «all_rewrite» : MethodDef where
  name := "all_rewrite"
  params := ["h", "k"]
  body := (.sendBlock (.send (.var "h") "each_with_object" [(.var "k")]) "all?" [] ["kv", "m"] ["kv", "m"] (.seq (.ite (.binop .lt (.send (.var "kv") "[]" [(.int 1)]) (.int 0)) (.send (.var "h") "[]=" [(.var "m"), (.int 0)]) .nil) (.binop .le (.send (.var "kv") "[]" [(.int 1)]) (.var "m"))))

/-- `def none_rewrite(h, k)` -/
def «none_rewrite» : MethodDef where
  name := "none_rewrite"
  params := ["h", "k"]
  body := (.sendBlock (.send (.var "h") "each_with_object" [(.var "k")]) "none?" [] ["kv", "m"] ["kv", "m"] (.seq (.ite (.binop .lt (.send (.var "kv") "[]" [(.int 1)]) (.int 0)) (.send (.var "h") "[]=" [(.var "m"), (.int 0)]) .nil) (.binop .gt (.send (.var "kv") "[]" [(.int 1)]) (.var "m"))))

/-- `tests/programs/hash_ewo_pred_rewrite.rb` のプログラム全体。 -/
def program : Program := [
  .defn «all_rewrite»,
  .defn «none_rewrite»,
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int (-1)), (.int 2), (.int 9)])),
  .expr (.pOut [(.call "all_rewrite" [(.var "h"), (.int 2)])]),
  .expr (.pOut [(.var "h")]),
  .expr (.assign "h" (.hash [.nil, (.int 2), (.int 9), (.int 1), (.int (-1))])),
  .expr (.pOut [(.call "all_rewrite" [(.var "h"), (.int 2)])]),
  .expr (.pOut [(.var "h")]),
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int (-1)), (.int 2), (.int 9), (.int 3), (.int 5)])),
  .expr (.pOut [(.call "all_rewrite" [(.var "h"), (.int 2)])]),
  .expr (.pOut [(.var "h")]),
  .expr (.pOut [(.call "all_rewrite" [(.hash [.nil, (.int 1), (.int 3), (.int 2), (.int 1)]), (.int 2)])]),
  .expr (.assign "g" (.hash [.nil, (.int 1), (.int (-1)), (.int 2), (.int 9)])),
  .expr (.pOut [(.call "none_rewrite" [(.var "g"), (.int 2)])]),
  .expr (.pOut [(.var "g")]),
  .expr (.assign "g" (.hash [.nil, (.int 3), (.int (-4)), (.int 1), (.int 7), (.int 2), (.int 9)])),
  .expr (.pOut [(.call "none_rewrite" [(.var "g"), (.int 2)])]),
  .expr (.pOut [(.var "g")]),
  .expr (.pOut [(.call "none_rewrite" [(.hash [.nil, (.int 2), (.int (-3)), (.int 1), (.int 1)]), (.int 2)])])]

end SpinelSem.FromRuby.HashEwoPredRewrite

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashEwoPredRewrite.Code

open SpinelSem

/-- `def all_rewrite(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «all_rewrite» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "h") "each_with_object" [← var "k"]) "all?" [] (blockM ["kv", "m"] ["kv", "m"] (do
    let _ ← if (← binop .lt (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 0)).truthy then (do
        dispatch call (← var "h") "[]=" [← var "m", ← lit 0]
      ) else (do
        pure .nil
      )
    binop .le (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "m")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «all_rewrite_eq» (call : Callee) : denote call HashEwoPredRewrite.«all_rewrite».body = «all_rewrite» call := by
  simp only [HashEwoPredRewrite.«all_rewrite», «all_rewrite», denote_unfold] <;> rfl

/-- `def none_rewrite(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «none_rewrite» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "h") "each_with_object" [← var "k"]) "none?" [] (blockM ["kv", "m"] ["kv", "m"] (do
    let _ ← if (← binop .lt (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 0)).truthy then (do
        dispatch call (← var "h") "[]=" [← var "m", ← lit 0]
      ) else (do
        pure .nil
      )
    binop .gt (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "m")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «none_rewrite_eq» (call : Callee) : denote call HashEwoPredRewrite.«none_rewrite».body = «none_rewrite» call := by
  simp only [HashEwoPredRewrite.«none_rewrite», «none_rewrite», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashEwoPredRewrite.Code
