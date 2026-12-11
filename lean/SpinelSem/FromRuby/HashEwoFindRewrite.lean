-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_ewo_find_rewrite.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashEwoFindRewrite

open SpinelSem

/-- `def find_rewrite(h, k)` -/
def «find_rewrite» : MethodDef where
  name := "find_rewrite"
  params := ["h", "k"]
  body := (.sendBlock (.send (.var "h") "each_with_object" [(.var "k")]) "find" [] ["kv", "m"] ["kv", "m"] (.seq (.ite (.binop .lt (.send (.var "kv") "[]" [(.int 1)]) (.int 0)) (.send (.var "h") "[]=" [(.var "m"), (.int 0)]) .nil) (.binop .gt (.send (.var "kv") "[]" [(.int 1)]) (.var "m"))))

/-- `tests/programs/hash_ewo_find_rewrite.rb` のプログラム全体。 -/
def program : Program := [
  .defn «find_rewrite»,
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int (-1)), (.int 3), (.int 1), (.int 2), (.int 9)])),
  .expr (.pOut [(.call "find_rewrite" [(.var "h"), (.int 2)])]),
  .expr (.pOut [(.var "h")]),
  .expr (.assign "h" (.hash [.nil, (.int 3), (.int 1), (.int 2), (.int 9), (.int 1), (.int (-1))])),
  .expr (.pOut [(.call "find_rewrite" [(.var "h"), (.int 2)])]),
  .expr (.pOut [(.var "h")]),
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int (-1)), (.int 2), (.int 9), (.int 3), (.int 5)])),
  .expr (.pOut [(.call "find_rewrite" [(.var "h"), (.int 2)])]),
  .expr (.pOut [(.var "h")]),
  .expr (.pOut [(.call "find_rewrite" [(.hash [.nil, (.int 2), (.int (-5)), (.int 1), (.int 1)]), (.int 2)])])]

end SpinelSem.FromRuby.HashEwoFindRewrite

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashEwoFindRewrite.Code

open SpinelSem

/-- `def find_rewrite(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «find_rewrite» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "h") "each_with_object" [← var "k"]) "find" [] (blockM ["kv", "m"] ["kv", "m"] (do
    let _ ← if (← binop .lt (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 0)).truthy then (do
        dispatch call (← var "h") "[]=" [← var "m", ← lit 0]
      ) else (do
        pure .nil
      )
    binop .gt (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "m")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «find_rewrite_eq» (call : Callee) : denote call HashEwoFindRewrite.«find_rewrite».body = «find_rewrite» call := by
  simp only [HashEwoFindRewrite.«find_rewrite», «find_rewrite», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashEwoFindRewrite.Code
