-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_ewo_any_restore.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashEwoAnyRestore

open SpinelSem

/-- `def any_then_add(h, k)` -/
def «any_then_add» : MethodDef where
  name := "any_then_add"
  params := ["h", "k"]
  body := (.seq (.assign "found" (.sendBlock (.send (.var "h") "each_with_object" [(.var "k")]) "any?" [] ["kv", "m"] ["kv", "m"] (.binop .gt (.send (.var "kv") "[]" [(.int 1)]) (.var "m")))) (.seq (.send (.var "h") "[]=" [(.var "k"), (.int 0)]) (.var "found")))

/-- `tests/programs/hash_ewo_any_restore.rb` のプログラム全体。 -/
def program : Program := [
  .defn «any_then_add»,
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 1), (.int 3), (.int 7)])),
  .expr (.pOut [(.call "any_then_add" [(.var "h"), (.int 6)])]),
  .expr (.pOut [(.send (.var "h") "size" [])]),
  .expr (.pOut [(.call "any_then_add" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 1)]), (.int 6)])]),
  .expr (.pOut [(.call "any_then_add" [(.hash [.nil]), (.int 0)])])]

end SpinelSem.FromRuby.HashEwoAnyRestore

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashEwoAnyRestore.Code

open SpinelSem

/-- `def any_then_add(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «any_then_add» (call : Callee) : RubyM Value := do
  let _ ← assign "found" (← sendBlock call (← dispatch call (← var "h") "each_with_object" [← var "k"]) "any?" [] (blockM ["kv", "m"] ["kv", "m"] (do
    binop .gt (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "m")
  )))
  let _ ← dispatch call (← var "h") "[]=" [← var "k", ← lit 0]
  var "found"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «any_then_add_eq» (call : Callee) : denote call HashEwoAnyRestore.«any_then_add».body = «any_then_add» call := by
  simp only [HashEwoAnyRestore.«any_then_add», «any_then_add», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashEwoAnyRestore.Code
