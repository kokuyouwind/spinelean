-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_wi_rev.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashWiRev

open SpinelSem

/-- `def hash_wi_last_over(h, m)` -/
def «hash_wi_last_over» : MethodDef where
  name := "hash_wi_last_over"
  params := ["h", "m"]
  body := (.seq (.assign "r" (.int 0)) (.seq (.sendBlock (.send (.send (.var "h") "each" []) "with_index" [(.int 1)]) "reverse_each" [] ["kv", "i"] ["kv", "i"] (.ite (.binop .gt (.send (.var "kv") "[]" [(.int 1)]) (.var "m")) (.seq (.assign "r" (.var "i")) (.brk .nil)) .nil)) (.var "r")))

/-- `tests/programs/hash_wi_rev.rb` のプログラム全体。 -/
def program : Program := [
  .defn «hash_wi_last_over»,
  .expr (.pOut [(.call "hash_wi_last_over" [(.hash [.nil, (.int 1), (.int 3), (.int 2), (.int 1), (.int 3), (.int 4), (.int 4), (.int 1), (.int 5), (.int 5)]), (.int 3)])]),
  .expr (.pOut [(.call "hash_wi_last_over" [(.hash [.nil, (.int 1), (.int 3), (.int 2), (.int 1), (.int 3), (.int 4), (.int 4), (.int 1), (.int 5), (.int 5)]), (.int 4)])]),
  .expr (.pOut [(.call "hash_wi_last_over" [(.hash [.nil, (.int 1), (.int 3), (.int 2), (.int 1), (.int 3), (.int 4), (.int 4), (.int 1), (.int 5), (.int 5)]), (.int 5)])]),
  .expr (.pOut [(.call "hash_wi_last_over" [(.hash [.nil]), (.int 0)])]),
  .expr (.pOut [(.call "hash_wi_last_over" [(.hash [.nil, (.int 10), (.int 7), (.int 20), (.int 2)]), (.int 2)])])]

end SpinelSem.FromRuby.HashWiRev

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashWiRev.Code

open SpinelSem

/-- `def hash_wi_last_over(h, m)` を翻訳した Lean のコード（引数はローカル変数 `h`, `m`）。 -/
def «hash_wi_last_over» (call : Callee) : RubyM Value := do
  let _ ← assign "r" (← lit 0)
  let _ ← sendBlock call (← dispatch call (← dispatch call (← var "h") "each" []) "with_index" [← lit 1]) "reverse_each" [] (blockM ["kv", "i"] ["kv", "i"] (do
    if (← binop .gt (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "m")).truthy then
      let _ ← assign "r" (← var "i")
      breakM .nil
    else
      pure .nil
  ))
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_wi_last_over_eq» (call : Callee) : denote call HashWiRev.«hash_wi_last_over».body = «hash_wi_last_over» call := by
  simp only [HashWiRev.«hash_wi_last_over», «hash_wi_last_over», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashWiRev.Code
