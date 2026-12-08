-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_each_rev.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashEachRev

open SpinelSem

/-- `def hash_last_over(h, m)` -/
def «hash_last_over» : MethodDef where
  name := "hash_last_over"
  params := ["h", "m"]
  body := (.seq (.assign "r" (.int (-1))) (.seq (.sendBlock (.send (.var "h") "each" []) "reverse_each" [] ["k", "v"] ["k", "v"] (.ite (.binop .gt (.var "v") (.var "m")) (.seq (.assign "r" (.var "k")) (.brk .nil)) .nil)) (.var "r")))

/-- `tests/programs/hash_each_rev.rb` のプログラム全体。 -/
def program : Program := [
  .defn «hash_last_over»,
  .expr (.pOut [(.call "hash_last_over" [(.hash [.nil, (.int 1), (.int 3), (.int 2), (.int 1), (.int 3), (.int 4), (.int 4), (.int 1), (.int 5), (.int 5)]), (.int 3)])]),
  .expr (.pOut [(.call "hash_last_over" [(.hash [.nil, (.int 1), (.int 3), (.int 2), (.int 1), (.int 3), (.int 4), (.int 4), (.int 1), (.int 5), (.int 5)]), (.int 4)])]),
  .expr (.pOut [(.call "hash_last_over" [(.hash [.nil, (.int 1), (.int 3), (.int 2), (.int 1), (.int 3), (.int 4), (.int 4), (.int 1), (.int 5), (.int 5)]), (.int 5)])]),
  .expr (.pOut [(.call "hash_last_over" [(.hash [.nil]), (.int 0)])]),
  .expr (.pOut [(.call "hash_last_over" [(.hash [.nil, (.int 10), (.int 7), (.int 20), (.int 2)]), (.int 2)])])]

end SpinelSem.FromRuby.HashEachRev

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashEachRev.Code

open SpinelSem

/-- `def hash_last_over(h, m)` を翻訳した Lean のコード（引数はローカル変数 `h`, `m`）。 -/
def «hash_last_over» (call : Callee) : RubyM Value := do
  let _ ← assign "r" (← lit (-1))
  let _ ← sendBlock call (← dispatch call (← var "h") "each" []) "reverse_each" [] (blockM ["k", "v"] ["k", "v"] (do
    if (← binop .gt (← var "v") (← var "m")).truthy then
      let _ ← assign "r" (← var "k")
      breakM .nil
    else
      pure .nil
  ))
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_last_over_eq» (call : Callee) : denote call HashEachRev.«hash_last_over».body = «hash_last_over» call := by
  simp only [HashEachRev.«hash_last_over», «hash_last_over», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashEachRev.Code
