-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/swap_items.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.SwapItems

open SpinelSem

/-- `def swap(xs, i, j)` -/
def «swap» : MethodDef where
  name := "swap"
  params := ["xs", "i", "j"]
  body := (.seq (.assign "__sr_1" (.arr [(.send (.var "xs") "[]" [(.var "j")]), (.send (.var "xs") "[]" [(.var "i")])])) (.seq (.send (.var "xs") "[]=" [(.var "i"), (.send (.var "__sr_1") "[]" [(.int 0)])]) (.seq (.send (.var "xs") "[]=" [(.var "j"), (.send (.var "__sr_1") "[]" [(.int 1)])]) (.var "xs"))))

/-- `tests/programs/swap_items.rb` のプログラム全体。 -/
def program : Program := [
  .defn «swap»,
  .expr (.assign "a" (.arr [(.int 1), (.int 2), (.int 3), (.int 4)])),
  .expr (.pOut [(.call "swap" [(.var "a"), (.int 0), (.int 3)])]),
  .expr (.pOut [(.call "swap" [(.var "a"), (.int 1), (.int 1)])]),
  .expr (.pOut [(.var "a")])]

end SpinelSem.FromRuby.SwapItems

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.SwapItems.Code

open SpinelSem

/-- `def swap(xs, i, j)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `i`, `j`）。 -/
def «swap» (call : Callee) : RubyM Value := do
  let _ ← assign "__sr_1" (← arrLit [← dispatch call (← var "xs") "[]" [← var "j"], ← dispatch call (← var "xs") "[]" [← var "i"]])
  let _ ← dispatch call (← var "xs") "[]=" [← var "i", ← dispatch call (← var "__sr_1") "[]" [← lit 0]]
  let _ ← dispatch call (← var "xs") "[]=" [← var "j", ← dispatch call (← var "__sr_1") "[]" [← lit 1]]
  var "xs"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «swap_eq» (call : Callee) : denote call SwapItems.«swap».body = «swap» call := by
  simp only [SwapItems.«swap», «swap», denote_unfold] <;> rfl

end SpinelSem.FromRuby.SwapItems.Code
