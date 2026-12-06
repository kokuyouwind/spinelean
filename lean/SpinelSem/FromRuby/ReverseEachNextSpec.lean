-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/reverse_each_next_spec.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ReverseEachNextSpec

open SpinelSem

/-- `def read_after_pop(xs)` -/
def «read_after_pop» : MethodDef where
  name := "read_after_pop"
  params := ["xs"]
  body := (.seq (.assign "e" (.send (.var "xs") "reverse_each" [])) (.seq (.assign "a" (.send (.var "e") "next" [])) (.seq (.send (.var "xs") "pop" []) (.seq (.send (.var "xs") "pop" []) (.seq (.assign "b" (.send (.var "e") "next" [])) (.arr [(.var "a"), (.var "b")]))))))

/-- `tests/programs/reverse_each_next_spec.rb` のプログラム全体。 -/
def program : Program := [
  .defn «read_after_pop»,
  .expr (.pOut [(.call "read_after_pop" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4), (.int 5)])])]),
  .expr (.pOut [(.call "read_after_pop" [(.arr [(.int 7), (.int 8), (.int 9)])])])]

end SpinelSem.FromRuby.ReverseEachNextSpec

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ReverseEachNextSpec.Code

open SpinelSem

/-- `def read_after_pop(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «read_after_pop» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← var "xs") "reverse_each" [])
  let _ ← assign "a" (← dispatch call (← var "e") "next" [])
  let _ ← dispatch call (← var "xs") "pop" []
  let _ ← dispatch call (← var "xs") "pop" []
  let _ ← assign "b" (← dispatch call (← var "e") "next" [])
  arrLit [← var "a", ← var "b"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «read_after_pop_eq» (call : Callee) : denote call ReverseEachNextSpec.«read_after_pop».body = «read_after_pop» call := by
  simp only [ReverseEachNextSpec.«read_after_pop», «read_after_pop», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ReverseEachNextSpec.Code
