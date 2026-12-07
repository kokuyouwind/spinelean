-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/enumerator_rev_rev_next_spec.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EnumeratorRevRevNextSpec

open SpinelSem

/-- `def rev_rev_count(n)` -/
def «rev_rev_count» : MethodDef where
  name := "rev_rev_count"
  params := ["n"]
  body := (.seq (.assign "e" (.send (.send (.send (.var "n") "times" []) "reverse_each" []) "reverse_each" [])) (.seq (.assign "cnt" (.int 0)) (.seq (.callBlock "%loop" [] [] [] (.seq (.send (.var "e") "next" []) (.assign "cnt" (.binop .add (.var "cnt") (.int 1))))) (.var "cnt"))))

/-- `def rev_rev_last(n)` -/
def «rev_rev_last» : MethodDef where
  name := "rev_rev_last"
  params := ["n"]
  body := (.seq (.assign "e" (.send (.send (.send (.var "n") "times" []) "reverse_each" []) "reverse_each" [])) (.seq (.assign "x" .nil) (.seq (.callBlock "%loop" [] [] [] (.assign "x" (.send (.var "e") "next" []))) (.var "x"))))

/-- `tests/programs/enumerator_rev_rev_next_spec.rb` のプログラム全体。 -/
def program : Program := [
  .defn «rev_rev_count»,
  .defn «rev_rev_last»,
  .expr (.pOut [(.call "rev_rev_count" [(.int 5)]), (.call "rev_rev_count" [(.int 1)]), (.call "rev_rev_count" [(.int 0)]), (.call "rev_rev_count" [(.int (-3))])]),
  .expr (.pOut [(.call "rev_rev_last" [(.int 5)]), (.call "rev_rev_last" [(.int 1)]), (.call "rev_rev_last" [(.int 0)])])]

end SpinelSem.FromRuby.EnumeratorRevRevNextSpec

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EnumeratorRevRevNextSpec.Code

open SpinelSem

/-- `def rev_rev_count(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «rev_rev_count» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← dispatch call (← dispatch call (← var "n") "times" []) "reverse_each" []) "reverse_each" [])
  let _ ← assign "cnt" (← lit 0)
  let _ ← callBlockM call "%loop" [] (blockM [] [] (do
    let _ ← dispatch call (← var "e") "next" []
    assign "cnt" (← binop .add (← var "cnt") (← lit 1))
  ))
  var "cnt"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «rev_rev_count_eq» (call : Callee) : denote call EnumeratorRevRevNextSpec.«rev_rev_count».body = «rev_rev_count» call := by
  simp only [EnumeratorRevRevNextSpec.«rev_rev_count», «rev_rev_count», denote_unfold] <;> rfl

/-- `def rev_rev_last(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «rev_rev_last» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← dispatch call (← dispatch call (← var "n") "times" []) "reverse_each" []) "reverse_each" [])
  let _ ← assign "x" .nil
  let _ ← callBlockM call "%loop" [] (blockM [] [] (do
    assign "x" (← dispatch call (← var "e") "next" [])
  ))
  var "x"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «rev_rev_last_eq» (call : Callee) : denote call EnumeratorRevRevNextSpec.«rev_rev_last».body = «rev_rev_last» call := by
  simp only [EnumeratorRevRevNextSpec.«rev_rev_last», «rev_rev_last», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EnumeratorRevRevNextSpec.Code
