-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/enumerator_rev_next_spec.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EnumeratorRevNextSpec

open SpinelSem

/-- `def rev_count(n)` -/
def «rev_count» : MethodDef where
  name := "rev_count"
  params := ["n"]
  body := (.seq (.assign "e" (.send (.send (.var "n") "times" []) "reverse_each" [])) (.seq (.assign "cnt" (.int 0)) (.seq (.callBlock "%loop" [] [] [] (.seq (.send (.var "e") "next" []) (.assign "cnt" (.binop .add (.var "cnt") (.int 1))))) (.var "cnt"))))

/-- `def first_rev(n)` -/
def «first_rev» : MethodDef where
  name := "first_rev"
  params := ["n"]
  body := (.send (.send (.send (.var "n") "times" []) "reverse_each" []) "next" [])

/-- `tests/programs/enumerator_rev_next_spec.rb` のプログラム全体。 -/
def program : Program := [
  .defn «rev_count»,
  .defn «first_rev»,
  .expr (.pOut [(.call "rev_count" [(.int 5)]), (.call "rev_count" [(.int 1)]), (.call "rev_count" [(.int 0)]), (.call "rev_count" [(.int (-3))])]),
  .expr (.pOut [(.call "first_rev" [(.int 5)]), (.call "first_rev" [(.int 1)])])]

end SpinelSem.FromRuby.EnumeratorRevNextSpec

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EnumeratorRevNextSpec.Code

open SpinelSem

/-- `def rev_count(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «rev_count» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← dispatch call (← var "n") "times" []) "reverse_each" [])
  let _ ← assign "cnt" (← lit 0)
  let _ ← callBlockM call "%loop" [] (blockM [] [] (do
    let _ ← dispatch call (← var "e") "next" []
    assign "cnt" (← binop .add (← var "cnt") (← lit 1))
  ))
  var "cnt"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «rev_count_eq» (call : Callee) : denote call EnumeratorRevNextSpec.«rev_count».body = «rev_count» call := by
  simp only [EnumeratorRevNextSpec.«rev_count», «rev_count», denote_unfold] <;> rfl

/-- `def first_rev(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «first_rev» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← dispatch call (← var "n") "times" []) "reverse_each" []) "next" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «first_rev_eq» (call : Callee) : denote call EnumeratorRevNextSpec.«first_rev».body = «first_rev» call := by
  simp only [EnumeratorRevNextSpec.«first_rev», «first_rev», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EnumeratorRevNextSpec.Code
