-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/enumerator_rev_deep_next_spec.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EnumeratorRevDeepNextSpec

open SpinelSem

/-- `def rev3_count(n)` -/
def «rev3_count» : MethodDef where
  name := "rev3_count"
  params := ["n"]
  body := (.seq (.assign "e" (.send (.send (.send (.send (.var "n") "times" []) "reverse_each" []) "reverse_each" []) "reverse_each" [])) (.seq (.assign "cnt" (.int 0)) (.seq (.callBlock "%loop" [] [] [] (.seq (.send (.var "e") "next" []) (.assign "cnt" (.binop .add (.var "cnt") (.int 1))))) (.var "cnt"))))

/-- `def rev3_last(n)` -/
def «rev3_last» : MethodDef where
  name := "rev3_last"
  params := ["n"]
  body := (.seq (.assign "e" (.send (.send (.send (.send (.var "n") "times" []) "reverse_each" []) "reverse_each" []) "reverse_each" [])) (.seq (.assign "x" .nil) (.seq (.callBlock "%loop" [] [] [] (.assign "x" (.send (.var "e") "next" []))) (.var "x"))))

/-- `tests/programs/enumerator_rev_deep_next_spec.rb` のプログラム全体。 -/
def program : Program := [
  .defn «rev3_count»,
  .defn «rev3_last»,
  .expr (.pOut [(.call "rev3_count" [(.int 5)]), (.call "rev3_count" [(.int 1)]), (.call "rev3_count" [(.int 0)]), (.call "rev3_count" [(.int (-3))])]),
  .expr (.pOut [(.call "rev3_last" [(.int 5)]), (.call "rev3_last" [(.int 1)]), (.call "rev3_last" [(.int 0)])])]

end SpinelSem.FromRuby.EnumeratorRevDeepNextSpec

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EnumeratorRevDeepNextSpec.Code

open SpinelSem

/-- `def rev3_count(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «rev3_count» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← dispatch call (← dispatch call (← dispatch call (← var "n") "times" []) "reverse_each" []) "reverse_each" []) "reverse_each" [])
  let _ ← assign "cnt" (← lit 0)
  let _ ← callBlockM call "%loop" [] (blockM [] [] (do
    let _ ← dispatch call (← var "e") "next" []
    assign "cnt" (← binop .add (← var "cnt") (← lit 1))
  ))
  var "cnt"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «rev3_count_eq» (call : Callee) : denote call EnumeratorRevDeepNextSpec.«rev3_count».body = «rev3_count» call := by
  simp only [EnumeratorRevDeepNextSpec.«rev3_count», «rev3_count», denote_unfold] <;> rfl

/-- `def rev3_last(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «rev3_last» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← dispatch call (← dispatch call (← dispatch call (← var "n") "times" []) "reverse_each" []) "reverse_each" []) "reverse_each" [])
  let _ ← assign "x" .nil
  let _ ← callBlockM call "%loop" [] (blockM [] [] (do
    assign "x" (← dispatch call (← var "e") "next" [])
  ))
  var "x"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «rev3_last_eq» (call : Callee) : denote call EnumeratorRevDeepNextSpec.«rev3_last».body = «rev3_last» call := by
  simp only [EnumeratorRevDeepNextSpec.«rev3_last», «rev3_last», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EnumeratorRevDeepNextSpec.Code
