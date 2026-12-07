-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/enumerator_rev_chain_next_spec.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EnumeratorRevChainNextSpec

open SpinelSem

/-- `def rev_slice_count(n, w)` -/
def «rev_slice_count» : MethodDef where
  name := "rev_slice_count"
  params := ["n", "w"]
  body := (.seq (.assign "e" (.send (.send (.send (.var "n") "times" []) "reverse_each" []) "each_slice" [(.var "w")])) (.seq (.assign "cnt" (.int 0)) (.seq (.callBlock "%loop" [] [] [] (.seq (.send (.var "e") "next" []) (.assign "cnt" (.binop .add (.var "cnt") (.int 1))))) (.var "cnt"))))

/-- `def first_rev_slice(n, w)` -/
def «first_rev_slice» : MethodDef where
  name := "first_rev_slice"
  params := ["n", "w"]
  body := (.send (.send (.send (.send (.var "n") "times" []) "reverse_each" []) "each_slice" [(.var "w")]) "next" [])

/-- `tests/programs/enumerator_rev_chain_next_spec.rb` のプログラム全体。 -/
def program : Program := [
  .defn «rev_slice_count»,
  .defn «first_rev_slice»,
  .expr (.pOut [(.call "rev_slice_count" [(.int 5), (.int 2)]), (.call "rev_slice_count" [(.int 6), (.int 3)]), (.call "rev_slice_count" [(.int 0), (.int 4)]), (.call "rev_slice_count" [(.int (-2)), (.int 1)])]),
  .expr (.pOut [(.call "first_rev_slice" [(.int 5), (.int 2)]), (.call "first_rev_slice" [(.int 2), (.int 7)])])]

end SpinelSem.FromRuby.EnumeratorRevChainNextSpec

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EnumeratorRevChainNextSpec.Code

open SpinelSem

/-- `def rev_slice_count(n, w)` を翻訳した Lean のコード（引数はローカル変数 `n`, `w`）。 -/
def «rev_slice_count» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← dispatch call (← dispatch call (← var "n") "times" []) "reverse_each" []) "each_slice" [← var "w"])
  let _ ← assign "cnt" (← lit 0)
  let _ ← callBlockM call "%loop" [] (blockM [] [] (do
    let _ ← dispatch call (← var "e") "next" []
    assign "cnt" (← binop .add (← var "cnt") (← lit 1))
  ))
  var "cnt"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «rev_slice_count_eq» (call : Callee) : denote call EnumeratorRevChainNextSpec.«rev_slice_count».body = «rev_slice_count» call := by
  simp only [EnumeratorRevChainNextSpec.«rev_slice_count», «rev_slice_count», denote_unfold] <;> rfl

/-- `def first_rev_slice(n, w)` を翻訳した Lean のコード（引数はローカル変数 `n`, `w`）。 -/
def «first_rev_slice» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← dispatch call (← dispatch call (← var "n") "times" []) "reverse_each" []) "each_slice" [← var "w"]) "next" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «first_rev_slice_eq» (call : Callee) : denote call EnumeratorRevChainNextSpec.«first_rev_slice».body = «first_rev_slice» call := by
  simp only [EnumeratorRevChainNextSpec.«first_rev_slice», «first_rev_slice», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EnumeratorRevChainNextSpec.Code
