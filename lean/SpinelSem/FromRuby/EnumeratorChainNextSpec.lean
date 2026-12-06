-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/enumerator_chain_next_spec.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EnumeratorChainNextSpec

open SpinelSem

/-- `def slice_count(n, w)` -/
def «slice_count» : MethodDef where
  name := "slice_count"
  params := ["n", "w"]
  body := (.seq (.assign "e" (.send (.send (.var "n") "times" []) "each_slice" [(.var "w")])) (.seq (.assign "cnt" (.int 0)) (.seq (.callBlock "%loop" [] [] [] (.seq (.send (.var "e") "next" []) (.assign "cnt" (.binop .add (.var "cnt") (.int 1))))) (.var "cnt"))))

/-- `def first_slice(n, w)` -/
def «first_slice» : MethodDef where
  name := "first_slice"
  params := ["n", "w"]
  body := (.send (.send (.send (.var "n") "times" []) "each_slice" [(.var "w")]) "next" [])

/-- `tests/programs/enumerator_chain_next_spec.rb` のプログラム全体。 -/
def program : Program := [
  .defn «slice_count»,
  .defn «first_slice»,
  .expr (.pOut [(.call "slice_count" [(.int 5), (.int 2)]), (.call "slice_count" [(.int 6), (.int 3)]), (.call "slice_count" [(.int 0), (.int 4)]), (.call "slice_count" [(.int (-2)), (.int 1)])]),
  .expr (.pOut [(.call "first_slice" [(.int 5), (.int 2)]), (.call "first_slice" [(.int 2), (.int 7)])])]

end SpinelSem.FromRuby.EnumeratorChainNextSpec

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EnumeratorChainNextSpec.Code

open SpinelSem

/-- `def slice_count(n, w)` を翻訳した Lean のコード（引数はローカル変数 `n`, `w`）。 -/
def «slice_count» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← dispatch call (← var "n") "times" []) "each_slice" [← var "w"])
  let _ ← assign "cnt" (← lit 0)
  let _ ← callBlockM call "%loop" [] (blockM [] [] (do
    let _ ← dispatch call (← var "e") "next" []
    assign "cnt" (← binop .add (← var "cnt") (← lit 1))
  ))
  var "cnt"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «slice_count_eq» (call : Callee) : denote call EnumeratorChainNextSpec.«slice_count».body = «slice_count» call := by
  simp only [EnumeratorChainNextSpec.«slice_count», «slice_count», denote_unfold] <;> rfl

/-- `def first_slice(n, w)` を翻訳した Lean のコード（引数はローカル変数 `n`, `w`）。 -/
def «first_slice» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← dispatch call (← var "n") "times" []) "each_slice" [← var "w"]) "next" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «first_slice_eq» (call : Callee) : denote call EnumeratorChainNextSpec.«first_slice».body = «first_slice» call := by
  simp only [EnumeratorChainNextSpec.«first_slice», «first_slice», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EnumeratorChainNextSpec.Code
