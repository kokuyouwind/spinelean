-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/enumerator_rev_cons_next_spec.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EnumeratorRevConsNextSpec

open SpinelSem

/-- `def rev_cons_count(n, w)` -/
def «rev_cons_count» : MethodDef where
  name := "rev_cons_count"
  params := ["n", "w"]
  body := (.seq (.assign "e" (.send (.send (.send (.var "n") "times" []) "reverse_each" []) "each_cons" [(.var "w")])) (.seq (.assign "cnt" (.int 0)) (.seq (.callBlock "%loop" [] [] [] (.seq (.send (.var "e") "next" []) (.assign "cnt" (.binop .add (.var "cnt") (.int 1))))) (.var "cnt"))))

/-- `def first_rev_cons(n, w)` -/
def «first_rev_cons» : MethodDef where
  name := "first_rev_cons"
  params := ["n", "w"]
  body := (.send (.send (.send (.send (.var "n") "times" []) "reverse_each" []) "each_cons" [(.var "w")]) "next" [])

/-- `tests/programs/enumerator_rev_cons_next_spec.rb` のプログラム全体。 -/
def program : Program := [
  .defn «rev_cons_count»,
  .defn «first_rev_cons»,
  .expr (.pOut [(.call "rev_cons_count" [(.int 5), (.int 2)]), (.call "rev_cons_count" [(.int 6), (.int 6)]), (.call "rev_cons_count" [(.int 3), (.int 4)]), (.call "rev_cons_count" [(.int 0), (.int 1)]), (.call "rev_cons_count" [(.int (-2)), (.int 1)])]),
  .expr (.pOut [(.call "first_rev_cons" [(.int 5), (.int 2)]), (.call "first_rev_cons" [(.int 4), (.int 4)])])]

end SpinelSem.FromRuby.EnumeratorRevConsNextSpec

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EnumeratorRevConsNextSpec.Code

open SpinelSem

/-- `def rev_cons_count(n, w)` を翻訳した Lean のコード（引数はローカル変数 `n`, `w`）。 -/
def «rev_cons_count» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← dispatch call (← dispatch call (← var "n") "times" []) "reverse_each" []) "each_cons" [← var "w"])
  let _ ← assign "cnt" (← lit 0)
  let _ ← callBlockM call "%loop" [] (blockM [] [] (do
    let _ ← dispatch call (← var "e") "next" []
    assign "cnt" (← binop .add (← var "cnt") (← lit 1))
  ))
  var "cnt"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «rev_cons_count_eq» (call : Callee) : denote call EnumeratorRevConsNextSpec.«rev_cons_count».body = «rev_cons_count» call := by
  simp only [EnumeratorRevConsNextSpec.«rev_cons_count», «rev_cons_count», denote_unfold] <;> rfl

/-- `def first_rev_cons(n, w)` を翻訳した Lean のコード（引数はローカル変数 `n`, `w`）。 -/
def «first_rev_cons» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← dispatch call (← dispatch call (← var "n") "times" []) "reverse_each" []) "each_cons" [← var "w"]) "next" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «first_rev_cons_eq» (call : Callee) : denote call EnumeratorRevConsNextSpec.«first_rev_cons».body = «first_rev_cons» call := by
  simp only [EnumeratorRevConsNextSpec.«first_rev_cons», «first_rev_cons», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EnumeratorRevConsNextSpec.Code
