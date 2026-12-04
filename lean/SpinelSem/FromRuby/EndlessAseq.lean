-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/endless_aseq.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EndlessAseq

open SpinelSem

/-- `def next_next_peek(a, s)` -/
def «next_next_peek» : MethodDef where
  name := "next_next_peek"
  params := ["a", "s"]
  body := (.seq (.assign "e" (.send (.var "a") "step" [.nil, (.var "s")])) (.seq (.assign "x" (.send (.var "e") "next" [])) (.seq (.assign "y" (.send (.var "e") "next" [])) (.seq (.assign "z" (.send (.var "e") "peek" [])) (.arr [(.var "x"), (.var "y"), (.var "z")])))))

/-- `def first_sum(a, s, k)` -/
def «first_sum» : MethodDef where
  name := "first_sum"
  params := ["a", "s", "k"]
  body := (.send (.send (.send (.var "a") "step" [.nil, (.var "s")]) "first" [(.var "k")]) "sum" [])

/-- `tests/programs/endless_aseq.rb` のプログラム全体。 -/
def program : Program := [
  .defn «next_next_peek»,
  .defn «first_sum»,
  .expr (.pOut [(.call "next_next_peek" [(.int 1), (.int 3)])]),
  .expr (.pOut [(.call "next_next_peek" [(.int 10), (.int (-4))])]),
  .expr (.pOut [(.call "next_next_peek" [(.int 0), (.int 1)])]),
  .expr (.pOut [(.call "first_sum" [(.int 1), (.int 2), (.int 5)])]),
  .expr (.pOut [(.call "first_sum" [(.int (-3)), (.int 5), (.int 1)])]),
  .expr (.pOut [(.call "first_sum" [(.int 7), (.int (-1)), (.int 3)])]),
  .expr (.assign "e" (.send (.int 4) "step" [.nil, (.int 2)])),
  .expr (.pOut [(.send (.var "e") "next" [])]),
  .expr (.pOut [(.send (.var "e") "peek" [])]),
  .expr (.pOut [(.send (.var "e") "next" [])]),
  .expr (.pOut [(.send (.var "e") "first" [(.int 2)])]),
  .expr (.pOut [(.send (.var "e") "next" [])]),
  .expr (.pOut [(.send (.send (.int 1) "step" []) "first" [(.int 3)])])]

end SpinelSem.FromRuby.EndlessAseq

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EndlessAseq.Code

open SpinelSem

/-- `def next_next_peek(a, s)` を翻訳した Lean のコード（引数はローカル変数 `a`, `s`）。 -/
def «next_next_peek» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← var "a") "step" [.nil, ← var "s"])
  let _ ← assign "x" (← dispatch call (← var "e") "next" [])
  let _ ← assign "y" (← dispatch call (← var "e") "next" [])
  let _ ← assign "z" (← dispatch call (← var "e") "peek" [])
  arrLit [← var "x", ← var "y", ← var "z"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «next_next_peek_eq» (call : Callee) : denote call EndlessAseq.«next_next_peek».body = «next_next_peek» call := by
  simp only [EndlessAseq.«next_next_peek», «next_next_peek», denote_unfold] <;> rfl

/-- `def first_sum(a, s, k)` を翻訳した Lean のコード（引数はローカル変数 `a`, `s`, `k`）。 -/
def «first_sum» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← dispatch call (← var "a") "step" [.nil, ← var "s"]) "first" [← var "k"]) "sum" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «first_sum_eq» (call : Callee) : denote call EndlessAseq.«first_sum».body = «first_sum» call := by
  simp only [EndlessAseq.«first_sum», «first_sum», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EndlessAseq.Code
