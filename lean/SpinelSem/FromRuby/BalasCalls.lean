-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/balas_add/calls.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.BalasCalls

open SpinelSem

/-- `def twice(s)` -/
def «twice» : MethodDef where
  name := "twice"
  params := ["s"]
  body := (.binop .add (.var "s") (.var "s"))

/-- `def big(n)` -/
def «big» : MethodDef where
  name := "big"
  params := ["n"]
  body := (.binop .mul (.var "n") (.int 4))

/-- `tests/balas_add/calls.rb` のプログラム全体。 -/
def program : Program := [
  .defn «twice»,
  .defn «big»,
  .expr (.puts [(.call "twice" [(.str "ab")])]),
  .expr (.puts [(.call "big" [(.int 5)])])]

end SpinelSem.FromRuby.BalasCalls

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.BalasCalls.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `def twice(s)` を翻訳した Lean のコード（引数はローカル変数 `s`）。 -/
def «twice» (call : Callee) : RubyM Value := do
  binop .add (← var "s") (← var "s")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «twice_eq» (call : Callee) : denote call BalasCalls.«twice».body = «twice» call := by
  simp only [BalasCalls.«twice», «twice», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `def big(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «big» (call : Callee) : RubyM Value := do
  binop .mul (← var "n") (← lit 4)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «big_eq» (call : Callee) : denote call BalasCalls.«big».body = «big» call := by
  simp only [BalasCalls.«big», «big», denote_unfold] <;> rfl

end SpinelSem.FromRuby.BalasCalls.Code
