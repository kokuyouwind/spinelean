import SpinelSem.Input
import SpinelSem.RubyM
-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/env_greeting.rb（Prism → harness/ast.rb → spinel-sem lean-src）

namespace SpinelSem.FromRuby.EnvGreeting

open SpinelSem

/-- `def greeting(name, loud)` -/
def «greeting» : MethodDef where
  name := "greeting"
  params := ["name", "loud"]
  body := (.ite (.var "loud") (.interp [(.str "Hello, "), (.var "name"), (.str "!!!")]) (.interp [(.str "Hello, "), (.var "name"), (.str ".")]))

/-- `tests/programs/env_greeting.rb` のプログラム全体。`input` は、起動したときの外の入力（引数・標準入力・環境変数）。 -/
def programWith (input : ProgramInput) : Program := [
  .defn «greeting»,
  .expr (.seq (.constSet "ENV" (.hash (envExprs (.str) input.env))) (.puts [(.call "greeting" [(.send (.const "ENV") "fetch" [(.str "GREET_NAME"), (.str "world")]), (.send (.const "ENV") "key?" [(.str "GREET_LOUD")])])]))]

/-- `tests/programs/env_greeting.rb` を、引数も標準入力も環境変数もなしで起動したときのプログラム全体。 -/
def program : Program := programWith {}

end SpinelSem.FromRuby.EnvGreeting

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EnvGreeting.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `def greeting(name, loud)` を翻訳した Lean のコード（引数はローカル変数 `name`, `loud`）。 -/
def «greeting» (call : Callee) : RubyM Value := do
  if (← var "loud").truthy then
    interp [← strLit "Hello, ", ← var "name", ← strLit "!!!"]
  else
    interp [← strLit "Hello, ", ← var "name", ← strLit "."]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «greeting_eq» (call : Callee) : denote call EnvGreeting.«greeting».body = «greeting» call := by
  simp only [EnvGreeting.«greeting», «greeting», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EnvGreeting.Code
