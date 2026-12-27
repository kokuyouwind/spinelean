-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/worker_kind.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.Input

namespace SpinelSem.FromRuby.WorkerKind

open SpinelSem

/-- `def worker(engine)` -/
def «worker» : MethodDef where
  name := "worker"
  params := ["engine"]
  body := (.ite (.binop .eq (.var "engine") (.str "jruby")) (.str "thread") (.str "fork"))

/-- `tests/programs/worker_kind.rb` のプログラム全体。`input` は、起動したときの外の入力（引数・標準入力・環境変数・処理系の名前や版）。 -/
def programWith (input : ProgramInput) : Program := [
  .expr (.seq (.constSet "$%ruby" (.arr (input.ruby.map .str))) (.constSet "RUBY_ENGINE" (.send .nil "%conv" [(.str "%freeze_q"), (.orOp (.send (.const "$%ruby") "[]" [(.int 0)]) (.send .nil "%oom:RUBY_ENGINE without the name of the Ruby" []))]))),
  .defn «worker»,
  .expr (.puts [(.call "worker" [(.const "RUBY_ENGINE")])])]

/-- `tests/programs/worker_kind.rb` を、引数も標準入力も環境変数もなしで、CRuby 4.0.4 の名前と版だけを渡して起動したときのプログラム全体。 -/
def program : Program := programWith { ruby := ["ruby", "4.0.4"] }

end SpinelSem.FromRuby.WorkerKind

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.WorkerKind.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `def worker(engine)` を翻訳した Lean のコード（引数はローカル変数 `engine`）。 -/
def «worker» (call : Callee) : RubyM Value := do
  if (← binop .eq (← var "engine") (← strLit "jruby")).truthy then
    strLit "thread"
  else
    strLit "fork"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «worker_eq» (call : Callee) : denote call WorkerKind.«worker».body = «worker» call := by
  simp only [WorkerKind.«worker», «worker», denote_unfold] <;> rfl

end SpinelSem.FromRuby.WorkerKind.Code
