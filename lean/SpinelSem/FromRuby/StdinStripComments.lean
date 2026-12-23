import SpinelSem.Input
import SpinelSem.RubyM
-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/stdin_strip_comments.rb（Prism → harness/ast.rb → spinel-sem lean-src）

namespace SpinelSem.FromRuby.StdinStripComments

open SpinelSem

/-- `def __sr_gets()` -/
def «__sr_gets» : MethodDef where
  name := "__sr_gets"
  params := []
  body := (.send (.const "STDIN") "shift" [])

/-- `tests/programs/stdin_strip_comments.rb` のプログラム全体。`input` は、起動したときの外の入力（引数・標準入力・環境変数）。 -/
def programWith (input : ProgramInput) : Program := [
  .defn «__sr_gets»,
  .expr (.seq (.constSet "ARGV" (.arr (input.args.map .str))) (.seq (.constSet "STDIN" (.arr ((inputLines input.stdin).map .str))) (.whileLoop (.assign "line" (.ite (.send (.const "ARGV") "empty?" []) (.call "__sr_gets" []) (.send .nil "%oom:reading the files named in ARGV" []))) (.ite (.send (.var "line") "start_with?" [(.str "#")]) .nil (.puts [(.var "line")])))))]

/-- `tests/programs/stdin_strip_comments.rb` を、引数も標準入力も環境変数もなしで起動したときのプログラム全体。 -/
def program : Program := programWith {}

end SpinelSem.FromRuby.StdinStripComments

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.StdinStripComments.Code

open SpinelSem

/-- `def __sr_gets()` を翻訳した Lean のコード（引数はローカル変数 ）。 -/
def «__sr_gets» (call : Callee) : RubyM Value := do
  dispatch call (← constM "STDIN") "shift" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_gets_eq» (call : Callee) : denote call StdinStripComments.«__sr_gets».body = «__sr_gets» call := by
  simp only [StdinStripComments.«__sr_gets», «__sr_gets», denote_unfold] <;> rfl

end SpinelSem.FromRuby.StdinStripComments.Code
