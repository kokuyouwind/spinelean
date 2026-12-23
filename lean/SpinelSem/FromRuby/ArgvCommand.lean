import SpinelSem.Syntax
-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/argv_command.rb（Prism → harness/ast.rb → spinel-sem lean-src）

namespace SpinelSem.FromRuby.ArgvCommand

open SpinelSem


/-- `tests/programs/argv_command.rb` のプログラム全体。`args` は、起動のときに渡した引数の列（`ARGV`）。 -/
def programWith (args : List String) : Program := [
  .expr (.seq (.constSet "ARGV" (.arr (args.map .str))) (.ite (.send (.const "ARGV") "empty?" []) (.puts [(.str "usage: argv_command [-c] WORD...")]) (.ite (.binop .eq (.send (.const "ARGV") "first" []) (.str "-c")) (.seq (.send (.const "ARGV") "shift" []) (.puts [(.send (.const "ARGV") "size" [])])) (.sendBlock (.const "ARGV") "each" [] ["a"] ["a"] (.puts [(.var "a")])))))]

/-- `tests/programs/argv_command.rb` を引数なしで起動したときのプログラム全体。 -/
def program : Program := programWith []

end SpinelSem.FromRuby.ArgvCommand

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArgvCommand.Code

open SpinelSem


end SpinelSem.FromRuby.ArgvCommand.Code
