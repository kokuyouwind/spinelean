-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/fib.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.Syntax

namespace SpinelSem.FromRuby.Fib

open SpinelSem

/-- `def fib(n)` -/
def «fib» : MethodDef where
  name := "fib"
  params := ["n"]
  body := (.ite (.binop .lt (.var "n") (.int 2)) (.var "n") (.binop .add (.call "fib" [(.binop .sub (.var "n") (.int 1))]) (.call "fib" [(.binop .sub (.var "n") (.int 2))])))

/-- `tests/programs/fib.rb` のプログラム全体。 -/
def program : Program := [
  .defn «fib»,
  .expr (.puts [(.call "fib" [(.int 20)])])]

end SpinelSem.FromRuby.Fib
