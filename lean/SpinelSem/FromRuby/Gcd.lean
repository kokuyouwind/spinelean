-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/gcd.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.Syntax

namespace SpinelSem.FromRuby.Gcd

open SpinelSem

/-- `def gcd(a, b)` -/
def «gcd» : MethodDef where
  name := "gcd"
  params := ["a", "b"]
  body := (.ite (.binop .eq (.var "b") (.int 0)) (.var "a") (.call "gcd" [(.var "b"), (.binop .mod (.var "a") (.var "b"))]))

/-- `tests/programs/gcd.rb` のプログラム全体。 -/
def program : Program := [
  .defn «gcd»,
  .expr (.puts [(.call "gcd" [(.int 48), (.int 18)])]),
  .expr (.puts [(.call "gcd" [(.int 1071), (.int 462)])])]

end SpinelSem.FromRuby.Gcd
