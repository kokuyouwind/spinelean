-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/fib.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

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

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.Fib.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def fib(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «fib» (call : Callee) : RubyM Value := do
  if (← binop .lt (← var "n") (← lit 2)).truthy then
    var "n"
  else
    binop .add (← call "fib" [← binop .sub (← var "n") (← lit 1)]) (← call "fib" [← binop .sub (← var "n") (← lit 2)])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «fib_eq» (call : Callee) : denote call Fib.«fib».body = «fib» call := by
  simp only [Fib.«fib», «fib», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.Fib.Code
