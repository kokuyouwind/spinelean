-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/do_while.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.DoWhile

open SpinelSem

/-- `def num_digits(n)` -/
def «num_digits» : MethodDef where
  name := "num_digits"
  params := ["n"]
  body := (.seq (.assign "c" (.int 0)) (.seq (.doWhile (.seq (.assign "c" (.binop .add (.var "c") (.int 1))) (.assign "n" (.binop .div (.var "n") (.int 10)))) (.binop .gt (.var "n") (.int 0))) (.var "c")))

/-- `def popcount(n)` -/
def «popcount» : MethodDef where
  name := "popcount"
  params := ["n"]
  body := (.seq (.assign "s" (.int 0)) (.seq (.doWhile (.seq (.assign "s" (.binop .add (.var "s") (.binop .mod (.var "n") (.int 2)))) (.assign "n" (.binop .div (.var "n") (.int 2)))) (.notOp (.binop .eq (.var "n") (.int 0)))) (.var "s")))

/-- `def at_least_once(n)` -/
def «at_least_once» : MethodDef where
  name := "at_least_once"
  params := ["n"]
  body := (.seq (.assign "k" (.int 0)) (.seq (.doWhile (.assign "k" (.binop .add (.var "k") (.int 1))) (.binop .lt (.var "k") (.var "n"))) (.var "k")))

/-- `tests/programs/do_while.rb` のプログラム全体。 -/
def program : Program := [
  .defn «num_digits»,
  .defn «popcount»,
  .defn «at_least_once»,
  .expr (.puts [(.call "num_digits" [(.int 0)])]),
  .expr (.puts [(.call "num_digits" [(.int 7)])]),
  .expr (.puts [(.call "num_digits" [(.int 10)])]),
  .expr (.puts [(.call "num_digits" [(.int 12345)])]),
  .expr (.puts [(.call "popcount" [(.int 0)])]),
  .expr (.puts [(.call "popcount" [(.int 1)])]),
  .expr (.puts [(.call "popcount" [(.int 255)])]),
  .expr (.puts [(.call "popcount" [(.int 1024)])]),
  .expr (.puts [(.call "at_least_once" [(.int 0)])]),
  .expr (.puts [(.call "at_least_once" [(.int (-3))])]),
  .expr (.puts [(.call "at_least_once" [(.int 5)])])]

end SpinelSem.FromRuby.DoWhile

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.DoWhile.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def num_digits(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «num_digits» (call : Callee) : RubyM Value := do
  let _ ← assign "c" (← lit 0)
  let _ ← doWhileM (do
    let _ ← assign "c" (← binop .add (← var "c") (← lit 1))
    assign "n" (← binop .div (← var "n") (← lit 10))
  ) (do binop .gt (← var "n") (← lit 0))
  var "c"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «num_digits_eq» (call : Callee) : denote call DoWhile.«num_digits».body = «num_digits» call := by
  simp only [DoWhile.«num_digits», «num_digits», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def popcount(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «popcount» (call : Callee) : RubyM Value := do
  let _ ← assign "s" (← lit 0)
  let _ ← doWhileM (do
    let _ ← assign "s" (← binop .add (← var "s") (← binop .mod (← var "n") (← lit 2)))
    assign "n" (← binop .div (← var "n") (← lit 2))
  ) (do notM (← binop .eq (← var "n") (← lit 0)))
  var "s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «popcount_eq» (call : Callee) : denote call DoWhile.«popcount».body = «popcount» call := by
  simp only [DoWhile.«popcount», «popcount», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def at_least_once(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «at_least_once» (call : Callee) : RubyM Value := do
  let _ ← assign "k" (← lit 0)
  let _ ← doWhileM (do
    assign "k" (← binop .add (← var "k") (← lit 1))
  ) (do binop .lt (← var "k") (← var "n"))
  var "k"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «at_least_once_eq» (call : Callee) : denote call DoWhile.«at_least_once».body = «at_least_once» call := by
  simp only [DoWhile.«at_least_once», «at_least_once», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.DoWhile.Code
