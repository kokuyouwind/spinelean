-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/even_odd.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EvenOdd

open SpinelSem

/-- `def even?(n)` -/
def «even?» : MethodDef where
  name := "even?"
  params := ["n"]
  body := (.ite (.binop .eq (.var "n") (.int 0)) (.bool true) (.call "odd?" [(.binop .sub (.var "n") (.int 1))]))

/-- `def odd?(n)` -/
def «odd?» : MethodDef where
  name := "odd?"
  params := ["n"]
  body := (.ite (.binop .eq (.var "n") (.int 0)) (.bool false) (.call "even?" [(.binop .sub (.var "n") (.int 1))]))

/-- `tests/programs/even_odd.rb` のプログラム全体。 -/
def program : Program := [
  .defn «even?»,
  .defn «odd?»,
  .expr (.puts [(.call "even?" [(.int 10)])]),
  .expr (.puts [(.call "odd?" [(.int 10)])]),
  .expr (.puts [(.call "odd?" [(.int 7)])])]

end SpinelSem.FromRuby.EvenOdd

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EvenOdd.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def even?(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «even?» (call : Callee) : RubyM Value := do
  if (← binop .eq (← var "n") (← lit 0)).truthy then
    pure (.bool true)
  else
    call "odd?" [← binop .sub (← var "n") (← lit 1)]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «even?_eq» (call : Callee) : denote call EvenOdd.«even?».body = «even?» call := by
  simp only [EvenOdd.«even?», «even?», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def odd?(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «odd?» (call : Callee) : RubyM Value := do
  if (← binop .eq (← var "n") (← lit 0)).truthy then
    pure (.bool false)
  else
    call "even?" [← binop .sub (← var "n") (← lit 1)]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «odd?_eq» (call : Callee) : denote call EvenOdd.«odd?».body = «odd?» call := by
  simp only [EvenOdd.«odd?», «odd?», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.EvenOdd.Code
