-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/int_times.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.IntTimes

open SpinelSem

/-- `def int_times(n)` -/
def «int_times» : MethodDef where
  name := "int_times"
  params := ["n"]
  body := (.seq (.assign "i" (.int 0)) (.seq (.whileLoop (.binop .lt (.var "i") (.var "n")) (.seq (.yield [(.var "i")]) (.assign "i" (.binop .add (.var "i") (.int 1))))) (.var "n")))

/-- `def first_square_over(limit)` -/
def «first_square_over» : MethodDef where
  name := "first_square_over"
  params := ["limit"]
  body := (.seq (.callBlock "int_times" [(.var "limit")] ["i"] ["i"] (.ite (.binop .gt (.binop .mul (.var "i") (.var "i")) (.var "limit")) (.ret (.var "i")) .nil)) .nil)

/-- `tests/programs/int_times.rb` のプログラム全体。 -/
def program : Program := [
  .defn «int_times»,
  .defn «first_square_over»,
  .expr (.callBlock "int_times" [(.int 3)] ["i"] ["i"] (.puts [(.var "i")])),
  .expr (.pOut [(.callBlock "int_times" [(.int 0)] ["i"] ["i"] (.puts [(.var "i")]))]),
  .expr (.pOut [(.callBlock "int_times" [(.int (-2))] ["i"] ["i"] (.puts [(.var "i")]))]),
  .expr (.assign "r" (.callBlock "int_times" [(.int 5)] ["i"] ["i"] (.seq (.ite (.send (.var "i") "odd?" []) (.next .nil) .nil) (.puts [(.binop .mul (.var "i") (.int 10))])))),
  .expr (.pOut [(.var "r")]),
  .expr (.pOut [(.callBlock "int_times" [(.int 10)] ["i"] ["i"] (.ite (.binop .eq (.var "i") (.int 4)) (.brk (.binop .mul (.var "i") (.int 100))) .nil))]),
  .expr (.pOut [(.call "first_square_over" [(.int 30)])]),
  .expr (.pOut [(.call "first_square_over" [(.int 0)])]),
  .expr (.assign "n" (.int 3)),
  .expr (.assign "c" (.int 0)),
  .expr (.callBlock "int_times" [(.var "n")] ["i"] ["i"] (.seq (.assign "n" (.int 10)) (.assign "c" (.binop .add (.var "c") (.int 1))))),
  .expr (.pOut [(.arr [(.var "n"), (.var "c")])])]

end SpinelSem.FromRuby.IntTimes

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.IntTimes.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def int_times(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «int_times» (call : Callee) : RubyM Value := do
  let _ ← assign "i" (← lit 0)
  let _ ← whileM (do binop .lt (← var "i") (← var "n")) (do
    let _ ← yieldM [← var "i"]
    assign "i" (← binop .add (← var "i") (← lit 1))
  )
  var "n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «int_times_eq» (call : Callee) : denote call IntTimes.«int_times».body = «int_times» call := by
  simp only [IntTimes.«int_times», «int_times», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def first_square_over(limit)` を翻訳した Lean のコード（引数はローカル変数 `limit`）。 -/
def «first_square_over» (call : Callee) : RubyM Value := do
  let _ ← callBlockM call "int_times" [← var "limit"] (blockM ["i"] ["i"] (do
    if (← binop .gt (← binop .mul (← var "i") (← var "i")) (← var "limit")).truthy then
      returnM (← var "i")
    else
      pure .nil
  ))
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «first_square_over_eq» (call : Callee) : denote call IntTimes.«first_square_over».body = «first_square_over» call := by
  simp only [IntTimes.«first_square_over», «first_square_over», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.IntTimes.Code
