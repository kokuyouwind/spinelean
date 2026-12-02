-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/retry_attempts.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RetryAttempts

open SpinelSem

/-- `def flaky(k, n)` -/
def «flaky» : MethodDef where
  name := "flaky"
  params := ["k", "n"]
  body := (.seq (.ite (.binop .lt (.var "k") (.var "n")) (.raiseC "ArgumentError" (.str "not yet")) .nil) (.var "k"))

/-- `def attempts(n, limit)` -/
def «attempts» : MethodDef where
  name := "attempts"
  params := ["n", "limit"]
  body := (.seq (.assign "tries" (.int 0)) (.rescueEx (.seq (.assign "tries" (.binop .add (.var "tries") (.int 1))) (.call "flaky" [(.var "tries"), (.var "n")])) [{ classes := ["ArgumentError"], var := none }] [(.seq (.ite (.binop .lt (.var "tries") (.var "limit")) .retry .nil) (.int (-1)))] (.var "tries") true))

/-- `tests/programs/retry_attempts.rb` のプログラム全体。 -/
def program : Program := [
  .defn «flaky»,
  .defn «attempts»,
  .expr (.puts [(.call "attempts" [(.int 1), (.int 3)])]),
  .expr (.puts [(.call "attempts" [(.int 3), (.int 3)])]),
  .expr (.puts [(.call "attempts" [(.int 4), (.int 3)])]),
  .expr (.puts [(.call "attempts" [(.int 0), (.int 1)])]),
  .expr (.puts [(.call "attempts" [(.int 5), (.int 10)])])]

end SpinelSem.FromRuby.RetryAttempts

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RetryAttempts.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def flaky(k, n)` を翻訳した Lean のコード（引数はローカル変数 `k`, `n`）。 -/
def «flaky» (call : Callee) : RubyM Value := do
  let _ ← if (← binop .lt (← var "k") (← var "n")).truthy then (do
      raiseCM "ArgumentError" (← strLit "not yet")
    ) else (do
      pure .nil
    )
  var "k"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «flaky_eq» (call : Callee) : denote call RetryAttempts.«flaky».body = «flaky» call := by
  simp only [RetryAttempts.«flaky», «flaky», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def attempts(n, limit)` を翻訳した Lean のコード（引数はローカル変数 `n`, `limit`）。 -/
def «attempts» (call : Callee) : RubyM Value := do
  let _ ← assign "tries" (← lit 0)
  rescueExM (do
    let _ ← assign "tries" (← binop .add (← var "tries") (← lit 1))
    call "flaky" [← var "tries", ← var "n"]
  ) [{ classes := ["ArgumentError"], var := none }] [
    (do
      let _ ← if (← binop .lt (← var "tries") (← var "limit")).truthy then (do
          retryM
        ) else (do
          pure .nil
        )
      lit (-1)
    )] (do
    var "tries"
  ) true

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «attempts_eq» (call : Callee) : denote call RetryAttempts.«attempts».body = «attempts» call := by
  simp only [RetryAttempts.«attempts», «attempts», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.RetryAttempts.Code
