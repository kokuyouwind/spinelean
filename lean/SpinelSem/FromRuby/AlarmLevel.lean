-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/alarm_level.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.AlarmLevel

open SpinelSem

/-- `def level(n)` -/
def «level» : MethodDef where
  name := "level"
  params := ["n"]
  body := (.ite (.binop .gt (.var "n") (.int 9)) (.send .nil "%oom:Kernel method system without a receiver" []) (.binop .mul (.var "n") (.int 2)))

/-- `tests/programs/alarm_level.rb` のプログラム全体。 -/
def program : Program := [
  .defn «level»,
  .expr (.puts [(.call "level" [(.int 3)])]),
  .expr (.puts [(.call "level" [(.int 9)])])]

end SpinelSem.FromRuby.AlarmLevel

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.AlarmLevel.Code

open SpinelSem

/-- `def level(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «level» (call : Callee) : RubyM Value := do
  if (← binop .gt (← var "n") (← lit 9)).truthy then
    dispatch call .nil "%oom:Kernel method system without a receiver" []
  else
    binop .mul (← var "n") (← lit 2)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «level_eq» (call : Callee) : denote call AlarmLevel.«level».body = «level» call := by
  simp only [AlarmLevel.«level», «level», denote_unfold] <;> rfl

end SpinelSem.FromRuby.AlarmLevel.Code
