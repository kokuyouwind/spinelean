-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/deposit_total.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.DepositTotal

open SpinelSem

/-- `def deposit(n)` -/
def «deposit» : MethodDef where
  name := "deposit"
  params := ["n"]
  body := (.send (.const "$__sr_iv_total") "[]=" [(.int 0), (.binop .add (.send (.const "$__sr_iv_total") "[]" [(.int 0)]) (.var "n"))])

/-- `tests/programs/deposit_total.rb` のプログラム全体。 -/
def program : Program := [
  .expr (.seq (.constSet "$__sr_iv_total" (.arr [.nil])) (.send (.const "$__sr_iv_total") "[]=" [(.int 0), (.int 100)])),
  .defn «deposit»,
  .expr (.pOut [(.call "deposit" [(.int 30)])]),
  .expr (.call "deposit" [(.int (-50))]),
  .expr (.pOut [(.send (.const "$__sr_iv_total") "[]" [(.int 0)])])]

end SpinelSem.FromRuby.DepositTotal

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.DepositTotal.Code

open SpinelSem

/-- `def deposit(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «deposit» (call : Callee) : RubyM Value := do
  dispatch call (← constM "$__sr_iv_total") "[]=" [← lit 0, ← binop .add (← dispatch call (← constM "$__sr_iv_total") "[]" [← lit 0]) (← var "n")]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «deposit_eq» (call : Callee) : denote call DepositTotal.«deposit».body = «deposit» call := by
  simp only [DepositTotal.«deposit», «deposit», denote_unfold] <;> rfl

end SpinelSem.FromRuby.DepositTotal.Code
