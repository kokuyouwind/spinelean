-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/meter_status.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.MeterStatus

open SpinelSem

/-- `def status(reading, limit)` -/
def «status» : MethodDef where
  name := "status"
  params := ["reading", "limit"]
  body := (.seq (.assign "order" (.send (.var "reading") "<=>" [(.var "limit")])) (.ite (.isA (.var "order") "NilClass") (.sym "unknown") (.ite (.binop .gt (.var "order") (.int 0)) (.sym "over") (.sym "ok"))))

/-- `tests/programs/meter_status.rb` のプログラム全体。 -/
def program : Program := [
  .defn «status»,
  .expr (.pOut [(.call "status" [(.float 35 (-1)), (.float 30 (-1))]), (.call "status" [(.float 25 (-1)), (.float 30 (-1))]), (.call "status" [(.float 25 (-1)), .nil]), (.call "status" [(.float 25 (-1)), (.str "none")])])]

end SpinelSem.FromRuby.MeterStatus

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.MeterStatus.Code

open SpinelSem

/-- `def status(reading, limit)` を翻訳した Lean のコード（引数はローカル変数 `reading`, `limit`）。 -/
def «status» (call : Callee) : RubyM Value := do
  let _ ← assign "order" (← dispatch call (← var "reading") "<=>" [← var "limit"])
  if (← isAM "NilClass" (← var "order")).truthy then
    symLit "unknown"
  else
    if (← binop .gt (← var "order") (← lit 0)).truthy then
      symLit "over"
    else
      symLit "ok"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «status_eq» (call : Callee) : denote call MeterStatus.«status».body = «status» call := by
  simp only [MeterStatus.«status», «status», denote_unfold] <;> rfl

end SpinelSem.FromRuby.MeterStatus.Code
