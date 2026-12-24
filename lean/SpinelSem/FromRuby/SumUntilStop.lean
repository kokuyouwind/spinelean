-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/sum_until_stop.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.SumUntilStop

open SpinelSem

/-- `def total_or_stop(xs, stop)` -/
def «total_or_stop» : MethodDef where
  name := "total_or_stop"
  params := ["xs", "stop"]
  body := (.sendBlock (.var "xs") "sum" [] ["x"] ["x"] (.seq (.ite (.binop .eq (.var "x") (.var "stop")) (.brk (.int (-1))) .nil) (.var "x")))

/-- `tests/programs/sum_until_stop.rb` のプログラム全体。 -/
def program : Program := [
  .defn «total_or_stop»,
  .expr (.pOut [(.call "total_or_stop" [(.arr [(.int 3), (.int 4), (.int 5)]), (.int 0)])]),
  .expr (.pOut [(.call "total_or_stop" [(.arr [(.int 3), (.int 0), (.int 5)]), (.int 0)])]),
  .expr (.pOut [(.call "total_or_stop" [(.arr []), (.int 0)])])]

end SpinelSem.FromRuby.SumUntilStop

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.SumUntilStop.Code

open SpinelSem

/-- `def total_or_stop(xs, stop)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `stop`）。 -/
def «total_or_stop» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "sum" [] (blockM ["x"] ["x"] (do
    let _ ← if (← binop .eq (← var "x") (← var "stop")).truthy then (do
        breakM (← lit (-1))
      ) else (do
        pure .nil
      )
    var "x"
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «total_or_stop_eq» (call : Callee) : denote call SumUntilStop.«total_or_stop».body = «total_or_stop» call := by
  simp only [SumUntilStop.«total_or_stop», «total_or_stop», denote_unfold] <;> rfl

end SpinelSem.FromRuby.SumUntilStop.Code
