-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/common_divisor.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.CommonDivisor

open SpinelSem

/-- `def common_divisor(xs)` -/
def «common_divisor» : MethodDef where
  name := "common_divisor"
  params := ["xs"]
  body := (.sendBlock (.var "xs") "inject" [(.int 0)] ["__sr_1", "__sr_2"] ["__sr_1", "__sr_2"] (.send (.var "__sr_1") "gcd" [(.var "__sr_2")]))

/-- `tests/programs/common_divisor.rb` のプログラム全体。 -/
def program : Program := [
  .defn «common_divisor»,
  .expr (.pOut [(.call "common_divisor" [(.arr [(.int 12), (.int 18), (.int 30)])])]),
  .expr (.pOut [(.call "common_divisor" [(.arr [(.int (-4)), (.int 6)])])]),
  .expr (.pOut [(.call "common_divisor" [(.arr [])])])]

end SpinelSem.FromRuby.CommonDivisor

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.CommonDivisor.Code

open SpinelSem

/-- `def common_divisor(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «common_divisor» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "inject" [← lit 0] (blockM ["__sr_1", "__sr_2"] ["__sr_1", "__sr_2"] (do
    dispatch call (← var "__sr_1") "gcd" [← var "__sr_2"]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «common_divisor_eq» (call : Callee) : denote call CommonDivisor.«common_divisor».body = «common_divisor» call := by
  simp only [CommonDivisor.«common_divisor», «common_divisor», denote_unfold] <;> rfl

end SpinelSem.FromRuby.CommonDivisor.Code
