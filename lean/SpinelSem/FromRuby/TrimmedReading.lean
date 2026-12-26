-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/trimmed_reading.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.TrimmedReading

open SpinelSem

/-- `def trimmed(reading)` -/
def «trimmed» : MethodDef where
  name := "trimmed"
  params := ["reading"]
  body := (.send (.var "reading") "round" [(.int 15)])

/-- `tests/programs/trimmed_reading.rb` のプログラム全体。 -/
def program : Program := [
  .defn «trimmed»,
  .expr (.pOut [(.call "trimmed" [(.binop .add (.float 1 (-1)) (.float 2 (-1)))]), (.call "trimmed" [(.float 106 (-1))]), (.call "trimmed" [(.neg (.float 0 (-1)))]), (.call "trimmed" [(.float 10 19)])])]

end SpinelSem.FromRuby.TrimmedReading

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.TrimmedReading.Code

open SpinelSem

/-- `def trimmed(reading)` を翻訳した Lean のコード（引数はローカル変数 `reading`）。 -/
def «trimmed» (call : Callee) : RubyM Value := do
  dispatch call (← var "reading") "round" [← lit 15]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «trimmed_eq» (call : Callee) : denote call TrimmedReading.«trimmed».body = «trimmed» call := by
  simp only [TrimmedReading.«trimmed», «trimmed», denote_unfold] <;> rfl

end SpinelSem.FromRuby.TrimmedReading.Code
