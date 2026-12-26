-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/peak_temperature.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.PeakTemperature

open SpinelSem

/-- `def peak(first, second)` -/
def «peak» : MethodDef where
  name := "peak"
  params := ["first", "second"]
  body := (.rescue (.seq (.assign "readings" (.arr [(.var "first"), (.var "second")])) (.send (.var "readings") "max" [])) [{ classes := ["ArgumentError"], var := none }] [(.str "unknown")])

/-- `tests/programs/peak_temperature.rb` のプログラム全体。 -/
def program : Program := [
  .defn «peak»,
  .expr (.pOut [(.call "peak" [(.int 21), (.int 25)])]),
  .expr (.pOut [(.call "peak" [(.int 21), (.str "error")])]),
  .expr (.pOut [(.call "peak" [(.str "error"), (.int 25)])])]

end SpinelSem.FromRuby.PeakTemperature

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.PeakTemperature.Code

open SpinelSem

/-- `def peak(first, second)` を翻訳した Lean のコード（引数はローカル変数 `first`, `second`）。 -/
def «peak» (call : Callee) : RubyM Value := do
  rescueM (do
    let _ ← assign "readings" (← arrLit [← var "first", ← var "second"])
    dispatch call (← var "readings") "max" []
  ) [{ classes := ["ArgumentError"], var := none }] [
    (do
      strLit "unknown"
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «peak_eq» (call : Callee) : denote call PeakTemperature.«peak».body = «peak» call := by
  simp only [PeakTemperature.«peak», «peak», denote_unfold] <;> rfl

end SpinelSem.FromRuby.PeakTemperature.Code
