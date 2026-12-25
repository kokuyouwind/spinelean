-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/regexp_unicode_specs.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RegexpUnicodeSpecs

open SpinelSem

/-- `def prefecture(address)` -/
def «prefecture» : MethodDef where
  name := "prefecture"
  params := ["address"]
  body := (.send (.var "address") "[]" [(.send (.str "\\A\\p{Han}{2,3}[都道府県]") "%regexp" [(.int 0)])])

/-- `def mask_katakana(text)` -/
def «mask_katakana» : MethodDef where
  name := "mask_katakana"
  params := ["text"]
  body := (.send (.var "text") "gsub" [(.send (.str "[ァ-ヴー]+") "%regexp" [(.int 0)]), (.str "*")])

/-- `tests/programs/regexp_unicode_specs.rb` のプログラム全体。 -/
def program : Program := [
  .defn «prefecture»,
  .defn «mask_katakana»,
  .expr (.pOut [(.call "prefecture" [(.str "京都府京都市")])]),
  .expr (.pOut [(.call "prefecture" [(.str "Tokyo")])]),
  .expr (.pOut [(.call "mask_katakana" [(.str "コーヒーとケーキ")])])]

end SpinelSem.FromRuby.RegexpUnicodeSpecs

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RegexpUnicodeSpecs.Code

open SpinelSem

/-- `def prefecture(address)` を翻訳した Lean のコード（引数はローカル変数 `address`）。 -/
def «prefecture» (call : Callee) : RubyM Value := do
  dispatch call (← var "address") "[]" [← dispatch call (← strLit "\\A\\p{Han}{2,3}[都道府県]") "%regexp" [← lit 0]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «prefecture_eq» (call : Callee) : denote call RegexpUnicodeSpecs.«prefecture».body = «prefecture» call := by
  simp only [RegexpUnicodeSpecs.«prefecture», «prefecture», denote_unfold] <;> rfl

/-- `def mask_katakana(text)` を翻訳した Lean のコード（引数はローカル変数 `text`）。 -/
def «mask_katakana» (call : Callee) : RubyM Value := do
  dispatch call (← var "text") "gsub" [← dispatch call (← strLit "[ァ-ヴー]+") "%regexp" [← lit 0], ← strLit "*"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «mask_katakana_eq» (call : Callee) : denote call RegexpUnicodeSpecs.«mask_katakana».body = «mask_katakana» call := by
  simp only [RegexpUnicodeSpecs.«mask_katakana», «mask_katakana», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RegexpUnicodeSpecs.Code
