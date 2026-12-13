-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/regexp_lookaround_specs.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RegexpLookaroundSpecs

open SpinelSem

/-- `def commify(digits)` -/
def «commify» : MethodDef where
  name := "commify"
  params := ["digits"]
  body := (.send (.var "digits") "gsub" [(.send (.str "(\\d)(?=(?:\\d{3})+\\z)") "%regexp" [(.int 0)]), (.str "\\1,")])

/-- `def doubled_word(s)` -/
def «doubled_word» : MethodDef where
  name := "doubled_word"
  params := ["s"]
  body := (.send (.var "s") "[]" [(.send (.str "\\b(\\w+) \\1\\b") "%regexp" [(.int 0)]), (.int 1)])

/-- `tests/programs/regexp_lookaround_specs.rb` のプログラム全体。 -/
def program : Program := [
  .defn «commify»,
  .defn «doubled_word»,
  .expr (.pOut [(.call "commify" [(.str "1234567")])]),
  .expr (.pOut [(.call "commify" [(.str "12")])]),
  .expr (.pOut [(.call "doubled_word" [(.str "it is is fine")])]),
  .expr (.pOut [(.call "doubled_word" [(.str "no repeat")])])]

end SpinelSem.FromRuby.RegexpLookaroundSpecs

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RegexpLookaroundSpecs.Code

open SpinelSem

/-- `def commify(digits)` を翻訳した Lean のコード（引数はローカル変数 `digits`）。 -/
def «commify» (call : Callee) : RubyM Value := do
  dispatch call (← var "digits") "gsub" [← dispatch call (← strLit "(\\d)(?=(?:\\d{3})+\\z)") "%regexp" [← lit 0], ← strLit "\\1,"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «commify_eq» (call : Callee) : denote call RegexpLookaroundSpecs.«commify».body = «commify» call := by
  simp only [RegexpLookaroundSpecs.«commify», «commify», denote_unfold] <;> rfl

/-- `def doubled_word(s)` を翻訳した Lean のコード（引数はローカル変数 `s`）。 -/
def «doubled_word» (call : Callee) : RubyM Value := do
  dispatch call (← var "s") "[]" [← dispatch call (← strLit "\\b(\\w+) \\1\\b") "%regexp" [← lit 0], ← lit 1]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «doubled_word_eq» (call : Callee) : denote call RegexpLookaroundSpecs.«doubled_word».body = «doubled_word» call := by
  simp only [RegexpLookaroundSpecs.«doubled_word», «doubled_word», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RegexpLookaroundSpecs.Code
