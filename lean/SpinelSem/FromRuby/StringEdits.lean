-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/string_edits.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.StringEdits

open SpinelSem

/-- `def vowels(s)` -/
def «vowels» : MethodDef where
  name := "vowels"
  params := ["s"]
  body := (.send (.var "s") "count" [(.str "aeiou")])

/-- `def consonants(s)` -/
def «consonants» : MethodDef where
  name := "consonants"
  params := ["s"]
  body := (.send (.var "s") "delete" [(.str "aeiou")])

/-- `def rot13(s)` -/
def «rot13» : MethodDef where
  name := "rot13"
  params := ["s"]
  body := (.send (.var "s") "tr" [(.str "A-Za-z"), (.str "N-ZA-Mn-za-m")])

/-- `def snake(s)` -/
def «snake» : MethodDef where
  name := "snake"
  params := ["s"]
  body := (.send (.var "s") "gsub" [(.str "-"), (.str "_")])

/-- `tests/programs/string_edits.rb` のプログラム全体。 -/
def program : Program := [
  .defn «vowels»,
  .defn «consonants»,
  .defn «rot13»,
  .defn «snake»,
  .expr (.pOut [(.call "vowels" [(.str "hello world")])]),
  .expr (.pOut [(.call "consonants" [(.str "hello world")])]),
  .expr (.pOut [(.call "rot13" [(.str "Hello, World")])]),
  .expr (.pOut [(.call "rot13" [(.call "rot13" [(.str "Hello, World")])])]),
  .expr (.pOut [(.call "snake" [(.str "a-b-c")])]),
  .expr (.pOut [(.send (.str "ff") "hex" [])]),
  .expr (.pOut [(.send (.str "0x1f") "hex" [])]),
  .expr (.pOut [(.send (.str "0b101") "oct" [])]),
  .expr (.pOut [(.send (.str "a\nb\n") "lines" [])])]

end SpinelSem.FromRuby.StringEdits

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.StringEdits.Code

open SpinelSem

/-- `def vowels(s)` を翻訳した Lean のコード（引数はローカル変数 `s`）。 -/
def «vowels» (call : Callee) : RubyM Value := do
  dispatch call (← var "s") "count" [← strLit "aeiou"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «vowels_eq» (call : Callee) : denote call StringEdits.«vowels».body = «vowels» call := by
  simp only [StringEdits.«vowels», «vowels», denote_unfold] <;> rfl

/-- `def consonants(s)` を翻訳した Lean のコード（引数はローカル変数 `s`）。 -/
def «consonants» (call : Callee) : RubyM Value := do
  dispatch call (← var "s") "delete" [← strLit "aeiou"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «consonants_eq» (call : Callee) : denote call StringEdits.«consonants».body = «consonants» call := by
  simp only [StringEdits.«consonants», «consonants», denote_unfold] <;> rfl

/-- `def rot13(s)` を翻訳した Lean のコード（引数はローカル変数 `s`）。 -/
def «rot13» (call : Callee) : RubyM Value := do
  dispatch call (← var "s") "tr" [← strLit "A-Za-z", ← strLit "N-ZA-Mn-za-m"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «rot13_eq» (call : Callee) : denote call StringEdits.«rot13».body = «rot13» call := by
  simp only [StringEdits.«rot13», «rot13», denote_unfold] <;> rfl

/-- `def snake(s)` を翻訳した Lean のコード（引数はローカル変数 `s`）。 -/
def «snake» (call : Callee) : RubyM Value := do
  dispatch call (← var "s") "gsub" [← strLit "-", ← strLit "_"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «snake_eq» (call : Callee) : denote call StringEdits.«snake».body = «snake» call := by
  simp only [StringEdits.«snake», «snake», denote_unfold] <;> rfl

end SpinelSem.FromRuby.StringEdits.Code
