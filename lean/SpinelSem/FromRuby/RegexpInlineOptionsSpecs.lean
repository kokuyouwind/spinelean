-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/regexp_inline_options_specs.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RegexpInlineOptionsSpecs

open SpinelSem

/-- `def note_body(line)` -/
def «note_body» : MethodDef where
  name := "note_body"
  params := ["line"]
  body := (.send (.var "line") "[]" [(.send (.str "(?i:note):\\s*(.*)") "%regexp" [(.int 0)]), (.int 1)])

/-- `def image?(name)` -/
def «image?» : MethodDef where
  name := "image?"
  params := ["name"]
  body := (.send (.var "name") "match?" [(.send (.str "\\.(?i)(?:png|jpe?g)\\z") "%regexp" [(.int 0)])])

/-- `tests/programs/regexp_inline_options_specs.rb` のプログラム全体。 -/
def program : Program := [
  .defn «note_body»,
  .defn «image?»,
  .expr (.pOut [(.call "note_body" [(.str "NOTE: buy milk")])]),
  .expr (.pOut [(.call "note_body" [(.str "Note:x")])]),
  .expr (.pOut [(.call "note_body" [(.str "nothing")])]),
  .expr (.pOut [(.call "image?" [(.str "cat.PNG")])]),
  .expr (.pOut [(.call "image?" [(.str "dog.JPeg")])]),
  .expr (.pOut [(.call "image?" [(.str "doc.txt")])])]

end SpinelSem.FromRuby.RegexpInlineOptionsSpecs

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RegexpInlineOptionsSpecs.Code

open SpinelSem

/-- `def note_body(line)` を翻訳した Lean のコード（引数はローカル変数 `line`）。 -/
def «note_body» (call : Callee) : RubyM Value := do
  dispatch call (← var "line") "[]" [← dispatch call (← strLit "(?i:note):\\s*(.*)") "%regexp" [← lit 0], ← lit 1]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «note_body_eq» (call : Callee) : denote call RegexpInlineOptionsSpecs.«note_body».body = «note_body» call := by
  simp only [RegexpInlineOptionsSpecs.«note_body», «note_body», denote_unfold] <;> rfl

/-- `def image?(name)` を翻訳した Lean のコード（引数はローカル変数 `name`）。 -/
def «image?» (call : Callee) : RubyM Value := do
  dispatch call (← var "name") "match?" [← dispatch call (← strLit "\\.(?i)(?:png|jpe?g)\\z") "%regexp" [← lit 0]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «image?_eq» (call : Callee) : denote call RegexpInlineOptionsSpecs.«image?».body = «image?» call := by
  simp only [RegexpInlineOptionsSpecs.«image?», «image?», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RegexpInlineOptionsSpecs.Code
