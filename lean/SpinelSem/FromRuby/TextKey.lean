-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/text_key.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.TextKey

open SpinelSem

/-- `def text_key(s)` -/
def «text_key» : MethodDef where
  name := "text_key"
  params := ["s"]
  body := (.send (.var "s") "unicode_normalize" [(.sym "nfkd")])

/-- `def same_text?(a, b)` -/
def «same_text?» : MethodDef where
  name := "same_text?"
  params := ["a", "b"]
  body := (.binop .eq (.call "text_key" [(.var "a")]) (.call "text_key" [(.var "b")]))

/-- `tests/programs/text_key.rb` のプログラム全体。 -/
def program : Program := [
  .defn «text_key»,
  .defn «same_text?»,
  .expr (.pOut [(.call "same_text?" [(.str "café"), (.str "café")])]),
  .expr (.pOut [(.call "same_text?" [(.str "Ｒｕｂｙ"), (.str "Ruby")])]),
  .expr (.pOut [(.call "same_text?" [(.str "ｶﾞ"), (.str "ガ")])]),
  .expr (.pOut [(.call "same_text?" [(.str "café"), (.str "cafe")])]),
  .expr (.puts [(.call "text_key" [(.str "ﬁle")])])]

end SpinelSem.FromRuby.TextKey

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.TextKey.Code

open SpinelSem

/-- `def text_key(s)` を翻訳した Lean のコード（引数はローカル変数 `s`）。 -/
def «text_key» (call : Callee) : RubyM Value := do
  dispatch call (← var "s") "unicode_normalize" [← symLit "nfkd"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «text_key_eq» (call : Callee) : denote call TextKey.«text_key».body = «text_key» call := by
  simp only [TextKey.«text_key», «text_key», denote_unfold] <;> rfl

/-- `def same_text?(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «same_text?» (call : Callee) : RubyM Value := do
  binop .eq (← call "text_key" [← var "a"]) (← call "text_key" [← var "b"])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «same_text?_eq» (call : Callee) : denote call TextKey.«same_text?».body = «same_text?» call := by
  simp only [TextKey.«same_text?», «same_text?», denote_unfold] <;> rfl

end SpinelSem.FromRuby.TextKey.Code
