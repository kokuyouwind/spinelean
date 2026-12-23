-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/utf8_label.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.Utf8Label

open SpinelSem

/-- `def label(s)` -/
def «label» : MethodDef where
  name := "label"
  params := ["s"]
  body := (.ite (.binop .eq (.ite (.isA (.var "s") "String") (.send .nil "%conv" [(.str "%string_encoding"), (.str "UTF-8"), (.var "s")]) (.send (.var "s") "encoding" [])) (.send .nil "%conv" [(.str "%encoding"), (.str "UTF-8")])) (.var "s") (.binop .add (.binop .add (.str "[") (.send (.ite (.isA (.var "s") "String") (.send .nil "%conv" [(.str "%string_encoding"), (.str "UTF-8"), (.var "s")]) (.send (.var "s") "encoding" [])) "name" [])) (.str "]")))

/-- `tests/programs/utf8_label.rb` のプログラム全体。 -/
def program : Program := [
  .defn «label»,
  .expr (.puts [(.call "label" [(.str "hello")])]),
  .expr (.puts [(.call "label" [(.str "")])]),
  .expr (.puts [(.call "label" [(.str "日本語")])]),
  .expr (.puts [(.call "label" [(.binop .add (.str "café") (.str "!"))])])]

end SpinelSem.FromRuby.Utf8Label

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.Utf8Label.Code

open SpinelSem

/-- `def label(s)` を翻訳した Lean のコード（引数はローカル変数 `s`）。 -/
def «label» (call : Callee) : RubyM Value := do
  if (← binop .eq (← (if (← isAM "String" (← var "s")).truthy then (do dispatch call .nil "%conv" [← strLit "%string_encoding", ← strLit "UTF-8", ← var "s"]) else (do dispatch call (← var "s") "encoding" []))) (← dispatch call .nil "%conv" [← strLit "%encoding", ← strLit "UTF-8"])).truthy then
    var "s"
  else
    binop .add (← binop .add (← strLit "[") (← dispatch call (← (if (← isAM "String" (← var "s")).truthy then (do dispatch call .nil "%conv" [← strLit "%string_encoding", ← strLit "UTF-8", ← var "s"]) else (do dispatch call (← var "s") "encoding" []))) "name" [])) (← strLit "]")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «label_eq» (call : Callee) : denote call Utf8Label.«label».body = «label» call := by
  simp only [Utf8Label.«label», «label», denote_unfold] <;> rfl

end SpinelSem.FromRuby.Utf8Label.Code
