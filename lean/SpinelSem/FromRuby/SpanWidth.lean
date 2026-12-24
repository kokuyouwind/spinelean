-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/span_width.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.SpanWidth

open SpinelSem

/-- `class Span` の `def initialize(low, high)` -/
def Span.«initialize» : MethodDef where
  name := "initialize"
  params := ["low", "high"]
  body := (.seq (.ivarSet "@low" (.var "low")) (.seq (.ivarSet "@high" (.var "high")) (.ivarSet "@width" (.send .self "distance" []))))

/-- `class Span` の `def distance()` -/
def Span.«distance» : MethodDef where
  name := "distance"
  params := []
  body := (.ite (.binop .lt (.ivar "@high") (.ivar "@low")) (.binop .sub (.ivar "@low") (.ivar "@high")) (.binop .sub (.ivar "@high") (.ivar "@low")))

/-- `class Span` -/
def «Span» : ClassDef where
  name := "Span"
  members := [.reader "low", .reader "high", .reader "width", .defn Span.«initialize», .defn Span.«distance», .writer "%frozen"]

/-- `tests/programs/span_width.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Span»,
  .expr (.pOut [(.send (.new "Span" [(.int 5), (.int 2)]) "width" [])]),
  .expr (.pOut [(.send (.new "Span" [(.int 1), (.int 9)]) "width" [])])]

end SpinelSem.FromRuby.SpanWidth

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.SpanWidth.Code

open SpinelSem

/-- `class Span` の `def initialize(low, high)` を翻訳した Lean のコード。 -/
def Span.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@low" (← var "low")
  let _ ← ivarSet "@high" (← var "high")
  ivarSet "@width" (← dispatch call (← selfVal) "distance" [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Span.«initialize_eq» (call : Callee) : denote call SpanWidth.Span.«initialize».body = Span.«initialize» call := by
  simp only [SpanWidth.Span.«initialize», Span.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Span` の `def distance()` を翻訳した Lean のコード。 -/
def Span.«distance» (call : Callee) : RubyM Value := do
  if (← binop .lt (← ivar "@high") (← ivar "@low")).truthy then
    binop .sub (← ivar "@low") (← ivar "@high")
  else
    binop .sub (← ivar "@high") (← ivar "@low")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Span.«distance_eq» (call : Callee) : denote call SpanWidth.Span.«distance».body = Span.«distance» call := by
  simp only [SpanWidth.Span.«distance», Span.«distance», denote_unfold] <;> rfl

end SpinelSem.FromRuby.SpanWidth.Code
