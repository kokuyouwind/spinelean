-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/text_limit.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.TextLimit

open SpinelSem

/-- `class Limit` の `def initialize(size)` -/
def Limit.«initialize» : MethodDef where
  name := "initialize"
  params := ["size"]
  body := (.ivarSet "@size" (.var "size"))

/-- `class Limit` の `def <=>(other)` -/
def Limit.«<=>» : MethodDef where
  name := "<=>"
  params := ["other"]
  body := (.send (.send .self "size" []) "<=>" [(.send (.var "other") "size" [])])

/-- `class Limit` -/
def «Limit» : ClassDef where
  name := "Limit"
  members := [.reader "size", .defn Limit.«initialize», .defn Limit.«<=>»]

/-- `def over?(text, limit)` -/
def «over?» : MethodDef where
  name := "over?"
  params := ["text", "limit"]
  body := (.binop .eq (.send (.var "text") "<=>" [(.var "limit")]) (.int 1))

/-- `tests/programs/text_limit.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Limit»,
  .defn «over?»,
  .expr (.puts [(.call "over?" [(.str "tweet"), (.new "Limit" [(.int 4)])])]),
  .expr (.puts [(.call "over?" [(.str "tweet"), (.new "Limit" [(.int 5)])])]),
  .expr (.puts [(.call "over?" [(.str "日本"), (.new "Limit" [(.int 3)])])])]

end SpinelSem.FromRuby.TextLimit

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.TextLimit.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Limit` の `def initialize(size)` を翻訳した Lean のコード。 -/
def Limit.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@size" (← var "size")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Limit.«initialize_eq» (call : Callee) : denote call TextLimit.Limit.«initialize».body = Limit.«initialize» call := by
  simp only [TextLimit.Limit.«initialize», Limit.«initialize», denote_unfold] <;> rfl

/-- `class Limit` の `def <=>(other)` を翻訳した Lean のコード。 -/
def Limit.«<=>» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← selfVal) "size" []) "<=>" [← dispatch call (← var "other") "size" []]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Limit.«<=>_eq» (call : Callee) : denote call TextLimit.Limit.«<=>».body = Limit.«<=>» call := by
  simp only [TextLimit.Limit.«<=>», Limit.«<=>», denote_unfold] <;> rfl

/-- `def over?(text, limit)` を翻訳した Lean のコード（引数はローカル変数 `text`, `limit`）。 -/
def «over?» (call : Callee) : RubyM Value := do
  binop .eq (← dispatch call (← var "text") "<=>" [← var "limit"]) (← lit 1)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «over?_eq» (call : Callee) : denote call TextLimit.«over?».body = «over?» call := by
  simp only [TextLimit.«over?», «over?», denote_unfold] <;> rfl

end SpinelSem.FromRuby.TextLimit.Code
