-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/clamped_level.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ClampedLevel

open SpinelSem

/-- `class Level` の `def initialize(value)` -/
def Level.«initialize» : MethodDef where
  name := "initialize"
  params := ["value"]
  body := (.ivarSet "@value" (.var "value"))

/-- `class Level` の `def self.__sr_new(value)` -/
def Level.«self.__sr_new» : MethodDef where
  name := "__sr_new"
  params := ["value"]
  body := (.ite (.binop .lt (.var "value") (.int 0)) (.new "Level" [(.int 0)]) (.ite (.binop .gt (.var "value") (.int 100)) (.new "Level" [(.int 100)]) (.new "Level" [(.var "value")])))

/-- `class Level` -/
def «Level» : ClassDef where
  name := "Level"
  members := [.reader "value", .defn Level.«initialize»]
  smethods := [Level.«self.__sr_new»]

/-- `tests/programs/clamped_level.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Level»,
  .expr (.pOut [(.send (.call "Level.__sr_new" [(.int 40)]) "value" []), (.send (.call "Level.__sr_new" [(.int (-3))]) "value" []), (.send (.call "Level.__sr_new" [(.int 250)]) "value" [])]),
  .expr (.pOut [(.send (.call "Level.__sr_new" [(.send (.call "Level.__sr_new" [(.int 250)]) "value" [])]) "value" [])])]

end SpinelSem.FromRuby.ClampedLevel

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ClampedLevel.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Level` の `def initialize(value)` を翻訳した Lean のコード。 -/
def Level.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@value" (← var "value")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Level.«initialize_eq» (call : Callee) : denote call ClampedLevel.Level.«initialize».body = Level.«initialize» call := by
  simp only [ClampedLevel.Level.«initialize», Level.«initialize», denote_unfold] <;> rfl

/-- `class Level` の `def self.__sr_new(value)` を翻訳した Lean のコード。 -/
def Level.«self.__sr_new» (call : Callee) : RubyM Value := do
  if (← binop .lt (← var "value") (← lit 0)).truthy then
    newObj call "Level" [← lit 0]
  else
    if (← binop .gt (← var "value") (← lit 100)).truthy then
      newObj call "Level" [← lit 100]
    else
      newObj call "Level" [← var "value"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Level.«self.__sr_new_eq» (call : Callee) : denote call ClampedLevel.Level.«self.__sr_new».body = Level.«self.__sr_new» call := by
  simp only [ClampedLevel.Level.«self.__sr_new», Level.«self.__sr_new», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ClampedLevel.Code
