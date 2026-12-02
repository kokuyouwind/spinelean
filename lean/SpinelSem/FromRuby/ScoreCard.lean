-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/score_card.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ScoreCard

open SpinelSem

/-- `class ScoreCard` の `def initialize(first, second, third)` -/
def ScoreCard.«initialize» : MethodDef where
  name := "initialize"
  params := ["first", "second", "third"]
  body := (.seq (.ivarSet "@first" (.var "first")) (.seq (.ivarSet "@second" (.var "second")) (.ivarSet "@third" (.var "third"))))

/-- `class ScoreCard` の `def each()` -/
def ScoreCard.«each» : MethodDef where
  name := "each"
  params := []
  body := (.seq (.yield [(.ivar "@first")]) (.seq (.yield [(.ivar "@second")]) (.seq (.yield [(.ivar "@third")]) .self)))

/-- `class ScoreCard` -/
def «ScoreCard» : ClassDef where
  name := "ScoreCard"
  members := [.defn ScoreCard.«initialize», .defn ScoreCard.«each»]
  includes := ["Enumerable"]

/-- `tests/programs/score_card.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «ScoreCard»,
  .expr (.assign "card" (.new "ScoreCard" [(.int 70), (.int 85), (.int 92)])),
  .expr (.puts [(.send (.var "card") "sum" [])]),
  .expr (.puts [(.send (.var "card") "max" [])]),
  .expr (.puts [(.send (.var "card") "include?" [(.int 85)])]),
  .expr (.pOut [(.sendBlock (.var "card") "select" [] ["s"] ["s"] (.binop .ge (.var "s") (.int 80)))]),
  .expr (.pOut [(.sendBlock (.var "card") "map" [] ["s"] ["s"] (.binop .div (.var "s") (.int 10)))])]

end SpinelSem.FromRuby.ScoreCard

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ScoreCard.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `class ScoreCard` の `def initialize(first, second, third)` を翻訳した Lean のコード。 -/
def ScoreCard.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@first" (← var "first")
  let _ ← ivarSet "@second" (← var "second")
  ivarSet "@third" (← var "third")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem ScoreCard.«initialize_eq» (call : Callee) : denote call ScoreCard.ScoreCard.«initialize».body = ScoreCard.«initialize» call := by
  simp only [ScoreCard.ScoreCard.«initialize», ScoreCard.«initialize», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class ScoreCard` の `def each()` を翻訳した Lean のコード。 -/
def ScoreCard.«each» (call : Callee) : RubyM Value := do
  let _ ← yieldM [← ivar "@first"]
  let _ ← yieldM [← ivar "@second"]
  let _ ← yieldM [← ivar "@third"]
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem ScoreCard.«each_eq» (call : Callee) : denote call ScoreCard.ScoreCard.«each».body = ScoreCard.«each» call := by
  simp only [ScoreCard.ScoreCard.«each», ScoreCard.«each», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.ScoreCard.Code
