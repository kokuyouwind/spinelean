-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/final_round.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.FinalRound

open SpinelSem

/-- `class Round` の `def initialize(first, second)` -/
def Round.«initialize» : MethodDef where
  name := "initialize"
  params := ["first", "second"]
  body := (.seq (.ivarSet "@first" (.var "first")) (.ivarSet "@second" (.var "second")))

/-- `class Round` の `def each()` -/
def Round.«each» : MethodDef where
  name := "each"
  params := []
  body := (.seq (.yield [(.ivar "@first")]) (.seq (.yield [(.ivar "@second")]) .self))

/-- `class Round` -/
def «Round» : ClassDef where
  name := "Round"
  members := [.defn Round.«initialize», .defn Round.«each»]
  includes := ["Enumerable"]

/-- `class FinalRound` の `def initialize(first, second, bonus)` -/
def FinalRound.«initialize» : MethodDef where
  name := "initialize"
  params := ["first", "second", "bonus"]
  body := (.seq (.ivarSet "@first" (.var "first")) (.seq (.ivarSet "@second" (.var "second")) (.ivarSet "@bonus" (.var "bonus"))))

/-- `class FinalRound` の `def each()` -/
def FinalRound.«each» : MethodDef where
  name := "each"
  params := []
  body := (.seq (.yield [(.ivar "@first")]) (.seq (.yield [(.ivar "@second")]) (.seq (.yield [(.ivar "@bonus")]) .self)))

/-- `class FinalRound` の `def total()` -/
def FinalRound.«total» : MethodDef where
  name := "total"
  params := []
  body := (.send .self "sum" [])

/-- `class FinalRound < Round` -/
def «FinalRound» : ClassDef where
  name := "FinalRound"
  members := [.defn FinalRound.«initialize», .defn FinalRound.«each», .defn FinalRound.«total»]
  parent := some "Round"

/-- `tests/programs/final_round.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Round»,
  .classDef «FinalRound»,
  .expr (.puts [(.send (.new "Round" [(.int 70), (.int 85)]) "sum" [])]),
  .expr (.assign "final" (.new "FinalRound" [(.int 70), (.int 85), (.int 10)])),
  .expr (.puts [(.send (.var "final") "sum" [])]),
  .expr (.puts [(.send (.var "final") "total" [])]),
  .expr (.puts [(.send (.var "final") "max" [])]),
  .expr (.pOut [(.sendBlock (.var "final") "map" [] ["s"] ["s"] (.binop .div (.var "s") (.int 5)))])]

end SpinelSem.FromRuby.FinalRound

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.FinalRound.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Round` の `def initialize(first, second)` を翻訳した Lean のコード。 -/
def Round.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@first" (← var "first")
  ivarSet "@second" (← var "second")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Round.«initialize_eq» (call : Callee) : denote call FinalRound.Round.«initialize».body = Round.«initialize» call := by
  simp only [FinalRound.Round.«initialize», Round.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Round` の `def each()` を翻訳した Lean のコード。 -/
def Round.«each» (call : Callee) : RubyM Value := do
  let _ ← yieldM [← ivar "@first"]
  let _ ← yieldM [← ivar "@second"]
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Round.«each_eq» (call : Callee) : denote call FinalRound.Round.«each».body = Round.«each» call := by
  simp only [FinalRound.Round.«each», Round.«each», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class FinalRound` の `def initialize(first, second, bonus)` を翻訳した Lean のコード。 -/
def FinalRound.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@first" (← var "first")
  let _ ← ivarSet "@second" (← var "second")
  ivarSet "@bonus" (← var "bonus")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FinalRound.«initialize_eq» (call : Callee) : denote call FinalRound.FinalRound.«initialize».body = FinalRound.«initialize» call := by
  simp only [FinalRound.FinalRound.«initialize», FinalRound.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class FinalRound` の `def each()` を翻訳した Lean のコード。 -/
def FinalRound.«each» (call : Callee) : RubyM Value := do
  let _ ← yieldM [← ivar "@first"]
  let _ ← yieldM [← ivar "@second"]
  let _ ← yieldM [← ivar "@bonus"]
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FinalRound.«each_eq» (call : Callee) : denote call FinalRound.FinalRound.«each».body = FinalRound.«each» call := by
  simp only [FinalRound.FinalRound.«each», FinalRound.«each», denote_unfold] <;> rfl

/-- `class FinalRound` の `def total()` を翻訳した Lean のコード。 -/
def FinalRound.«total» (call : Callee) : RubyM Value := do
  dispatch call (← selfVal) "sum" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FinalRound.«total_eq» (call : Callee) : denote call FinalRound.FinalRound.«total».body = FinalRound.«total» call := by
  simp only [FinalRound.FinalRound.«total», FinalRound.«total», denote_unfold] <;> rfl

end SpinelSem.FromRuby.FinalRound.Code
