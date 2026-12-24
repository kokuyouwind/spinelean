-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/meter_update.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.MeterUpdate

open SpinelSem

/-- `class Meter` の `def initialize(total)` -/
def Meter.«initialize» : MethodDef where
  name := "initialize"
  params := ["total"]
  body := (.ivarSet "@total" (.var "total"))

/-- `class Meter` の `def update(change)` -/
def Meter.«update» : MethodDef where
  name := "update"
  params := ["change"]
  body := (.ivarSet "@total" (.binop .add (.ivar "@total") (.send (.var "change") "[]" [(.sym "step")])))

/-- `class Meter` -/
def «Meter» : ClassDef where
  name := "Meter"
  members := [.defn Meter.«initialize», .defn Meter.«update»]

/-- `def advance(target, n)` -/
def «advance» : MethodDef where
  name := "advance"
  params := ["target", "n"]
  body := (.send (.var "target") "update" [(.hash [.nil, (.sym "step"), (.var "n")])])

/-- `tests/programs/meter_update.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Meter»,
  .defn «advance»,
  .expr (.assign "m" (.new "Meter" [(.int 10)])),
  .expr (.puts [(.call "advance" [(.var "m"), (.int 5)])]),
  .expr (.puts [(.call "advance" [(.var "m"), (.int (-7))])]),
  .expr (.assign "h" (.hash [.nil, (.sym "step"), (.int 1), (.sym "name"), (.int 2)])),
  .expr (.pOut [(.call "advance" [(.var "h"), (.int 9)])]),
  .expr (.pOut [(.var "h")])]

end SpinelSem.FromRuby.MeterUpdate

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.MeterUpdate.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Meter` の `def initialize(total)` を翻訳した Lean のコード。 -/
def Meter.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@total" (← var "total")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Meter.«initialize_eq» (call : Callee) : denote call MeterUpdate.Meter.«initialize».body = Meter.«initialize» call := by
  simp only [MeterUpdate.Meter.«initialize», Meter.«initialize», denote_unfold] <;> rfl

/-- `class Meter` の `def update(change)` を翻訳した Lean のコード。 -/
def Meter.«update» (call : Callee) : RubyM Value := do
  ivarSet "@total" (← binop .add (← ivar "@total") (← dispatch call (← var "change") "[]" [← symLit "step"]))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Meter.«update_eq» (call : Callee) : denote call MeterUpdate.Meter.«update».body = Meter.«update» call := by
  simp only [MeterUpdate.Meter.«update», Meter.«update», denote_unfold] <;> rfl

/-- `def advance(target, n)` を翻訳した Lean のコード（引数はローカル変数 `target`, `n`）。 -/
def «advance» (call : Callee) : RubyM Value := do
  dispatch call (← var "target") "update" [← hashLit [.nil, ← symLit "step", ← var "n"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «advance_eq» (call : Callee) : denote call MeterUpdate.«advance».body = «advance» call := by
  simp only [MeterUpdate.«advance», «advance», denote_unfold] <;> rfl

end SpinelSem.FromRuby.MeterUpdate.Code
