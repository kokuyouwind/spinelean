-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/meter_reading.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.MeterReading

open SpinelSem

/-- `class Meter` の `def initialize(n)` -/
def Meter.«initialize» : MethodDef where
  name := "initialize"
  params := ["n"]
  body := (.ivarSet "@n" (.var "n"))

/-- `class Meter` の `def doubled()` -/
def Meter.«doubled» : MethodDef where
  name := "doubled"
  params := []
  body := (.binop .mul (.ivar "@n") (.int 2))

/-- `class Meter` の `def raised()` -/
def Meter.«raised» : MethodDef where
  name := "raised"
  params := []
  body := (.binop .add (.ivar "@n") (.int 1))

/-- `class Meter` -/
def «Meter» : ClassDef where
  name := "Meter"
  members := [.defn Meter.«initialize», .defn Meter.«doubled», .defn Meter.«raised»]

/-- `def read(meter, name)` -/
def «read» : MethodDef where
  name := "read"
  params := ["meter", "name"]
  body := (.seq (.assign "__sr_1" (.var "meter")) (.seq (.assign "__sr_2" (.var "name")) (.seq (.assign "__sr_3" (.ite (.isA (.var "__sr_2") "Symbol") (.send (.var "__sr_2") "to_s" []) (.ite (.isA (.var "__sr_2") "String") (.var "__sr_2") .nil))) (.ite (.binop .eq (.var "__sr_3") (.str "doubled")) (.send (.var "__sr_1") "doubled" []) (.ite (.binop .eq (.var "__sr_3") (.str "raised")) (.send (.var "__sr_1") "raised" []) (.send (.var "__sr_1") "send" [(.var "__sr_2")]))))))

/-- `tests/programs/meter_reading.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Meter»,
  .defn «read»,
  .expr (.assign "m" (.new "Meter" [(.int 20)])),
  .expr (.sendBlock (.arr [(.str "doubled"), (.str "raised")]) "each" [] ["name"] ["name"] (.pOut [(.call "read" [(.var "m"), (.var "name")])])),
  .expr (.pOut [(.call "read" [(.new "Meter" [(.int (-3))]), (.sym "raised")])])]

end SpinelSem.FromRuby.MeterReading

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.MeterReading.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Meter` の `def initialize(n)` を翻訳した Lean のコード。 -/
def Meter.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@n" (← var "n")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Meter.«initialize_eq» (call : Callee) : denote call MeterReading.Meter.«initialize».body = Meter.«initialize» call := by
  simp only [MeterReading.Meter.«initialize», Meter.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Meter` の `def doubled()` を翻訳した Lean のコード。 -/
def Meter.«doubled» (call : Callee) : RubyM Value := do
  binop .mul (← ivar "@n") (← lit 2)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Meter.«doubled_eq» (call : Callee) : denote call MeterReading.Meter.«doubled».body = Meter.«doubled» call := by
  simp only [MeterReading.Meter.«doubled», Meter.«doubled», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Meter` の `def raised()` を翻訳した Lean のコード。 -/
def Meter.«raised» (call : Callee) : RubyM Value := do
  binop .add (← ivar "@n") (← lit 1)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Meter.«raised_eq» (call : Callee) : denote call MeterReading.Meter.«raised».body = Meter.«raised» call := by
  simp only [MeterReading.Meter.«raised», Meter.«raised», denote_unfold] <;> rfl

/-- `def read(meter, name)` を翻訳した Lean のコード（引数はローカル変数 `meter`, `name`）。 -/
def «read» (call : Callee) : RubyM Value := do
  let _ ← assign "__sr_1" (← var "meter")
  let _ ← assign "__sr_2" (← var "name")
  let _ ← assign "__sr_3" (← (if (← isAM "Symbol" (← var "__sr_2")).truthy then (do dispatch call (← var "__sr_2") "to_s" []) else (do (if (← isAM "String" (← var "__sr_2")).truthy then (do var "__sr_2") else (do pure .nil)))))
  if (← binop .eq (← var "__sr_3") (← strLit "doubled")).truthy then
    dispatch call (← var "__sr_1") "doubled" []
  else
    if (← binop .eq (← var "__sr_3") (← strLit "raised")).truthy then
      dispatch call (← var "__sr_1") "raised" []
    else
      dispatch call (← var "__sr_1") "send" [← var "__sr_2"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «read_eq» (call : Callee) : denote call MeterReading.«read».body = «read» call := by
  simp only [MeterReading.«read», «read», denote_unfold] <;> rfl

end SpinelSem.FromRuby.MeterReading.Code
