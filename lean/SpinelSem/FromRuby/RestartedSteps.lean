-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/restarted_steps.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RestartedSteps

open SpinelSem

/-- `class Step` の `def initialize(n)` -/
def Step.«initialize» : MethodDef where
  name := "initialize"
  params := ["n"]
  body := (.ivarSet "@n" (.var "n"))

/-- `class Step` の `def n()` -/
def Step.«n» : MethodDef where
  name := "n"
  params := []
  body := (.ivar "@n")

/-- `class Step` の `def restart(n)` -/
def Step.«restart» : MethodDef where
  name := "restart"
  params := ["n"]
  body := (.send .self "__send__" [(.sym "initialize"), (.var "n")])

/-- `class Step` の `def self.run(x)` -/
def Step.«self.run» : MethodDef where
  name := "run"
  params := ["x"]
  body := (.binop .add (.var "x") (.int 1))

/-- `class Step` -/
def «Step» : ClassDef where
  name := "Step"
  members := [.defn Step.«initialize», .defn Step.«n», .defn Step.«restart», .writer "%frozen"]
  smethods := [Step.«self.run»]

/-- `class Twice` の `def self.run(x)` -/
def Twice.«self.run» : MethodDef where
  name := "run"
  params := ["x"]
  body := (.binop .mul (.var "x") (.int 2))

/-- `class Twice < Step` -/
def «Twice» : ClassDef where
  name := "Twice"
  members := []
  parent := some "Step"
  smethods := [Twice.«self.run»]

/-- `def run_on(k, x)` -/
def «run_on» : MethodDef where
  name := "run_on"
  params := ["k", "x"]
  body := (.send (.var "k") "send" [(.sym "run"), (.var "x")])

/-- `tests/programs/restarted_steps.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Step»,
  .classDef «Twice»,
  .defn «run_on»,
  .expr (.pOut [(.sendBlock (.arr [(.send .nil "%conv" [(.str "%class_const"), (.str "Step")]), (.send .nil "%conv" [(.str "%class_const"), (.str "Twice")])]) "map" [] ["k"] ["k"] (.call "run_on" [(.var "k"), (.int 5)]))]),
  .expr (.assign "s" (.new "Step" [(.int 1)])),
  .expr (.send (.var "s") "restart" [(.int 4)]),
  .expr (.pOut [(.send (.var "s") "n" [])]),
  .expr (.send (.var "s") "send" [(.sym "initialize"), (.int 9)]),
  .expr (.pOut [(.send (.var "s") "n" [])]),
  .expr (.pOut [(.send .nil "%conv" [(.str "%class_cmp"), (.str "<"), (.send .nil "%conv" [(.str "%class_const"), (.str "Twice")]), (.send .nil "%conv" [(.str "%class_const"), (.str "Step")])]), (.send .nil "%conv" [(.str "%class_cmp"), (.str "<="), (.send .nil "%conv" [(.str "%class_const"), (.str "Step")]), (.send .nil "%conv" [(.str "%class_const"), (.str "Twice")])]), (.send .nil "%conv" [(.str "%class_const"), (.str "Object")])])]

end SpinelSem.FromRuby.RestartedSteps

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RestartedSteps.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Step` の `def initialize(n)` を翻訳した Lean のコード。 -/
def Step.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@n" (← var "n")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Step.«initialize_eq» (call : Callee) : denote call RestartedSteps.Step.«initialize».body = Step.«initialize» call := by
  simp only [RestartedSteps.Step.«initialize», Step.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Step` の `def n()` を翻訳した Lean のコード。 -/
def Step.«n» (call : Callee) : RubyM Value := do
  ivar "@n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Step.«n_eq» (call : Callee) : denote call RestartedSteps.Step.«n».body = Step.«n» call := by
  simp only [RestartedSteps.Step.«n», Step.«n», denote_unfold] <;> rfl

/-- `class Step` の `def restart(n)` を翻訳した Lean のコード。 -/
def Step.«restart» (call : Callee) : RubyM Value := do
  dispatch call (← selfVal) "__send__" [← symLit "initialize", ← var "n"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Step.«restart_eq» (call : Callee) : denote call RestartedSteps.Step.«restart».body = Step.«restart» call := by
  simp only [RestartedSteps.Step.«restart», Step.«restart», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Step` の `def self.run(x)` を翻訳した Lean のコード。 -/
def Step.«self.run» (call : Callee) : RubyM Value := do
  binop .add (← var "x") (← lit 1)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Step.«self.run_eq» (call : Callee) : denote call RestartedSteps.Step.«self.run».body = Step.«self.run» call := by
  simp only [RestartedSteps.Step.«self.run», Step.«self.run», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Twice` の `def self.run(x)` を翻訳した Lean のコード。 -/
def Twice.«self.run» (call : Callee) : RubyM Value := do
  binop .mul (← var "x") (← lit 2)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Twice.«self.run_eq» (call : Callee) : denote call RestartedSteps.Twice.«self.run».body = Twice.«self.run» call := by
  simp only [RestartedSteps.Twice.«self.run», Twice.«self.run», denote_unfold] <;> rfl

/-- `def run_on(k, x)` を翻訳した Lean のコード（引数はローカル変数 `k`, `x`）。 -/
def «run_on» (call : Callee) : RubyM Value := do
  dispatch call (← var "k") "send" [← symLit "run", ← var "x"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «run_on_eq» (call : Callee) : denote call RestartedSteps.«run_on».body = «run_on» call := by
  simp only [RestartedSteps.«run_on», «run_on», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RestartedSteps.Code
