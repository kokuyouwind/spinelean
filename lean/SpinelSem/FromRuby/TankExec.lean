-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/tank_exec.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.TankExec

open SpinelSem

/-- `def __sr_instance_exec_1(s, a1, &k)` -/
def «__sr_instance_exec_1» : MethodDef where
  name := "__sr_instance_exec_1"
  params := ["s", "a1"]
  body := (.send (.var "k") "%exec" [(.var "s"), (.var "a1")])
  blockParam := some "k"

/-- `class Tank` の `def initialize(level)` -/
def Tank.«initialize» : MethodDef where
  name := "initialize"
  params := ["level"]
  body := (.ivarSet "@level" (.var "level"))

/-- `class Tank` -/
def «Tank» : ClassDef where
  name := "Tank"
  members := [.defn Tank.«initialize», .writer "%frozen"]

/-- `def filled(tank, k)` -/
def «filled» : MethodDef where
  name := "filled"
  params := ["tank", "k"]
  body := (.callProc "__sr_instance_exec_1" [(.var "tank"), (.var "k")] (.procLit false ["x"] [] (.binop .add (.binop .mul (.ivar "@level") (.var "x")) (.int 1))))

/-- `tests/programs/tank_exec.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__sr_instance_exec_1»,
  .classDef «Tank»,
  .defn «filled»,
  .expr (.pOut [(.call "filled" [(.new "Tank" [(.int 5)]), (.int 3)])]),
  .expr (.pOut [(.call "filled" [(.new "Tank" [(.int (-2))]), (.int 10)])])]

end SpinelSem.FromRuby.TankExec

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.TankExec.Code

open SpinelSem

/-- `def __sr_instance_exec_1(s, a1, &k)` を翻訳した Lean のコード（引数はローカル変数 `s`, `a1`, `k`）。 -/
def «__sr_instance_exec_1» (call : Callee) : RubyM Value := do
  dispatch call (← var "k") "%exec" [← var "s", ← var "a1"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_instance_exec_1_eq» (call : Callee) : denote call TankExec.«__sr_instance_exec_1».body = «__sr_instance_exec_1» call := by
  simp only [TankExec.«__sr_instance_exec_1», «__sr_instance_exec_1», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Tank` の `def initialize(level)` を翻訳した Lean のコード。 -/
def Tank.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@level" (← var "level")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Tank.«initialize_eq» (call : Callee) : denote call TankExec.Tank.«initialize».body = Tank.«initialize» call := by
  simp only [TankExec.Tank.«initialize», Tank.«initialize», denote_unfold] <;> rfl

/-- `def filled(tank, k)` を翻訳した Lean のコード（引数はローカル変数 `tank`, `k`）。 -/
def «filled» (call : Callee) : RubyM Value := do
  callProcM call "__sr_instance_exec_1" [← var "tank", ← var "k"] (← procM false ["x"] [] (.binop .add (.binop .mul (.ivar "@level") (.var "x")) (.int 1))) true

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «filled_eq» (call : Callee) : denote call TankExec.«filled».body = «filled» call := by
  simp only [TankExec.«filled», «filled», denote_unfold] <;> rfl

end SpinelSem.FromRuby.TankExec.Code
