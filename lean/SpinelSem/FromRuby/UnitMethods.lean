-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/unit_methods.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.UnitMethods

open SpinelSem

/-- `class Units` の `def feet_to_inches(n)` -/
def Units.«feet_to_inches» : MethodDef where
  name := "feet_to_inches"
  params := ["n"]
  body := (.binop .mul (.var "n") (.int 12))

/-- `class Units` の `def yards_to_inches(n)` -/
def Units.«yards_to_inches» : MethodDef where
  name := "yards_to_inches"
  params := ["n"]
  body := (.binop .mul (.var "n") (.int 36))

/-- `class Units` -/
def «Units» : ClassDef where
  name := "Units"
  members := [.defn Units.«feet_to_inches», .defn Units.«yards_to_inches»]

/-- `tests/programs/unit_methods.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Units»,
  .expr (.assign "u" (.new "Units" [])),
  .expr (.pOut [(.send (.var "u") "feet_to_inches" [(.int 5)]), (.send (.var "u") "yards_to_inches" [(.int (-2))])])]

end SpinelSem.FromRuby.UnitMethods

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.UnitMethods.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Units` の `def feet_to_inches(n)` を翻訳した Lean のコード。 -/
def Units.«feet_to_inches» (call : Callee) : RubyM Value := do
  binop .mul (← var "n") (← lit 12)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Units.«feet_to_inches_eq» (call : Callee) : denote call UnitMethods.Units.«feet_to_inches».body = Units.«feet_to_inches» call := by
  simp only [UnitMethods.Units.«feet_to_inches», Units.«feet_to_inches», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Units` の `def yards_to_inches(n)` を翻訳した Lean のコード。 -/
def Units.«yards_to_inches» (call : Callee) : RubyM Value := do
  binop .mul (← var "n") (← lit 36)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Units.«yards_to_inches_eq» (call : Callee) : denote call UnitMethods.Units.«yards_to_inches».body = Units.«yards_to_inches» call := by
  simp only [UnitMethods.Units.«yards_to_inches», Units.«yards_to_inches», denote_unfold] <;> rfl

end SpinelSem.FromRuby.UnitMethods.Code
