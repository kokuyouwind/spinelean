-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/case_bands.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.CaseBands

open SpinelSem

/-- `def __sr_eqq(p, v)` -/
def «__sr_eqq» : MethodDef where
  name := "__sr_eqq"
  params := ["p", "v"]
  body := (.ite (.isA (.var "p") "String") (.binop .eq (.var "p") (.var "v")) (.ite (.andOp (.notOp (.isA (.var "p") "Proc")) (.send (.var "p") "respond_to?" [(.sym "__sr_case_eq")])) (.send (.var "p") "__sr_case_eq" [(.var "v")]) (.send (.var "p") "===" [(.var "v")])))

/-- `class Band` の `def initialize(low, high)` -/
def Band.«initialize» : MethodDef where
  name := "initialize"
  params := ["low", "high"]
  body := (.seq (.ivarSet "@low" (.var "low")) (.ivarSet "@high" (.var "high")))

/-- `class Band` の `def __sr_case_eq(x)` -/
def Band.«__sr_case_eq» : MethodDef where
  name := "__sr_case_eq"
  params := ["x"]
  body := (.andOp (.binop .le (.ivar "@low") (.var "x")) (.binop .le (.var "x") (.ivar "@high")))

/-- `class Band` -/
def «Band» : ClassDef where
  name := "Band"
  members := [.defn Band.«initialize», .defn Band.«__sr_case_eq»]

/-- `def label(x, cold, hot)` -/
def «label» : MethodDef where
  name := "label"
  params := ["x", "cold", "hot"]
  body := (.seq (.assign "__sr_1" (.var "x")) (.ite (.call "__sr_eqq" [(.var "cold"), (.var "__sr_1")]) (.str "cold") (.ite (.call "__sr_eqq" [(.var "hot"), (.var "__sr_1")]) (.str "hot") (.str "mild"))))

/-- `tests/programs/case_bands.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__sr_eqq»,
  .classDef «Band»,
  .defn «label»,
  .expr (.assign "cold" (.new "Band" [(.int (-10)), (.int 5)])),
  .expr (.assign "hot" (.new "Band" [(.int 28), (.int 40)])),
  .expr (.sendBlock (.arr [(.int (-3)), (.int 5), (.int 6), (.int 27), (.int 28), (.int 41)]) "each" [] ["x"] ["x"] (.puts [(.interp [(.var "x"), (.str " "), (.call "label" [(.var "x"), (.var "cold"), (.var "hot")])])])),
  .expr (.pOut [(.call "__sr_eqq" [(.var "cold"), (.int 0)]), (.call "__sr_eqq" [(.var "hot"), (.int 0)])])]

end SpinelSem.FromRuby.CaseBands

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.CaseBands.Code

open SpinelSem

/-- `def __sr_eqq(p, v)` を翻訳した Lean のコード（引数はローカル変数 `p`, `v`）。 -/
def «__sr_eqq» (call : Callee) : RubyM Value := do
  if (← isAM "String" (← var "p")).truthy then
    binop .eq (← var "p") (← var "v")
  else
    if (← andM (do notM (← isAM "Proc" (← var "p"))) (do dispatch call (← var "p") "respond_to?" [← symLit "__sr_case_eq"])).truthy then
      dispatch call (← var "p") "__sr_case_eq" [← var "v"]
    else
      dispatch call (← var "p") "===" [← var "v"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_eqq_eq» (call : Callee) : denote call CaseBands.«__sr_eqq».body = «__sr_eqq» call := by
  simp only [CaseBands.«__sr_eqq», «__sr_eqq», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Band` の `def initialize(low, high)` を翻訳した Lean のコード。 -/
def Band.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@low" (← var "low")
  ivarSet "@high" (← var "high")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Band.«initialize_eq» (call : Callee) : denote call CaseBands.Band.«initialize».body = Band.«initialize» call := by
  simp only [CaseBands.Band.«initialize», Band.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Band` の `def __sr_case_eq(x)` を翻訳した Lean のコード。 -/
def Band.«__sr_case_eq» (call : Callee) : RubyM Value := do
  andM (do binop .le (← ivar "@low") (← var "x")) (do binop .le (← var "x") (← ivar "@high"))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Band.«__sr_case_eq_eq» (call : Callee) : denote call CaseBands.Band.«__sr_case_eq».body = Band.«__sr_case_eq» call := by
  simp only [CaseBands.Band.«__sr_case_eq», Band.«__sr_case_eq», denote_unfold] <;> rfl

/-- `def label(x, cold, hot)` を翻訳した Lean のコード（引数はローカル変数 `x`, `cold`, `hot`）。 -/
def «label» (call : Callee) : RubyM Value := do
  let _ ← assign "__sr_1" (← var "x")
  if (← call "__sr_eqq" [← var "cold", ← var "__sr_1"]).truthy then
    strLit "cold"
  else
    if (← call "__sr_eqq" [← var "hot", ← var "__sr_1"]).truthy then
      strLit "hot"
    else
      strLit "mild"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «label_eq» (call : Callee) : denote call CaseBands.«label».body = «label» call := by
  simp only [CaseBands.«label», «label», denote_unfold] <;> rfl

end SpinelSem.FromRuby.CaseBands.Code
