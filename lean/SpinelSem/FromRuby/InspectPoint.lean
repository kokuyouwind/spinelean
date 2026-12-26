-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/inspect_point.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.InspectPoint

open SpinelSem

/-- `class Point` の `def initialize(x, y)` -/
def Point.«initialize» : MethodDef where
  name := "initialize"
  params := ["x", "y"]
  body := (.seq (.ivarSet "@x" (.var "x")) (.ivarSet "@y" (.var "y")))

/-- `class Point` の `def inspect()` -/
def Point.«inspect» : MethodDef where
  name := "inspect"
  params := []
  body := (.interp [(.str "("), (.seq (.assign "%bt1v" (.ivar "@x")) (.ite (.orOp (.isA (.var "%bt1v") "Array") (.isA (.var "%bt1v") "Hash")) (.send .nil "%conv" [(.str "%inspect"), (.var "%bt1v")]) (.var "%bt1v"))), (.str ", "), (.seq (.assign "%bt2v" (.ivar "@y")) (.ite (.orOp (.isA (.var "%bt2v") "Array") (.isA (.var "%bt2v") "Hash")) (.send .nil "%conv" [(.str "%inspect"), (.var "%bt2v")]) (.var "%bt2v"))), (.str ")")])

/-- `class Point` -/
def «Point» : ClassDef where
  name := "Point"
  members := [.defn Point.«initialize», .defn Point.«inspect»]

/-- `class Cell` の `def initialize(v)` -/
def Cell.«initialize» : MethodDef where
  name := "initialize"
  params := ["v"]
  body := (.seq (.ivarSet "@v" (.var "v")) (.ivarSet "@next" .nil))

/-- `class Cell` -/
def «Cell» : ClassDef where
  name := "Cell"
  members := [.defn Cell.«initialize»]

/-- `def show(x, y)` -/
def «show» : MethodDef where
  name := "show"
  params := ["x", "y"]
  body := (.pOut [(.new "Point" [(.var "x"), (.var "y")])])

/-- `def show_cell(v)` -/
def «show_cell» : MethodDef where
  name := "show_cell"
  params := ["v"]
  body := (.pOut [(.new "Cell" [(.var "v")])])

/-- `tests/programs/inspect_point.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Point»,
  .classDef «Cell»,
  .defn «show»,
  .defn «show_cell»,
  .expr (.call "show" [(.int 1), (.int 2)]),
  .expr (.call "show" [(.int (-3)), (.int 40)]),
  .expr (.call "show_cell" [(.int 5)]),
  .expr (.pOut [(.arr [(.new "Point" [(.int 0), (.int 7)]), (.new "Cell" [(.sym "a")])])])]

end SpinelSem.FromRuby.InspectPoint

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.InspectPoint.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Point` の `def initialize(x, y)` を翻訳した Lean のコード。 -/
def Point.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@x" (← var "x")
  ivarSet "@y" (← var "y")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Point.«initialize_eq» (call : Callee) : denote call InspectPoint.Point.«initialize».body = Point.«initialize» call := by
  simp only [InspectPoint.Point.«initialize», Point.«initialize», denote_unfold] <;> rfl

/-- `class Point` の `def inspect()` を翻訳した Lean のコード。 -/
def Point.«inspect» (call : Callee) : RubyM Value := do
  interp [← strLit "(", ← (do let _ ← assign "%bt1v" (← ivar "@x"); (if (← orM (do isAM "Array" (← var "%bt1v")) (do isAM "Hash" (← var "%bt1v"))).truthy then (do dispatch call .nil "%conv" [← strLit "%inspect", ← var "%bt1v"]) else (do var "%bt1v"))), ← strLit ", ", ← (do let _ ← assign "%bt2v" (← ivar "@y"); (if (← orM (do isAM "Array" (← var "%bt2v")) (do isAM "Hash" (← var "%bt2v"))).truthy then (do dispatch call .nil "%conv" [← strLit "%inspect", ← var "%bt2v"]) else (do var "%bt2v"))), ← strLit ")"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Point.«inspect_eq» (call : Callee) : denote call InspectPoint.Point.«inspect».body = Point.«inspect» call := by
  simp only [InspectPoint.Point.«inspect», Point.«inspect», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Cell` の `def initialize(v)` を翻訳した Lean のコード。 -/
def Cell.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@v" (← var "v")
  ivarSet "@next" .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Cell.«initialize_eq» (call : Callee) : denote call InspectPoint.Cell.«initialize».body = Cell.«initialize» call := by
  simp only [InspectPoint.Cell.«initialize», Cell.«initialize», denote_unfold] <;> rfl

/-- `def show(x, y)` を翻訳した Lean のコード（引数はローカル変数 `x`, `y`）。 -/
def «show» (call : Callee) : RubyM Value := do
  pM call [← newObj call "Point" [← var "x", ← var "y"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «show_eq» (call : Callee) : denote call InspectPoint.«show».body = «show» call := by
  simp only [InspectPoint.«show», «show», denote_unfold] <;> rfl

/-- `def show_cell(v)` を翻訳した Lean のコード（引数はローカル変数 `v`）。 -/
def «show_cell» (call : Callee) : RubyM Value := do
  pM call [← newObj call "Cell" [← var "v"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «show_cell_eq» (call : Callee) : denote call InspectPoint.«show_cell».body = «show_cell» call := by
  simp only [InspectPoint.«show_cell», «show_cell», denote_unfold] <;> rfl

end SpinelSem.FromRuby.InspectPoint.Code
