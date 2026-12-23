-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/shape_registry.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ShapeRegistry

open SpinelSem

/-- `class Shape` の `def initialize(n)` -/
def Shape.«initialize» : MethodDef where
  name := "initialize"
  params := ["n"]
  body := (.ivarSet "@size" (.var "n"))

/-- `class Shape` の `def scale(k)` -/
def Shape.«scale» : MethodDef where
  name := "scale"
  params := ["k"]
  body := (.send .nil "%conv" [(.str "%class_new"), (.send .nil "%conv" [(.str "%class"), .self]), (.binop .mul (.ivar "@size") (.var "k"))])

/-- `class Shape` の `def area()` -/
def Shape.«area» : MethodDef where
  name := "area"
  params := []
  body := (.int 0)

/-- `class Shape` の `def self.inherited(k)` -/
def Shape.«self.inherited» : MethodDef where
  name := "inherited"
  params := ["k"]
  body := (.send (.const "Shape::KINDS") "<<" [(.var "k")])

/-- `class Shape` の `def self.build(i, n)` -/
def Shape.«self.build» : MethodDef where
  name := "build"
  params := ["i", "n"]
  body := (.send .nil "%conv" [(.str "%class_new"), (.send (.const "Shape::KINDS") "[]" [(.var "i")]), (.var "n")])

/-- `class Shape` -/
def «Shape» : ClassDef where
  name := "Shape"
  members := [.reader "size", .defn Shape.«initialize», .defn Shape.«scale», .defn Shape.«area»]
  smethods := [Shape.«self.inherited», Shape.«self.build»]

/-- `class Square < Shape` -/
def «Square» : ClassDef where
  name := "Square"
  members := []
  parent := some "Shape"

/-- `class Square` の `def area()` -/
def Square.«area» : MethodDef where
  name := "area"
  params := []
  body := (.binop .mul (.send .self "size" []) (.send .self "size" []))

/-- `class Square < Shape`（本体の続き） -/
def «Square%2» : ClassDef where
  name := "Square"
  members := [.defn Square.«area»]
  parent := some "Shape"
  again := true

/-- `class Bar < Shape` -/
def «Bar» : ClassDef where
  name := "Bar"
  members := []
  parent := some "Shape"

/-- `class Bar` の `def area()` -/
def Bar.«area» : MethodDef where
  name := "area"
  params := []
  body := (.binop .mul (.send .self "size" []) (.int 2))

/-- `class Bar < Shape`（本体の続き） -/
def «Bar%2» : ClassDef where
  name := "Bar"
  members := [.defn Bar.«area»]
  parent := some "Shape"
  again := true

/-- `tests/programs/shape_registry.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Shape»,
  .expr (.constSet "Shape::KINDS" (.arr [])),
  .classDef «Square»,
  .expr (.call "Shape.inherited" [(.send .nil "%conv" [(.str "%class_const"), (.str "Square")])]),
  .classDef «Square%2»,
  .classDef «Bar»,
  .expr (.call "Shape.inherited" [(.send .nil "%conv" [(.str "%class_const"), (.str "Bar")])]),
  .classDef «Bar%2»,
  .expr (.pOut [(.const "Shape::KINDS")]),
  .expr (.puts [(.send (.send (.call "Shape.build" [(.int 0), (.int 3)]) "scale" [(.int 2)]) "area" [])]),
  .expr (.puts [(.send (.send (.call "Shape.build" [(.int 1), (.int 3)]) "scale" [(.int 2)]) "area" [])]),
  .expr (.pOut [(.send .nil "%conv" [(.str "%class"), (.send (.call "Shape.build" [(.int 1), (.int 3)]) "scale" [(.int 2)])])])]

end SpinelSem.FromRuby.ShapeRegistry

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ShapeRegistry.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Shape` の `def initialize(n)` を翻訳した Lean のコード。 -/
def Shape.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@size" (← var "n")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Shape.«initialize_eq» (call : Callee) : denote call ShapeRegistry.Shape.«initialize».body = Shape.«initialize» call := by
  simp only [ShapeRegistry.Shape.«initialize», Shape.«initialize», denote_unfold] <;> rfl

/-- `class Shape` の `def scale(k)` を翻訳した Lean のコード。 -/
def Shape.«scale» (call : Callee) : RubyM Value := do
  dispatch call .nil "%conv" [← strLit "%class_new", ← dispatch call .nil "%conv" [← strLit "%class", ← selfVal], ← binop .mul (← ivar "@size") (← var "k")]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Shape.«scale_eq» (call : Callee) : denote call ShapeRegistry.Shape.«scale».body = Shape.«scale» call := by
  simp only [ShapeRegistry.Shape.«scale», Shape.«scale», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Shape` の `def area()` を翻訳した Lean のコード。 -/
def Shape.«area» (call : Callee) : RubyM Value := do
  lit 0

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Shape.«area_eq» (call : Callee) : denote call ShapeRegistry.Shape.«area».body = Shape.«area» call := by
  simp only [ShapeRegistry.Shape.«area», Shape.«area», denote_unfold] <;> rfl

/-- `class Shape` の `def self.inherited(k)` を翻訳した Lean のコード。 -/
def Shape.«self.inherited» (call : Callee) : RubyM Value := do
  dispatch call (← constM "Shape::KINDS") "<<" [← var "k"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Shape.«self.inherited_eq» (call : Callee) : denote call ShapeRegistry.Shape.«self.inherited».body = Shape.«self.inherited» call := by
  simp only [ShapeRegistry.Shape.«self.inherited», Shape.«self.inherited», denote_unfold] <;> rfl

/-- `class Shape` の `def self.build(i, n)` を翻訳した Lean のコード。 -/
def Shape.«self.build» (call : Callee) : RubyM Value := do
  dispatch call .nil "%conv" [← strLit "%class_new", ← dispatch call (← constM "Shape::KINDS") "[]" [← var "i"], ← var "n"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Shape.«self.build_eq» (call : Callee) : denote call ShapeRegistry.Shape.«self.build».body = Shape.«self.build» call := by
  simp only [ShapeRegistry.Shape.«self.build», Shape.«self.build», denote_unfold] <;> rfl

/-- `class Square` の `def area()` を翻訳した Lean のコード。 -/
def Square.«area» (call : Callee) : RubyM Value := do
  binop .mul (← dispatch call (← selfVal) "size" []) (← dispatch call (← selfVal) "size" [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Square.«area_eq» (call : Callee) : denote call ShapeRegistry.Square.«area».body = Square.«area» call := by
  simp only [ShapeRegistry.Square.«area», Square.«area», denote_unfold] <;> rfl

/-- `class Bar` の `def area()` を翻訳した Lean のコード。 -/
def Bar.«area» (call : Callee) : RubyM Value := do
  binop .mul (← dispatch call (← selfVal) "size" []) (← lit 2)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Bar.«area_eq» (call : Callee) : denote call ShapeRegistry.Bar.«area».body = Bar.«area» call := by
  simp only [ShapeRegistry.Bar.«area», Bar.«area», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ShapeRegistry.Code
