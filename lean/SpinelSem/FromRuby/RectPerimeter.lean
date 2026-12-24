-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/rect_perimeter.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RectPerimeter

open SpinelSem

/-- `class Rect` の `def initialize(width, height)` -/
def Rect.«initialize» : MethodDef where
  name := "initialize"
  params := ["width", "height"]
  body := (.seq (.ivarSet "@width" (.var "width")) (.ivarSet "@height" (.var "height")))

/-- `class Rect` の `def area()` -/
def Rect.«area» : MethodDef where
  name := "area"
  params := []
  body := (.binop .mul (.ivar "@width") (.ivar "@height"))

/-- `class Rect` の `def perimeter(*args)` -/
def Rect.«perimeter» : MethodDef where
  name := "perimeter"
  params := []
  body := (.ite (.binop .eq (.sym "perimeter") (.sym "perimeter")) (.binop .mul (.binop .add (.ivar "@width") (.ivar "@height")) (.int 2)) (.raiseC "NoMethodError" (.interp [(.str "undefined method 'perimeter' for an instance of "), (.send .nil "%conv" [(.str "%class"), .self])])))
  rest := some "args"

/-- `class Rect` の `def volume(*__sr_rest)` -/
def Rect.«volume» : MethodDef where
  name := "volume"
  params := []
  body := (.raiseC "NoMethodError" (.interp [(.str "undefined method 'volume' for an instance of "), (.send .nil "%conv" [(.str "%class"), .self])]))
  rest := some "__sr_rest"

/-- `class Rect` の `def __sr_answers_perimeter()` -/
def Rect.«__sr_answers_perimeter» : MethodDef where
  name := "__sr_answers_perimeter"
  params := []
  body := (.orOp (.binop .eq (.sym "perimeter") (.sym "perimeter")) (.bool false))

/-- `class Rect` の `def __sr_answers_volume()` -/
def Rect.«__sr_answers_volume» : MethodDef where
  name := "__sr_answers_volume"
  params := []
  body := (.orOp (.binop .eq (.sym "volume") (.sym "perimeter")) (.bool false))

/-- `class Rect` -/
def «Rect» : ClassDef where
  name := "Rect"
  members := [.defn Rect.«initialize», .defn Rect.«area», .defn Rect.«perimeter», .defn Rect.«volume», .defn Rect.«__sr_answers_perimeter», .defn Rect.«__sr_answers_volume»]

/-- `tests/programs/rect_perimeter.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Rect»,
  .expr (.assign "r" (.new "Rect" [(.int 3), (.int 4)])),
  .expr (.pOut [(.send (.var "r") "area" []), (.send (.var "r") "perimeter" [])]),
  .expr (.pOut [(.seq (.assign "__sr_1" (.var "r")) (.ite (.isA (.var "__sr_1") "Rect") (.ite (.send (.var "__sr_1") "__sr_answers_perimeter" []) (.bool true) (.bool false)) (.send (.var "__sr_1") "respond_to?" [(.sym "perimeter")]))), (.seq (.assign "__sr_2" (.var "r")) (.ite (.isA (.var "__sr_2") "Rect") (.ite (.send (.var "__sr_2") "__sr_answers_volume" []) (.bool true) (.bool false)) (.send (.var "__sr_2") "respond_to?" [(.sym "volume")])))]),
  .expr (.rescue (.send (.var "r") "volume" []) [{ classes := ["NoMethodError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])])]

end SpinelSem.FromRuby.RectPerimeter

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RectPerimeter.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Rect` の `def initialize(width, height)` を翻訳した Lean のコード。 -/
def Rect.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@width" (← var "width")
  ivarSet "@height" (← var "height")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Rect.«initialize_eq» (call : Callee) : denote call RectPerimeter.Rect.«initialize».body = Rect.«initialize» call := by
  simp only [RectPerimeter.Rect.«initialize», Rect.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Rect` の `def area()` を翻訳した Lean のコード。 -/
def Rect.«area» (call : Callee) : RubyM Value := do
  binop .mul (← ivar "@width") (← ivar "@height")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Rect.«area_eq» (call : Callee) : denote call RectPerimeter.Rect.«area».body = Rect.«area» call := by
  simp only [RectPerimeter.Rect.«area», Rect.«area», denote_unfold] <;> rfl

/-- `class Rect` の `def perimeter(*args)` を翻訳した Lean のコード。 -/
def Rect.«perimeter» (call : Callee) : RubyM Value := do
  if (← binop .eq (← symLit "perimeter") (← symLit "perimeter")).truthy then
    binop .mul (← binop .add (← ivar "@width") (← ivar "@height")) (← lit 2)
  else
    raiseCM "NoMethodError" (← interp [← strLit "undefined method 'perimeter' for an instance of ", ← dispatch call .nil "%conv" [← strLit "%class", ← selfVal]])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Rect.«perimeter_eq» (call : Callee) : denote call RectPerimeter.Rect.«perimeter».body = Rect.«perimeter» call := by
  simp only [RectPerimeter.Rect.«perimeter», Rect.«perimeter», denote_unfold] <;> rfl

/-- `class Rect` の `def volume(*__sr_rest)` を翻訳した Lean のコード。 -/
def Rect.«volume» (call : Callee) : RubyM Value := do
  raiseCM "NoMethodError" (← interp [← strLit "undefined method 'volume' for an instance of ", ← dispatch call .nil "%conv" [← strLit "%class", ← selfVal]])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Rect.«volume_eq» (call : Callee) : denote call RectPerimeter.Rect.«volume».body = Rect.«volume» call := by
  simp only [RectPerimeter.Rect.«volume», Rect.«volume», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Rect` の `def __sr_answers_perimeter()` を翻訳した Lean のコード。 -/
def Rect.«__sr_answers_perimeter» (call : Callee) : RubyM Value := do
  orM (do binop .eq (← symLit "perimeter") (← symLit "perimeter")) (do pure (.bool false))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Rect.«__sr_answers_perimeter_eq» (call : Callee) : denote call RectPerimeter.Rect.«__sr_answers_perimeter».body = Rect.«__sr_answers_perimeter» call := by
  simp only [RectPerimeter.Rect.«__sr_answers_perimeter», Rect.«__sr_answers_perimeter», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Rect` の `def __sr_answers_volume()` を翻訳した Lean のコード。 -/
def Rect.«__sr_answers_volume» (call : Callee) : RubyM Value := do
  orM (do binop .eq (← symLit "volume") (← symLit "perimeter")) (do pure (.bool false))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Rect.«__sr_answers_volume_eq» (call : Callee) : denote call RectPerimeter.Rect.«__sr_answers_volume».body = Rect.«__sr_answers_volume» call := by
  simp only [RectPerimeter.Rect.«__sr_answers_volume», Rect.«__sr_answers_volume», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RectPerimeter.Code
