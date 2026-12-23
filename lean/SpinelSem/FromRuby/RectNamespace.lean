-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/rect_namespace.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RectNamespace

open SpinelSem

/-- `module Geometry` の `def self.scale(r, k)` -/
def Geometry.«self.scale» : MethodDef where
  name := "scale"
  params := ["r", "k"]
  body := (.new "Geometry__sr_Rect" [(.binop .mul (.send (.var "r") "w" []) (.var "k")), (.binop .mul (.send (.var "r") "h" []) (.var "k"))])

/-- `module Geometry` -/
def «Geometry» : ClassDef where
  name := "Geometry"
  members := []
  isModule := true
  smethods := [Geometry.«self.scale»]

/-- `class Geometry__sr_Rect` の `def initialize(w, h)` -/
def Geometry__sr_Rect.«initialize» : MethodDef where
  name := "initialize"
  params := ["w", "h"]
  body := (.seq (.ivarSet "@w" (.var "w")) (.ivarSet "@h" (.var "h")))

/-- `class Geometry__sr_Rect` の `def area()` -/
def Geometry__sr_Rect.«area» : MethodDef where
  name := "area"
  params := []
  body := (.binop .mul (.ivar "@w") (.ivar "@h"))

/-- `class Geometry__sr_Rect` -/
def «Geometry__sr_Rect» : ClassDef where
  name := "Geometry__sr_Rect"
  members := [.reader "w", .reader "h", .defn Geometry__sr_Rect.«initialize», .defn Geometry__sr_Rect.«area»]

/-- `tests/programs/rect_namespace.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Geometry»,
  .classDef «Geometry__sr_Rect»,
  .expr (.puts [(.send (.call "Geometry.scale" [(.new "Geometry__sr_Rect" [(.int 2), (.int 3)]), (.int 10)]) "area" [])])]

end SpinelSem.FromRuby.RectNamespace

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RectNamespace.Code

open SpinelSem

/-- `module Geometry` の `def self.scale(r, k)` を翻訳した Lean のコード。 -/
def Geometry.«self.scale» (call : Callee) : RubyM Value := do
  newObj call "Geometry__sr_Rect" [← binop .mul (← dispatch call (← var "r") "w" []) (← var "k"), ← binop .mul (← dispatch call (← var "r") "h" []) (← var "k")]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Geometry.«self.scale_eq» (call : Callee) : denote call RectNamespace.Geometry.«self.scale».body = Geometry.«self.scale» call := by
  simp only [RectNamespace.Geometry.«self.scale», Geometry.«self.scale», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Geometry__sr_Rect` の `def initialize(w, h)` を翻訳した Lean のコード。 -/
def Geometry__sr_Rect.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@w" (← var "w")
  ivarSet "@h" (← var "h")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Geometry__sr_Rect.«initialize_eq» (call : Callee) : denote call RectNamespace.Geometry__sr_Rect.«initialize».body = Geometry__sr_Rect.«initialize» call := by
  simp only [RectNamespace.Geometry__sr_Rect.«initialize», Geometry__sr_Rect.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Geometry__sr_Rect` の `def area()` を翻訳した Lean のコード。 -/
def Geometry__sr_Rect.«area» (call : Callee) : RubyM Value := do
  binop .mul (← ivar "@w") (← ivar "@h")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Geometry__sr_Rect.«area_eq» (call : Callee) : denote call RectNamespace.Geometry__sr_Rect.«area».body = Geometry__sr_Rect.«area» call := by
  simp only [RectNamespace.Geometry__sr_Rect.«area», Geometry__sr_Rect.«area», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RectNamespace.Code
