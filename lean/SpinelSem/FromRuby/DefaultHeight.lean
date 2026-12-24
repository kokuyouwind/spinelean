-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/default_height.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.DefaultHeight

open SpinelSem

/-- `class Rect` の `def initialize(w, h = :"%unset")` -/
def Rect.«initialize» : MethodDef where
  name := "initialize"
  params := ["w", "h"]
  body := (.seq (.ite (.isA (.var "h") "Symbol") (.ite (.binop .eq (.var "h") (.sym "%unset")) (.assign "h" (.send .self "double" [(.var "w")])) .nil) .nil) (.seq (.ivarSet "@w" (.var "w")) (.ivarSet "@h" (.var "h"))))
  defaults := [(.sym "%unset")]

/-- `class Rect` の `def double(n)` -/
def Rect.«double» : MethodDef where
  name := "double"
  params := ["n"]
  body := (.binop .mul (.var "n") (.int 2))

/-- `class Rect` の `def area()` -/
def Rect.«area» : MethodDef where
  name := "area"
  params := []
  body := (.binop .mul (.ivar "@w") (.ivar "@h"))

/-- `class Rect` -/
def «Rect» : ClassDef where
  name := "Rect"
  members := [.defn Rect.«initialize», .defn Rect.«double», .defn Rect.«area», .writer "%frozen"]

/-- `def square_pair(w)` -/
def «square_pair» : MethodDef where
  name := "square_pair"
  params := ["w"]
  body := (.send (.new "Rect" [(.var "w")]) "area" [])

/-- `def plain_area(w, h)` -/
def «plain_area» : MethodDef where
  name := "plain_area"
  params := ["w", "h"]
  body := (.send (.new "Rect" [(.var "w"), (.var "h")]) "area" [])

/-- `tests/programs/default_height.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Rect»,
  .defn «square_pair»,
  .defn «plain_area»,
  .expr (.pOut [(.call "square_pair" [(.int 3)]), (.call "plain_area" [(.int 3), (.int 4)]), (.call "square_pair" [(.int 0)])])]

end SpinelSem.FromRuby.DefaultHeight

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.DefaultHeight.Code

open SpinelSem

/-- `class Rect` の `def initialize(w, h = :"%unset")` を翻訳した Lean のコード。 -/
def Rect.«initialize» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "Symbol" (← var "h")).truthy then (do
      if (← binop .eq (← var "h") (← symLit "%unset")).truthy then
        assign "h" (← dispatch call (← selfVal) "double" [← var "w"])
      else
        pure .nil
    ) else (do
      pure .nil
    )
  let _ ← ivarSet "@w" (← var "w")
  ivarSet "@h" (← var "h")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Rect.«initialize_eq» (call : Callee) : denote call DefaultHeight.Rect.«initialize».body = Rect.«initialize» call := by
  simp only [DefaultHeight.Rect.«initialize», Rect.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Rect` の `def double(n)` を翻訳した Lean のコード。 -/
def Rect.«double» (call : Callee) : RubyM Value := do
  binop .mul (← var "n") (← lit 2)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Rect.«double_eq» (call : Callee) : denote call DefaultHeight.Rect.«double».body = Rect.«double» call := by
  simp only [DefaultHeight.Rect.«double», Rect.«double», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Rect` の `def area()` を翻訳した Lean のコード。 -/
def Rect.«area» (call : Callee) : RubyM Value := do
  binop .mul (← ivar "@w") (← ivar "@h")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Rect.«area_eq» (call : Callee) : denote call DefaultHeight.Rect.«area».body = Rect.«area» call := by
  simp only [DefaultHeight.Rect.«area», Rect.«area», denote_unfold] <;> rfl

/-- `def square_pair(w)` を翻訳した Lean のコード（引数はローカル変数 `w`）。 -/
def «square_pair» (call : Callee) : RubyM Value := do
  dispatch call (← newObj call "Rect" [← var "w"]) "area" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «square_pair_eq» (call : Callee) : denote call DefaultHeight.«square_pair».body = «square_pair» call := by
  simp only [DefaultHeight.«square_pair», «square_pair», denote_unfold] <;> rfl

/-- `def plain_area(w, h)` を翻訳した Lean のコード（引数はローカル変数 `w`, `h`）。 -/
def «plain_area» (call : Callee) : RubyM Value := do
  dispatch call (← newObj call "Rect" [← var "w", ← var "h"]) "area" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «plain_area_eq» (call : Callee) : denote call DefaultHeight.«plain_area».body = «plain_area» call := by
  simp only [DefaultHeight.«plain_area», «plain_area», denote_unfold] <;> rfl

end SpinelSem.FromRuby.DefaultHeight.Code
