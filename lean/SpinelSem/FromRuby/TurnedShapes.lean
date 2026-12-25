-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/turned_shapes.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.TurnedShapes

open SpinelSem

/-- `Rect = Struct.new(:width, :height)` -/
def «Rect» : ClassDef where
  name := "Rect"
  members := []
  struct := some ["width", "height"]

/-- `Tile = Data.define(:width, :height)` -/
def «Tile» : ClassDef where
  name := "Tile"
  members := []
  struct := some ["width", "height"]
  data := true

/-- `def turned_width(shape, width, height)` -/
def «turned_width» : MethodDef where
  name := "turned_width"
  params := ["shape", "width", "height"]
  body := (.seq (.assign "made" (.send (.var "shape") "[]" [(.var "width"), (.var "height")])) (.seq (.assign "turned" (.send (.var "shape") "[]" [(.send (.var "made") "height" []), (.send (.var "made") "width" [])])) (.send (.var "turned") "width" [])))

/-- `tests/programs/turned_shapes.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Rect»,
  .classDef «Tile»,
  .defn «turned_width»,
  .expr (.sendBlock (.arr [(.send .nil "%conv" [(.str "%class_const"), (.str "Rect")]), (.send .nil "%conv" [(.str "%class_const"), (.str "Tile")])]) "each" [] ["shape"] ["shape"] (.puts [(.call "turned_width" [(.var "shape"), (.int 3), (.int 4)])])),
  .expr (.pOut [(.call "turned_width" [(.send .nil "%conv" [(.str "%class_const"), (.str "Tile")]), (.int 5), (.int 8)])])]

end SpinelSem.FromRuby.TurnedShapes

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.TurnedShapes.Code

open SpinelSem

/-- `def turned_width(shape, width, height)` を翻訳した Lean のコード（引数はローカル変数 `shape`, `width`, `height`）。 -/
def «turned_width» (call : Callee) : RubyM Value := do
  let _ ← assign "made" (← dispatch call (← var "shape") "[]" [← var "width", ← var "height"])
  let _ ← assign "turned" (← dispatch call (← var "shape") "[]" [← dispatch call (← var "made") "height" [], ← dispatch call (← var "made") "width" []])
  dispatch call (← var "turned") "width" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «turned_width_eq» (call : Callee) : denote call TurnedShapes.«turned_width».body = «turned_width» call := by
  simp only [TurnedShapes.«turned_width», «turned_width», denote_unfold] <;> rfl

end SpinelSem.FromRuby.TurnedShapes.Code
