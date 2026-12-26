-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/same_labels.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.SameLabels

open SpinelSem

/-- `class Label` の `def initialize(id)` -/
def Label.«initialize» : MethodDef where
  name := "initialize"
  params := ["id"]
  body := (.ivarSet "@id" (.var "id"))

/-- `class Label` の `def ==(other)` -/
def Label.«==» : MethodDef where
  name := "=="
  params := ["other"]
  body := (.andOp (.isA (.var "other") "Label") (.send .nil "%conv" [(.str "%nest_eq"), (.send .self "id" []), (.send (.var "other") "id" [])]))

/-- `class Label` -/
def «Label» : ClassDef where
  name := "Label"
  members := [.reader "id", .defn Label.«initialize», .defn Label.«==», .writer "%frozen"]

/-- `def same_labels?(a, b)` -/
def «same_labels?» : MethodDef where
  name := "same_labels?"
  params := ["a", "b"]
  body := (.send .nil "%conv" [(.str "%nest_eq"), (.arr [(.var "a")]), (.arr [(.var "b")])])

/-- `tests/programs/same_labels.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Label»,
  .defn «same_labels?»,
  .expr (.pOut [(.call "same_labels?" [(.new "Label" [(.int 3)]), (.new "Label" [(.int 3)])])]),
  .expr (.pOut [(.call "same_labels?" [(.new "Label" [(.int 3)]), (.new "Label" [(.int 4)])])]),
  .expr (.assign "one" (.new "Label" [(.int 5)])),
  .expr (.pOut [(.call "same_labels?" [(.var "one"), (.var "one")])]),
  .expr (.pOut [(.send (.seq (.assign "%nest1" (.arr [(.arr [(.new "Label" [(.int 1)]), (.int 10)]), (.arr [(.new "Label" [(.int 2)]), (.int 20)])])) (.seq (.assign "%nest2" (.new "Label" [(.int 2)])) (.ite (.isA (.var "%nest1") "Array") (.send .nil "%conv" [(.str "%nest_find"), (.str "assoc"), (.var "%nest1"), (.var "%nest2")]) (.send (.var "%nest1") "assoc" [(.var "%nest2")])))) "[]" [(.int 1)])])]

end SpinelSem.FromRuby.SameLabels

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.SameLabels.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Label` の `def initialize(id)` を翻訳した Lean のコード。 -/
def Label.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@id" (← var "id")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Label.«initialize_eq» (call : Callee) : denote call SameLabels.Label.«initialize».body = Label.«initialize» call := by
  simp only [SameLabels.Label.«initialize», Label.«initialize», denote_unfold] <;> rfl

/-- `class Label` の `def ==(other)` を翻訳した Lean のコード。 -/
def Label.«==» (call : Callee) : RubyM Value := do
  andM (do isAM "Label" (← var "other")) (do dispatch call .nil "%conv" [← strLit "%nest_eq", ← dispatch call (← selfVal) "id" [], ← dispatch call (← var "other") "id" []])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Label.«==_eq» (call : Callee) : denote call SameLabels.Label.«==».body = Label.«==» call := by
  simp only [SameLabels.Label.«==», Label.«==», denote_unfold] <;> rfl

/-- `def same_labels?(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «same_labels?» (call : Callee) : RubyM Value := do
  dispatch call .nil "%conv" [← strLit "%nest_eq", ← arrLit [← var "a"], ← arrLit [← var "b"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «same_labels?_eq» (call : Callee) : denote call SameLabels.«same_labels?».body = «same_labels?» call := by
  simp only [SameLabels.«same_labels?», «same_labels?», denote_unfold] <;> rfl

end SpinelSem.FromRuby.SameLabels.Code
