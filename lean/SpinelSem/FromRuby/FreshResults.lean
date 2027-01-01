-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/fresh_results.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.FreshResults

open SpinelSem

/-- `class Label` の `def initialize(name)` -/
def Label.«initialize» : MethodDef where
  name := "initialize"
  params := ["name"]
  body := (.ivarSet "@name" (.var "name"))

/-- `class Label` の `def tag()` -/
def Label.«tag» : MethodDef where
  name := "tag"
  params := []
  body := (.send (.binop .add (.ivar "@name") (.str ":")) "%str_new" [])

/-- `class Label` の `def plain()` -/
def Label.«plain» : MethodDef where
  name := "plain"
  params := []
  body := (.ivar "@name")

/-- `class Label` -/
def «Label» : ClassDef where
  name := "Label"
  members := [.defn Label.«initialize», .defn Label.«tag», .defn Label.«plain»]

/-- `tests/programs/fresh_results.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Label»,
  .expr (.assign "words" (.send (.str "red green blue") "%fresh" [(.str "split"), (.str " ")])),
  .expr (.sendBlock (.var "words") "each" [] ["w"] ["w"] (.send (.var "w") "<<" [(.str "!")])),
  .expr (.pOut [(.var "words")]),
  .expr (.assign "cs" (.send (.str "ab") "%fresh" [(.str "chars")])),
  .expr (.sendBlock (.var "cs") "each" [] ["ch"] ["ch"] (.send (.var "ch") "upcase!" [])),
  .expr (.pOut [(.var "cs")]),
  .expr (.assign "n" (.send (.int 42) "%fresh" [(.str "to_s")])),
  .expr (.send (.var "n") "<<" [(.str "nd")]),
  .expr (.puts [(.var "n")]),
  .expr (.assign "up" (.send (.str "abc") "%fresh" [(.str "upcase")])),
  .expr (.send (.var "up") "insert" [(.int 1), (.str "-")]),
  .expr (.puts [(.var "up")]),
  .expr (.assign "ids" (.arr [])),
  .expr (.sendBlock (.int 3) "times" [] ["i"] ["i"] (.send (.var "ids") "<<" [(.send (.var "i") "%fresh" [(.str "to_s")])])),
  .expr (.send (.send (.var "ids") "[]" [(.int 0)]) "<<" [(.send .nil "%conv" [(.str "%str_lit"), (.str "x")])]),
  .expr (.pOut [(.var "ids")]),
  .expr (.assign "counts" (.hash [.nil])),
  .expr (.sendBlock (.send (.str "a b a") "%fresh" [(.str "split"), (.str " ")]) "each" [] ["w"] ["w"] (.send (.var "counts") "[]=" [(.var "w"), (.binop .add (.orOp (.send (.var "counts") "[]" [(.var "w")]) (.int 0)) (.int 1))])),
  .expr (.pOut [(.var "counts")]),
  .expr (.assign "name" (.send (.str "ruby") "%str_new" [])),
  .expr (.assign "label" (.new "Label" [(.var "name")])),
  .expr (.assign "t" (.send (.var "label") "tag" [])),
  .expr (.send (.var "t") "<<" [(.str " lang")]),
  .expr (.puts [(.var "t")]),
  .expr (.puts [(.var "name")]),
  .expr (.assign "s" (.send (.var "label") "plain" [])),
  .expr (.send (.var "s") "<<" [(.str "!")]),
  .expr (.puts [(.var "name")])]

end SpinelSem.FromRuby.FreshResults

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.FreshResults.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Label` の `def initialize(name)` を翻訳した Lean のコード。 -/
def Label.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@name" (← var "name")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Label.«initialize_eq» (call : Callee) : denote call FreshResults.Label.«initialize».body = Label.«initialize» call := by
  simp only [FreshResults.Label.«initialize», Label.«initialize», denote_unfold] <;> rfl

/-- `class Label` の `def tag()` を翻訳した Lean のコード。 -/
def Label.«tag» (call : Callee) : RubyM Value := do
  dispatch call (← binop .add (← ivar "@name") (← strLit ":")) "%str_new" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Label.«tag_eq» (call : Callee) : denote call FreshResults.Label.«tag».body = Label.«tag» call := by
  simp only [FreshResults.Label.«tag», Label.«tag», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Label` の `def plain()` を翻訳した Lean のコード。 -/
def Label.«plain» (call : Callee) : RubyM Value := do
  ivar "@name"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Label.«plain_eq» (call : Callee) : denote call FreshResults.Label.«plain».body = Label.«plain» call := by
  simp only [FreshResults.Label.«plain», Label.«plain», denote_unfold] <;> rfl

end SpinelSem.FromRuby.FreshResults.Code
