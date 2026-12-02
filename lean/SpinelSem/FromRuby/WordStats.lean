-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/word_stats.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.WordStats

open SpinelSem

/-- `class WordList` の `def initialize(words)` -/
def WordList.«initialize» : MethodDef where
  name := "initialize"
  params := ["words"]
  body := (.ivarSet "@words" (.var "words"))

/-- `class WordList` の `def each()` -/
def WordList.«each» : MethodDef where
  name := "each"
  params := []
  body := (.seq (.sendBlock (.ivar "@words") "each" [] ["w"] ["w"] (.yield [(.var "w")])) .self)

/-- `class WordList` -/
def «WordList» : ClassDef where
  name := "WordList"
  members := [.defn WordList.«initialize», .defn WordList.«each»]
  includes := ["Enumerable"]

/-- `tests/programs/word_stats.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «WordList»,
  .expr (.assign "list" (.new "WordList" [(.arr [(.str "pear"), (.str "fig"), (.str "apple"), (.str "kiwi"), (.str "plum")])])),
  .expr (.pOut [(.sendBlock (.var "list") "group_by" [] ["w"] ["w"] (.send (.var "w") "length" []))]),
  .expr (.pOut [(.sendBlock (.sendBlock (.var "list") "map" [] ["w"] ["w"] (.send (.var "w") "length" [])) "each_with_object" [(.hash [.nil])] ["n", "h"] ["n", "h"] (.send (.var "h") "[]=" [(.var "n"), (.binop .add (.send (.var "h") "fetch" [(.var "n"), (.int 0)]) (.int 1))]))]),
  .expr (.pOut [(.sendBlock (.var "list") "min_by" [] ["w"] ["w"] (.send (.var "w") "length" []))]),
  .expr (.pOut [(.sendBlock (.var "list") "sort_by" [] ["w"] ["w"] (.var "w"))]),
  .expr (.sendBlock (.var "list") "each_slice" [(.int 2)] ["s"] ["s"] (.pOut [(.var "s")])),
  .expr (.pOut [(.sendBlock (.var "list") "find" [] ["w"] ["w"] (.binop .gt (.send (.var "w") "length" []) (.int 4)))]),
  .expr (.assign "evens" (.arr [])),
  .expr (.sendBlock (.int 0) "step" [(.int 8), (.int 4)] ["i"] ["i"] (.send (.var "evens") "<<" [(.var "i")])),
  .expr (.pOut [(.var "evens")])]

end SpinelSem.FromRuby.WordStats

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.WordStats.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `class WordList` の `def initialize(words)` を翻訳した Lean のコード。 -/
def WordList.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@words" (← var "words")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem WordList.«initialize_eq» (call : Callee) : denote call WordStats.WordList.«initialize».body = WordList.«initialize» call := by
  simp only [WordStats.WordList.«initialize», WordList.«initialize», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class WordList` の `def each()` を翻訳した Lean のコード。 -/
def WordList.«each» (call : Callee) : RubyM Value := do
  let _ ← sendBlock call (← ivar "@words") "each" [] (blockM ["w"] ["w"] (do
    yieldM [← var "w"]
  ))
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem WordList.«each_eq» (call : Callee) : denote call WordStats.WordList.«each».body = WordList.«each» call := by
  simp only [WordStats.WordList.«each», WordList.«each», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.WordStats.Code
