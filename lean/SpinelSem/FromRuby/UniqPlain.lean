-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/uniq_plain.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.UniqPlain

open SpinelSem

/-- `def range_uniq(lo, hi)` -/
def «range_uniq» : MethodDef where
  name := "range_uniq"
  params := ["lo", "hi"]
  body := (.send (.range (.var "lo") (.var "hi") false) "uniq" [])

/-- `def hash_uniq(h)` -/
def «hash_uniq» : MethodDef where
  name := "hash_uniq"
  params := ["h"]
  body := (.send (.var "h") "uniq" [])

/-- `class Pile` の `def initialize(xs)` -/
def Pile.«initialize» : MethodDef where
  name := "initialize"
  params := ["xs"]
  body := (.ivarSet "@xs" (.var "xs"))

/-- `class Pile` の `def each()` -/
def Pile.«each» : MethodDef where
  name := "each"
  params := []
  body := (.sendBlock (.ivar "@xs") "each" [] ["x"] ["x"] (.yield [(.var "x")]))

/-- `class Pile` -/
def «Pile» : ClassDef where
  name := "Pile"
  members := [.defn Pile.«initialize», .defn Pile.«each»]
  includes := ["Enumerable"]

/-- `def pile_uniq(xs)` -/
def «pile_uniq» : MethodDef where
  name := "pile_uniq"
  params := ["xs"]
  body := (.send (.new "Pile" [(.var "xs")]) "uniq" [])

/-- `tests/programs/uniq_plain.rb` のプログラム全体。 -/
def program : Program := [
  .defn «range_uniq»,
  .defn «hash_uniq»,
  .classDef «Pile»,
  .defn «pile_uniq»,
  .expr (.pOut [(.call "range_uniq" [(.int 1), (.int 4)])]),
  .expr (.pOut [(.call "range_uniq" [(.int 3), (.int 2)])]),
  .expr (.pOut [(.call "range_uniq" [(.int (-1)), (.int (-1))])]),
  .expr (.pOut [(.call "hash_uniq" [(.hash [.nil, (.int 1), (.int 2), (.int 3), (.int 2), (.str "a"), .nil])])]),
  .expr (.pOut [(.call "hash_uniq" [(.hash [.nil, (.float 0 (-1)), (.int 1), (.neg (.float 0 (-1))), (.int 5), (.float 25 (-1)), (.int 1)])])]),
  .expr (.pOut [(.call "hash_uniq" [(.hash [.nil])])]),
  .expr (.pOut [(.call "pile_uniq" [(.arr [(.int 1), (.int 2), (.int 1), (.int 3), (.float 30 (-1)), (.int 2)])])]),
  .expr (.pOut [(.call "pile_uniq" [(.arr [(.float 0 (-1)), (.neg (.float 0 (-1))), (.sym "a"), (.str "a"), (.sym "a"), .nil, (.bool false), .nil])])]),
  .expr (.pOut [(.call "pile_uniq" [(.arr [])])])]

end SpinelSem.FromRuby.UniqPlain

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.UniqPlain.Code

open SpinelSem

/-- `def range_uniq(lo, hi)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`）。 -/
def «range_uniq» (call : Callee) : RubyM Value := do
  dispatch call (← rangeM false (← var "lo") (← var "hi")) "uniq" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_uniq_eq» (call : Callee) : denote call UniqPlain.«range_uniq».body = «range_uniq» call := by
  simp only [UniqPlain.«range_uniq», «range_uniq», denote_unfold] <;> rfl

/-- `def hash_uniq(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «hash_uniq» (call : Callee) : RubyM Value := do
  dispatch call (← var "h") "uniq" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_uniq_eq» (call : Callee) : denote call UniqPlain.«hash_uniq».body = «hash_uniq» call := by
  simp only [UniqPlain.«hash_uniq», «hash_uniq», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Pile` の `def initialize(xs)` を翻訳した Lean のコード。 -/
def Pile.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@xs" (← var "xs")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Pile.«initialize_eq» (call : Callee) : denote call UniqPlain.Pile.«initialize».body = Pile.«initialize» call := by
  simp only [UniqPlain.Pile.«initialize», Pile.«initialize», denote_unfold] <;> rfl

/-- `class Pile` の `def each()` を翻訳した Lean のコード。 -/
def Pile.«each» (call : Callee) : RubyM Value := do
  sendBlock call (← ivar "@xs") "each" [] (blockM ["x"] ["x"] (do
    yieldM [← var "x"]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Pile.«each_eq» (call : Callee) : denote call UniqPlain.Pile.«each».body = Pile.«each» call := by
  simp only [UniqPlain.Pile.«each», Pile.«each», denote_unfold] <;> rfl

/-- `def pile_uniq(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «pile_uniq» (call : Callee) : RubyM Value := do
  dispatch call (← newObj call "Pile" [← var "xs"]) "uniq" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «pile_uniq_eq» (call : Callee) : denote call UniqPlain.«pile_uniq».body = «pile_uniq» call := by
  simp only [UniqPlain.«pile_uniq», «pile_uniq», denote_unfold] <;> rfl

end SpinelSem.FromRuby.UniqPlain.Code
