-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/drop_while.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.DropWhile

open SpinelSem

/-- `def over_prefix(xs, t)` -/
def «over_prefix» : MethodDef where
  name := "over_prefix"
  params := ["xs", "t"]
  body := (.sendBlock (.var "xs") "take_while" [] ["x"] ["x"] (.binop .gt (.var "x") (.var "t")))

/-- `def after_over(xs, t)` -/
def «after_over» : MethodDef where
  name := "after_over"
  params := ["xs", "t"]
  body := (.sendBlock (.var "xs") "drop_while" [] ["x"] ["x"] (.binop .gt (.var "x") (.var "t")))

/-- `def from_non_positive(xs)` -/
def «from_non_positive» : MethodDef where
  name := "from_non_positive"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "each" []) "drop_while" [] ["x"] ["x"] (.binop .gt (.var "x") (.int 0)))

/-- `def runs_from_short(xs)` -/
def «runs_from_short» : MethodDef where
  name := "runs_from_short"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%slice_when_e" [(.procLit false ["a", "b"] [] (.binop .le (.var "b") (.var "a")))]) "drop_while" [] ["r"] ["r"] (.binop .ge (.send (.var "r") "size" []) (.int 2)))

/-- `class Trio` の `def initialize(a, b, c)` -/
def Trio.«initialize» : MethodDef where
  name := "initialize"
  params := ["a", "b", "c"]
  body := (.seq (.ivarSet "@a" (.var "a")) (.seq (.ivarSet "@b" (.var "b")) (.ivarSet "@c" (.var "c"))))

/-- `class Trio` の `def each()` -/
def Trio.«each» : MethodDef where
  name := "each"
  params := []
  body := (.seq (.yield [(.ivar "@a")]) (.seq (.yield [(.ivar "@b")]) (.seq (.yield [(.ivar "@c")]) .self)))

/-- `class Trio` -/
def «Trio» : ClassDef where
  name := "Trio"
  members := [.reader "a", .reader "b", .reader "c", .defn Trio.«initialize», .defn Trio.«each»]
  includes := ["Enumerable"]

/-- `tests/programs/drop_while.rb` のプログラム全体。 -/
def program : Program := [
  .defn «over_prefix»,
  .defn «after_over»,
  .defn «from_non_positive»,
  .defn «runs_from_short»,
  .classDef «Trio»,
  .expr (.pOut [(.call "over_prefix" [(.arr [(.int 5), (.int 7), (.int 3), (.int 9)]), (.int 4)])]),
  .expr (.pOut [(.call "over_prefix" [(.arr [(.int 5), (.int 7)]), (.int 4)])]),
  .expr (.pOut [(.call "over_prefix" [(.arr []), (.int 0)])]),
  .expr (.pOut [(.call "after_over" [(.arr [(.int 5), (.int 7), (.int 3), (.int 9)]), (.int 4)])]),
  .expr (.pOut [(.call "after_over" [(.arr [(.int 1), (.int 2)]), (.int 0)])]),
  .expr (.pOut [(.call "after_over" [(.arr [(.int 1), (.int 2)]), (.int 5)])]),
  .expr (.pOut [(.call "from_non_positive" [(.arr [(.int 3), (.int 1), (.int 0), (.int 5), (.int (-2))])])]),
  .expr (.pOut [(.call "from_non_positive" [(.arr [(.int 4), (.int 2)])])]),
  .expr (.pOut [(.call "runs_from_short" [(.arr [(.int 1), (.int 2), (.int 5), (.int 4), (.int 3), (.int 6)])])]),
  .expr (.pOut [(.call "runs_from_short" [(.arr [(.int 3), (.int 2), (.int 1)])])]),
  .expr (.pOut [(.sendBlock (.range (.int 1) (.int 10) false) "drop_while" [] ["x"] ["x"] (.binop .lt (.var "x") (.int 4)))]),
  .expr (.pOut [(.sendBlock (.send (.range (.int 1) (.int 10) false) "each" []) "drop_while" [] ["x"] ["x"] (.send (.var "x") "odd?" []))]),
  .expr (.pOut [(.sendBlock (.send (.arr [(.int 1), (.int 3), (.int 2), (.int 4), (.int 5)]) "%chunk_e" [(.procLit false ["x"] [] (.send (.var "x") "odd?" []))]) "drop_while" [] ["r"] ["r"] (.send (.var "r") "[]" [(.int 0)]))]),
  .expr (.pOut [(.sendBlock (.hash [.nil, (.int 1), (.int 2), (.int 3), (.int 4), (.int 0), (.int 1)]) "drop_while" [] ["k", "v"] ["k", "v"] (.binop .lt (.var "k") (.int 2)))]),
  .expr (.pOut [(.sendBlock (.arr [(.int 1), (.int 2), (.int 3)]) "drop_while" [] ["x"] ["x"] .nil)]),
  .expr (.pOut [(.sendBlock (.arr [(.int 1), (.int 2), (.int 3)]) "take_while" [] ["x"] ["x"] (.sym "ok"))]),
  .expr (.pOut [(.sendBlock (.new "Trio" [(.int 1), (.int 5), (.int 2)]) "drop_while" [] ["x"] ["x"] (.binop .lt (.var "x") (.int 3)))]),
  .expr (.pOut [(.sendBlock (.new "Trio" [(.int 1), (.int 5), (.int 2)]) "take_while" [] ["x"] ["x"] (.binop .lt (.var "x") (.int 3)))])]

end SpinelSem.FromRuby.DropWhile

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.DropWhile.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def over_prefix(xs, t)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `t`）。 -/
def «over_prefix» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "take_while" [] (blockM ["x"] ["x"] (do
    binop .gt (← var "x") (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «over_prefix_eq» (call : Callee) : denote call DropWhile.«over_prefix».body = «over_prefix» call := by
  simp only [DropWhile.«over_prefix», «over_prefix», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def after_over(xs, t)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `t`）。 -/
def «after_over» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "drop_while" [] (blockM ["x"] ["x"] (do
    binop .gt (← var "x") (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «after_over_eq» (call : Callee) : denote call DropWhile.«after_over».body = «after_over» call := by
  simp only [DropWhile.«after_over», «after_over», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def from_non_positive(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «from_non_positive» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "each" []) "drop_while" [] (blockM ["x"] ["x"] (do
    binop .gt (← var "x") (← lit 0)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «from_non_positive_eq» (call : Callee) : denote call DropWhile.«from_non_positive».body = «from_non_positive» call := by
  simp only [DropWhile.«from_non_positive», «from_non_positive», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def runs_from_short(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «runs_from_short» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%slice_when_e" [← procM false ["a", "b"] [] (.binop .le (.var "b") (.var "a"))]) "drop_while" [] (blockM ["r"] ["r"] (do
    binop .ge (← dispatch call (← var "r") "size" []) (← lit 2)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «runs_from_short_eq» (call : Callee) : denote call DropWhile.«runs_from_short».body = «runs_from_short» call := by
  simp only [DropWhile.«runs_from_short», «runs_from_short», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class Trio` の `def initialize(a, b, c)` を翻訳した Lean のコード。 -/
def Trio.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@a" (← var "a")
  let _ ← ivarSet "@b" (← var "b")
  ivarSet "@c" (← var "c")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Trio.«initialize_eq» (call : Callee) : denote call DropWhile.Trio.«initialize».body = Trio.«initialize» call := by
  simp only [DropWhile.Trio.«initialize», Trio.«initialize», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class Trio` の `def each()` を翻訳した Lean のコード。 -/
def Trio.«each» (call : Callee) : RubyM Value := do
  let _ ← yieldM [← ivar "@a"]
  let _ ← yieldM [← ivar "@b"]
  let _ ← yieldM [← ivar "@c"]
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Trio.«each_eq» (call : Callee) : denote call DropWhile.Trio.«each».body = Trio.«each» call := by
  simp only [DropWhile.Trio.«each», Trio.«each», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.DropWhile.Code
