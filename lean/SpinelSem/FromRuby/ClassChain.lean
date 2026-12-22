-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/class_chain.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ClassChain

open SpinelSem

/-- `class Counter` の `def initialize(n)` -/
def Counter.«initialize» : MethodDef where
  name := "initialize"
  params := ["n"]
  body := (.ivarSet "@n" (.var "n"))

/-- `class Counter` の `def add(k)` -/
def Counter.«add» : MethodDef where
  name := "add"
  params := ["k"]
  body := (.seq (.ivarSet "@n" (.binop .add (.ivar "@n") (.var "k"))) .self)

/-- `class Counter` の `def total()` -/
def Counter.«total» : MethodDef where
  name := "total"
  params := []
  body := (.ivar "@n")

/-- `class Counter` -/
def «Counter» : ClassDef where
  name := "Counter"
  members := [.defn Counter.«initialize», .defn Counter.«add», .defn Counter.«total»]

/-- `def kind_of_value(v)` -/
def «kind_of_value» : MethodDef where
  name := "kind_of_value"
  params := ["v"]
  body := (.send (.send .nil "%conv" [(.str "%class"), (.var "v")]) "name" [])

/-- `def chained?(c, k)` -/
def «chained?» : MethodDef where
  name := "chained?"
  params := ["c", "k"]
  body := (.send .nil "%conv" [(.str "%same"), (.send (.var "c") "add" [(.var "k")]), (.var "c")])

/-- `tests/programs/class_chain.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Counter»,
  .defn «kind_of_value»,
  .defn «chained?»,
  .expr (.assign "c" (.new "Counter" [(.int 1)])),
  .expr (.puts [(.call "chained?" [(.var "c"), (.int 2)])]),
  .expr (.puts [(.send (.send (.send (.var "c") "add" [(.int 3)]) "add" [(.int 4)]) "total" [])]),
  .expr (.puts [(.send .nil "%conv" [(.str "%same"), (.new "Counter" [(.int 1)]), (.var "c")])]),
  .expr (.puts [(.call "kind_of_value" [(.int 1)]), (.call "kind_of_value" [(.str "a")]), (.call "kind_of_value" [.nil]), (.call "kind_of_value" [(.arr [(.int 1)])]), (.call "kind_of_value" [(.var "c")])])]

end SpinelSem.FromRuby.ClassChain

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ClassChain.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Counter` の `def initialize(n)` を翻訳した Lean のコード。 -/
def Counter.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@n" (← var "n")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Counter.«initialize_eq» (call : Callee) : denote call ClassChain.Counter.«initialize».body = Counter.«initialize» call := by
  simp only [ClassChain.Counter.«initialize», Counter.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Counter` の `def add(k)` を翻訳した Lean のコード。 -/
def Counter.«add» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@n" (← binop .add (← ivar "@n") (← var "k"))
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Counter.«add_eq» (call : Callee) : denote call ClassChain.Counter.«add».body = Counter.«add» call := by
  simp only [ClassChain.Counter.«add», Counter.«add», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Counter` の `def total()` を翻訳した Lean のコード。 -/
def Counter.«total» (call : Callee) : RubyM Value := do
  ivar "@n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Counter.«total_eq» (call : Callee) : denote call ClassChain.Counter.«total».body = Counter.«total» call := by
  simp only [ClassChain.Counter.«total», Counter.«total», denote_unfold] <;> rfl

/-- `def kind_of_value(v)` を翻訳した Lean のコード（引数はローカル変数 `v`）。 -/
def «kind_of_value» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call .nil "%conv" [← strLit "%class", ← var "v"]) "name" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «kind_of_value_eq» (call : Callee) : denote call ClassChain.«kind_of_value».body = «kind_of_value» call := by
  simp only [ClassChain.«kind_of_value», «kind_of_value», denote_unfold] <;> rfl

/-- `def chained?(c, k)` を翻訳した Lean のコード（引数はローカル変数 `c`, `k`）。 -/
def «chained?» (call : Callee) : RubyM Value := do
  dispatch call .nil "%conv" [← strLit "%same", ← dispatch call (← var "c") "add" [← var "k"], ← var "c"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «chained?_eq» (call : Callee) : denote call ClassChain.«chained?».body = «chained?» call := by
  simp only [ClassChain.«chained?», «chained?», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ClassChain.Code
