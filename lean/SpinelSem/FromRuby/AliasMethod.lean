-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/alias_method.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.AliasMethod

open SpinelSem

/-- `def fact(n)` -/
def «fact» : MethodDef where
  name := "fact"
  params := ["n"]
  body := (.ite (.binop .le (.var "n") (.int 1)) (.int 1) (.binop .mul (.var "n") (.call "fact" [(.binop .sub (.var "n") (.int 1))])))

/-- `def factorial(n)` -/
def «factorial» : MethodDef where
  name := "factorial"
  params := ["n"]
  body := (.ite (.binop .le (.var "n") (.int 1)) (.int 1) (.binop .mul (.var "n") (.call "fact" [(.binop .sub (.var "n") (.int 1))])))

/-- `class Counter` の `def initialize()` -/
def Counter.«initialize» : MethodDef where
  name := "initialize"
  params := []
  body := (.ivarSet "@n" (.int 0))

/-- `class Counter` の `def incr(k = 1)` -/
def Counter.«incr» : MethodDef where
  name := "incr"
  params := ["k"]
  body := (.seq (.ivarSet "@n" (.binop .add (.ivar "@n") (.var "k"))) .self)
  defaults := [(.int 1)]

/-- `class Counter` の `def add(k = 1)` -/
def Counter.«add» : MethodDef where
  name := "add"
  params := ["k"]
  body := (.seq (.ivarSet "@n" (.binop .add (.ivar "@n") (.var "k"))) .self)
  defaults := [(.int 1)]

/-- `class Counter` の `def plus(k = 1)` -/
def Counter.«plus» : MethodDef where
  name := "plus"
  params := ["k"]
  body := (.seq (.ivarSet "@n" (.binop .add (.ivar "@n") (.var "k"))) .self)
  defaults := [(.int 1)]

/-- `class Counter` の `def each_twice()` -/
def Counter.«each_twice» : MethodDef where
  name := "each_twice"
  params := []
  body := (.seq (.yield [(.ivar "@n")]) (.yield [(.ivar "@n")]))

/-- `class Counter` の `def both()` -/
def Counter.«both» : MethodDef where
  name := "both"
  params := []
  body := (.seq (.yield [(.ivar "@n")]) (.yield [(.ivar "@n")]))

/-- `class Counter` -/
def «Counter» : ClassDef where
  name := "Counter"
  members := [.reader "n", .defn Counter.«initialize», .defn Counter.«incr», .defn Counter.«add», .defn Counter.«plus», .defn Counter.«each_twice», .defn Counter.«both»]

/-- `module Twice` の `def twice(x)` -/
def Twice.«twice» : MethodDef where
  name := "twice"
  params := ["x"]
  body := (.binop .mul (.var "x") (.int 2))

/-- `module Twice` の `def double(x)` -/
def Twice.«double» : MethodDef where
  name := "double"
  params := ["x"]
  body := (.binop .mul (.var "x") (.int 2))

/-- `module Twice` -/
def «Twice» : ClassDef where
  name := "Twice"
  members := [.defn Twice.«twice», .defn Twice.«double»]
  isModule := true

/-- `class Box` -/
def «Box» : ClassDef where
  name := "Box"
  members := []
  includes := ["Twice"]

/-- `tests/programs/alias_method.rb` のプログラム全体。 -/
def program : Program := [
  .defn «fact»,
  .defn «factorial»,
  .classDef «Counter»,
  .classDef «Twice»,
  .classDef «Box»,
  .expr (.pOut [(.call "factorial" [(.int 5)])]),
  .expr (.assign "c" (.new "Counter" [])),
  .expr (.send (.send (.send (.var "c") "incr" []) "add" [(.int 2)]) "plus" [(.int 3)]),
  .expr (.pOut [(.send (.var "c") "n" [])]),
  .expr (.sendBlock (.var "c") "both" [] ["v"] ["v"] (.pOut [(.var "v")])),
  .expr (.pOut [(.send (.new "Box" []) "double" [(.int 21)])])]

end SpinelSem.FromRuby.AliasMethod

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.AliasMethod.Code

open SpinelSem

/-- `def fact(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «fact» (call : Callee) : RubyM Value := do
  if (← binop .le (← var "n") (← lit 1)).truthy then
    lit 1
  else
    binop .mul (← var "n") (← call "fact" [← binop .sub (← var "n") (← lit 1)])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «fact_eq» (call : Callee) : denote call AliasMethod.«fact».body = «fact» call := by
  simp only [AliasMethod.«fact», «fact», denote_unfold] <;> rfl

/-- `def factorial(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «factorial» (call : Callee) : RubyM Value := do
  if (← binop .le (← var "n") (← lit 1)).truthy then
    lit 1
  else
    binop .mul (← var "n") (← call "fact" [← binop .sub (← var "n") (← lit 1)])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «factorial_eq» (call : Callee) : denote call AliasMethod.«factorial».body = «factorial» call := by
  simp only [AliasMethod.«factorial», «factorial», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Counter` の `def initialize()` を翻訳した Lean のコード。 -/
def Counter.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@n" (← lit 0)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Counter.«initialize_eq» (call : Callee) : denote call AliasMethod.Counter.«initialize».body = Counter.«initialize» call := by
  simp only [AliasMethod.Counter.«initialize», Counter.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Counter` の `def incr(k = 1)` を翻訳した Lean のコード。 -/
def Counter.«incr» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@n" (← binop .add (← ivar "@n") (← var "k"))
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Counter.«incr_eq» (call : Callee) : denote call AliasMethod.Counter.«incr».body = Counter.«incr» call := by
  simp only [AliasMethod.Counter.«incr», Counter.«incr», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Counter` の `def add(k = 1)` を翻訳した Lean のコード。 -/
def Counter.«add» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@n" (← binop .add (← ivar "@n") (← var "k"))
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Counter.«add_eq» (call : Callee) : denote call AliasMethod.Counter.«add».body = Counter.«add» call := by
  simp only [AliasMethod.Counter.«add», Counter.«add», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Counter` の `def plus(k = 1)` を翻訳した Lean のコード。 -/
def Counter.«plus» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@n" (← binop .add (← ivar "@n") (← var "k"))
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Counter.«plus_eq» (call : Callee) : denote call AliasMethod.Counter.«plus».body = Counter.«plus» call := by
  simp only [AliasMethod.Counter.«plus», Counter.«plus», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Counter` の `def each_twice()` を翻訳した Lean のコード。 -/
def Counter.«each_twice» (call : Callee) : RubyM Value := do
  let _ ← yieldM [← ivar "@n"]
  yieldM [← ivar "@n"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Counter.«each_twice_eq» (call : Callee) : denote call AliasMethod.Counter.«each_twice».body = Counter.«each_twice» call := by
  simp only [AliasMethod.Counter.«each_twice», Counter.«each_twice», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Counter` の `def both()` を翻訳した Lean のコード。 -/
def Counter.«both» (call : Callee) : RubyM Value := do
  let _ ← yieldM [← ivar "@n"]
  yieldM [← ivar "@n"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Counter.«both_eq» (call : Callee) : denote call AliasMethod.Counter.«both».body = Counter.«both» call := by
  simp only [AliasMethod.Counter.«both», Counter.«both», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `module Twice` の `def twice(x)` を翻訳した Lean のコード。 -/
def Twice.«twice» (call : Callee) : RubyM Value := do
  binop .mul (← var "x") (← lit 2)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Twice.«twice_eq» (call : Callee) : denote call AliasMethod.Twice.«twice».body = Twice.«twice» call := by
  simp only [AliasMethod.Twice.«twice», Twice.«twice», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `module Twice` の `def double(x)` を翻訳した Lean のコード。 -/
def Twice.«double» (call : Callee) : RubyM Value := do
  binop .mul (← var "x") (← lit 2)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Twice.«double_eq» (call : Callee) : denote call AliasMethod.Twice.«double».body = Twice.«double» call := by
  simp only [AliasMethod.Twice.«double», Twice.«double», denote_unfold] <;> rfl

end SpinelSem.FromRuby.AliasMethod.Code
