-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/data_vec.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.DataVec

open SpinelSem

/-- `module Taxicab` の `def norm1()` -/
def Taxicab.«norm1» : MethodDef where
  name := "norm1"
  params := []
  body := (.binop .add (.send (.send .self "x" []) "abs" []) (.send (.send .self "y" []) "abs" []))

/-- `module Taxicab` -/
def «Taxicab» : ClassDef where
  name := "Taxicab"
  members := [.defn Taxicab.«norm1»]
  isModule := true

/-- `class Vec2` の `def add(o)` -/
def Vec2.«add» : MethodDef where
  name := "add"
  params := ["o"]
  body := (.new "Vec2" [(.binop .add (.send .self "x" []) (.send (.var "o") "x" [])), (.binop .add (.send .self "y" []) (.send (.var "o") "y" []))])

/-- `Vec2 = Data.define(:x, :y)` -/
def «Vec2» : ClassDef where
  name := "Vec2"
  members := [.defn Vec2.«add»]
  struct := some ["x", "y"]
  data := true
  includes := ["Taxicab"]

/-- `tests/programs/data_vec.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Taxicab»,
  .classDef «Vec2»,
  .expr (.assign "a" (.new "Vec2" [(.int 3), (.int (-4))])),
  .expr (.assign "b" (.send (.var "a") "with" [(.hash [.nil, (.sym "y"), (.int 2)])])),
  .expr (.puts [(.send (.var "a") "norm1" [])]),
  .expr (.assign "c" (.send (.var "a") "add" [(.var "b")])),
  .expr (.pOut [(.var "c")]),
  .expr (.puts [(.send (.var "c") "norm1" [])]),
  .expr (.pOut [(.send (.var "b") "to_h" [])]),
  .expr (.puts [(.binop .eq (.var "a") (.new "Vec2" [(.int 3), (.int (-4))]))])]

end SpinelSem.FromRuby.DataVec

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.DataVec.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `module Taxicab` の `def norm1()` を翻訳した Lean のコード。 -/
def Taxicab.«norm1» (call : Callee) : RubyM Value := do
  binop .add (← dispatch call (← dispatch call (← selfVal) "x" []) "abs" []) (← dispatch call (← dispatch call (← selfVal) "y" []) "abs" [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Taxicab.«norm1_eq» (call : Callee) : denote call DataVec.Taxicab.«norm1».body = Taxicab.«norm1» call := by
  simp only [DataVec.Taxicab.«norm1», Taxicab.«norm1», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class Vec2` の `def add(o)` を翻訳した Lean のコード。 -/
def Vec2.«add» (call : Callee) : RubyM Value := do
  newObj call "Vec2" [← binop .add (← dispatch call (← selfVal) "x" []) (← dispatch call (← var "o") "x" []), ← binop .add (← dispatch call (← selfVal) "y" []) (← dispatch call (← var "o") "y" [])]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Vec2.«add_eq» (call : Callee) : denote call DataVec.Vec2.«add».body = Vec2.«add» call := by
  simp only [DataVec.Vec2.«add», Vec2.«add», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.DataVec.Code
