-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/struct_vec.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.StructVec

open SpinelSem

/-- `class Vec` の `def dot(o)` -/
def Vec.«dot» : MethodDef where
  name := "dot"
  params := ["o"]
  body := (.binop .add (.binop .mul (.send .self "x" []) (.send (.var "o") "x" [])) (.binop .mul (.send .self "y" []) (.send (.var "o") "y" [])))

/-- `class Vec` の `def scale!(k)` -/
def Vec.«scale!» : MethodDef where
  name := "scale!"
  params := ["k"]
  body := (.seq (.send .self "x=" [(.binop .mul (.send .self "x" []) (.var "k"))]) (.seq (.send .self "y=" [(.binop .mul (.send .self "y" []) (.var "k"))]) .self))

/-- `Vec = Struct.new(:x, :y)` -/
def «Vec» : ClassDef where
  name := "Vec"
  members := [.defn Vec.«dot», .defn Vec.«scale!»]
  struct := some ["x", "y"]

/-- `tests/programs/struct_vec.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Vec»,
  .expr (.assign "v" (.new "Vec" [(.int 1), (.int 2)])),
  .expr (.assign "w" (.new "Vec" [(.int 3), (.int 4)])),
  .expr (.puts [(.send (.var "v") "dot" [(.var "w")])]),
  .expr (.send (.var "v") "scale!" [(.int 3)]),
  .expr (.pOut [(.var "v")]),
  .expr (.puts [(.binop .eq (.var "v") (.new "Vec" [(.int 3), (.int 6)]))]),
  .expr (.puts [(.send (.var "v") "dot" [(.var "v")])])]

end SpinelSem.FromRuby.StructVec

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.StructVec.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `class Vec` の `def dot(o)` を翻訳した Lean のコード。 -/
def Vec.«dot» (call : Callee) : RubyM Value := do
  binop .add (← binop .mul (← dispatch call (← selfVal) "x" []) (← dispatch call (← var "o") "x" [])) (← binop .mul (← dispatch call (← selfVal) "y" []) (← dispatch call (← var "o") "y" []))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Vec.«dot_eq» (call : Callee) : denote call StructVec.Vec.«dot».body = Vec.«dot» call := by
  simp only [StructVec.Vec.«dot», Vec.«dot», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class Vec` の `def scale!(k)` を翻訳した Lean のコード。 -/
def Vec.«scale!» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← selfVal) "x=" [← binop .mul (← dispatch call (← selfVal) "x" []) (← var "k")]
  let _ ← dispatch call (← selfVal) "y=" [← binop .mul (← dispatch call (← selfVal) "y" []) (← var "k")]
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Vec.«scale!_eq» (call : Callee) : denote call StructVec.Vec.«scale!».body = Vec.«scale!» call := by
  simp only [StructVec.Vec.«scale!», Vec.«scale!», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.StructVec.Code
