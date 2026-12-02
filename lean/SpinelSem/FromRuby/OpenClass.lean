-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/open_class.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.OpenClass

open SpinelSem

/-- `class Integer` の `def double()` -/
def Integer.«double» : MethodDef where
  name := "double"
  params := []
  body := (.binop .mul .self (.int 2))

/-- `class Integer` の `def clamp_to(lo, hi)` -/
def Integer.«clamp_to» : MethodDef where
  name := "clamp_to"
  params := ["lo", "hi"]
  body := (.ite (.binop .lt .self (.var "lo")) (.var "lo") (.ite (.binop .gt .self (.var "hi")) (.var "hi") .self))

/-- `class Integer` の `def digit_sum()` -/
def Integer.«digit_sum» : MethodDef where
  name := "digit_sum"
  params := []
  body := (.seq (.assign "n" (.send .self "abs" [])) (.seq (.assign "s" (.int 0)) (.seq (.whileLoop (.binop .gt (.var "n") (.int 0)) (.seq (.assign "s" (.binop .add (.var "s") (.binop .mod (.var "n") (.int 10)))) (.assign "n" (.binop .div (.var "n") (.int 10))))) (.var "s"))))

/-- `class Integer` -/
def «Integer» : ClassDef where
  name := "Integer"
  members := [.defn Integer.«double», .defn Integer.«clamp_to», .defn Integer.«digit_sum»]

/-- `class Float` の `def half()` -/
def Float.«half» : MethodDef where
  name := "half"
  params := []
  body := (.binop .div .self (.int 2))

/-- `class Float` -/
def «Float» : ClassDef where
  name := "Float"
  members := [.defn Float.«half»]

/-- `class String` の `def shout()` -/
def String.«shout» : MethodDef where
  name := "shout"
  params := []
  body := (.binop .add (.send .self "upcase" []) (.str "!"))

/-- `class String` の `def twice()` -/
def String.«twice» : MethodDef where
  name := "twice"
  params := []
  body := (.binop .add .self .self)

/-- `class String` -/
def «String» : ClassDef where
  name := "String"
  members := [.defn String.«shout», .defn String.«twice»]

/-- `tests/programs/open_class.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Integer»,
  .classDef «Float»,
  .classDef «String»,
  .expr (.puts [(.send (.int 5) "double" [])]),
  .expr (.puts [(.send (.send (.int 21) "double" []) "double" [])]),
  .expr (.puts [(.send (.int 15) "clamp_to" [(.int 0), (.int 10)])]),
  .expr (.puts [(.send (.int (-3)) "clamp_to" [(.int 0), (.int 10)])]),
  .expr (.puts [(.send (.int 1234) "digit_sum" [])]),
  .expr (.puts [(.send (.int (-99)) "digit_sum" [])]),
  .expr (.puts [(.send (.float 30 (-1)) "half" [])]),
  .expr (.puts [(.send (.str "hi") "shout" [])]),
  .expr (.puts [(.send (.send (.str "ab") "twice" []) "shout" [])]),
  .expr (.assign "x" (.int 7)),
  .expr (.puts [(.send (.send (.send (.var "x") "double" []) "to_s" []) "twice" [])])]

end SpinelSem.FromRuby.OpenClass

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.OpenClass.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `class Integer` の `def double()` を翻訳した Lean のコード。 -/
def Integer.«double» (call : Callee) : RubyM Value := do
  binop .mul (← selfVal) (← lit 2)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Integer.«double_eq» (call : Callee) : denote call OpenClass.Integer.«double».body = Integer.«double» call := by
  simp only [OpenClass.Integer.«double», Integer.«double», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class Integer` の `def clamp_to(lo, hi)` を翻訳した Lean のコード。 -/
def Integer.«clamp_to» (call : Callee) : RubyM Value := do
  if (← binop .lt (← selfVal) (← var "lo")).truthy then
    var "lo"
  else
    if (← binop .gt (← selfVal) (← var "hi")).truthy then
      var "hi"
    else
      selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Integer.«clamp_to_eq» (call : Callee) : denote call OpenClass.Integer.«clamp_to».body = Integer.«clamp_to» call := by
  simp only [OpenClass.Integer.«clamp_to», Integer.«clamp_to», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class Integer` の `def digit_sum()` を翻訳した Lean のコード。 -/
def Integer.«digit_sum» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← dispatch call (← selfVal) "abs" [])
  let _ ← assign "s" (← lit 0)
  let _ ← whileM (do binop .gt (← var "n") (← lit 0)) (do
    let _ ← assign "s" (← binop .add (← var "s") (← binop .mod (← var "n") (← lit 10)))
    assign "n" (← binop .div (← var "n") (← lit 10))
  )
  var "s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Integer.«digit_sum_eq» (call : Callee) : denote call OpenClass.Integer.«digit_sum».body = Integer.«digit_sum» call := by
  simp only [OpenClass.Integer.«digit_sum», Integer.«digit_sum», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class Float` の `def half()` を翻訳した Lean のコード。 -/
def Float.«half» (call : Callee) : RubyM Value := do
  binop .div (← selfVal) (← lit 2)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Float.«half_eq» (call : Callee) : denote call OpenClass.Float.«half».body = Float.«half» call := by
  simp only [OpenClass.Float.«half», Float.«half», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class String` の `def shout()` を翻訳した Lean のコード。 -/
def String.«shout» (call : Callee) : RubyM Value := do
  binop .add (← dispatch call (← selfVal) "upcase" []) (← strLit "!")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem String.«shout_eq» (call : Callee) : denote call OpenClass.String.«shout».body = String.«shout» call := by
  simp only [OpenClass.String.«shout», String.«shout», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class String` の `def twice()` を翻訳した Lean のコード。 -/
def String.«twice» (call : Callee) : RubyM Value := do
  binop .add (← selfVal) (← selfVal)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem String.«twice_eq» (call : Callee) : denote call OpenClass.String.«twice».body = String.«twice» call := by
  simp only [OpenClass.String.«twice», String.«twice», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.OpenClass.Code
