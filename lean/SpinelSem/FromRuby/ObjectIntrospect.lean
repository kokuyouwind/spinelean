-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/object_introspect.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ObjectIntrospect

open SpinelSem

/-- `module Counted` の `def bump(n)` -/
def Counted.«bump» : MethodDef where
  name := "bump"
  params := ["n"]
  body := (.seq (.ite (.send .self "%ivar_defined" [(.str "@count")]) .nil (.ivarSet "@count" (.int 0))) (.ivarSet "@count" (.binop .add (.ivar "@count") (.var "n"))))

/-- `module Counted` の `def count_or_nil()` -/
def Counted.«count_or_nil» : MethodDef where
  name := "count_or_nil"
  params := []
  body := (.ite (.send .self "%ivar_defined" [(.str "@count")]) (.ivar "@count") .nil)

/-- `module Counted` -/
def «Counted» : ClassDef where
  name := "Counted"
  members := [.defn Counted.«bump», .defn Counted.«count_or_nil»]
  isModule := true

/-- `class Box` の `def initialize(name)` -/
def Box.«initialize» : MethodDef where
  name := "initialize"
  params := ["name"]
  body := (.ivarSet "@name" (.var "name"))

/-- `class Box` の `def name()` -/
def Box.«name» : MethodDef where
  name := "name"
  params := []
  body := (.ivar "@name")

/-- `class Box` の `def greet(a, b)` -/
def Box.«greet» : MethodDef where
  name := "greet"
  params := ["a", "b"]
  body := (.interp [(.ivar "@name"), (.str ":"), (.binop .add (.var "a") (.var "b"))])

/-- `class Box` -/
def «Box» : ClassDef where
  name := "Box"
  members := [.defn Box.«initialize», .defn Box.«name», .defn Box.«greet»]
  includes := ["Counted"]

/-- `class Note` の `def initialize(text)` -/
def Note.«initialize» : MethodDef where
  name := "initialize"
  params := ["text"]
  body := (.ivarSet "@text" (.var "text"))

/-- `class Note` の `def tag!()` -/
def Note.«tag!» : MethodDef where
  name := "tag!"
  params := []
  body := (.ivarSet "@tag" .nil)

/-- `class Note` の `def tagged?()` -/
def Note.«tagged?» : MethodDef where
  name := "tagged?"
  params := []
  body := (.ite (.send .self "%ivar_defined" [(.str "@tag")]) (.bool true) (.bool false))

/-- `class Note` -/
def «Note» : ClassDef where
  name := "Note"
  members := [.reader "text", .writer "text", .defn Note.«initialize», .defn Note.«tag!», .defn Note.«tagged?»]

/-- `class Plain` の `def initialize(v)` -/
def Plain.«initialize» : MethodDef where
  name := "initialize"
  params := ["v"]
  body := (.ivarSet "@v" (.var "v"))

/-- `class Plain` の `def v()` -/
def Plain.«v» : MethodDef where
  name := "v"
  params := []
  body := (.ivar "@v")

/-- `class Plain` の `def twice()` -/
def Plain.«twice» : MethodDef where
  name := "twice"
  params := []
  body := (.binop .mul (.ivar "@v") (.int 2))

/-- `class Plain` -/
def «Plain» : ClassDef where
  name := "Plain"
  members := [.defn Plain.«initialize», .defn Plain.«v», .defn Plain.«twice»]

/-- `tests/programs/object_introspect.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Counted»,
  .classDef «Box»,
  .classDef «Note»,
  .classDef «Plain»,
  .expr (.assign "b" (.new "Box" [(.str "b")])),
  .expr (.pOut [(.send (.var "b") "count_or_nil" [])]),
  .expr (.send (.var "b") "bump" [(.int 2)]),
  .expr (.send (.var "b") "bump" [(.int 3)]),
  .expr (.pOut [(.send (.var "b") "count_or_nil" [])]),
  .expr (.pOut [(.send (.var "b") "respond_to?" [(.sym "greet")])]),
  .expr (.pOut [(.send (.var "b") "respond_to?" [(.str "name")])]),
  .expr (.pOut [(.send (.var "b") "respond_to?" [(.sym "bump")])]),
  .expr (.pOut [(.send (.var "b") "respond_to?" [(.sym "fly")])]),
  .expr (.pOut [(.send (.var "b") "respond_to?" [(.sym "initialize")])]),
  .expr (.pOut [(.send (.var "b") "__send__" [(.sym "greet"), (.int 1), (.int 2)])]),
  .expr (.pOut [(.send (.var "b") "send" [(.str "name")])]),
  .expr (.assign "n1" (.new "Note" [(.str "x")])),
  .expr (.assign "n2" (.new "Note" [(.str "x")])),
  .expr (.assign "h" (.hash [.nil])),
  .expr (.send (.var "h") "[]=" [(.var "n1"), (.int 1)]),
  .expr (.send (.var "h") "[]=" [(.var "n2"), (.int 2)]),
  .expr (.send (.var "h") "[]=" [(.var "n1"), (.int 3)]),
  .expr (.pOut [(.send (.var "h") "size" [])]),
  .expr (.pOut [(.send (.var "h") "[]" [(.var "n1")])]),
  .expr (.pOut [(.send (.var "h") "[]" [(.var "n2")])]),
  .expr (.pOut [(.send (.var "h") "key?" [(.var "n1")])]),
  .expr (.pOut [(.send (.var "h") "fetch" [(.var "n2"), (.int 0)])]),
  .expr (.pOut [(.send (.var "h") "delete" [(.var "n1")])]),
  .expr (.pOut [(.send (.var "h") "size" [])]),
  .expr (.pOut [(.send (.var "h") "key?" [(.var "n1")])]),
  .expr (.pOut [(.send (.var "h") "fetch" [(.var "n1"), (.sym "none")])]),
  .expr (.send (.var "h") "[]=" [(.var "n1"), (.int 4)]),
  .expr (.pOut [(.send (.var "h") "values" [])]),
  .expr (.sendBlock (.var "h") "each" [] ["k", "v"] ["k", "v"] (.pOut [(.arr [(.send (.var "k") "text" []), (.var "v")])])),
  .expr (.pOut [(.send (.var "n2") "tagged?" [])]),
  .expr (.send (.var "n2") "tag!" []),
  .expr (.pOut [(.send (.var "n2") "tagged?" [])]),
  .expr (.pOut [(.send (.var "n2") "text" [])]),
  .expr (.assign "q" (.new "Plain" [(.int 4)])),
  .expr (.pOut [(.send (.var "q") "respond_to?" [(.sym "twice")])]),
  .expr (.pOut [(.send (.var "q") "respond_to?" [(.sym "fly")])]),
  .expr (.pOut [(.send (.var "q") "__send__" [(.sym "twice")])]),
  .expr (.pOut [(.send (.var "q") "send" [(.sym "v")])])]

end SpinelSem.FromRuby.ObjectIntrospect

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ObjectIntrospect.Code

open SpinelSem

/-- `module Counted` の `def bump(n)` を翻訳した Lean のコード。 -/
def Counted.«bump» (call : Callee) : RubyM Value := do
  let _ ← if (← dispatch call (← selfVal) "%ivar_defined" [← strLit "@count"]).truthy then (do
      pure .nil
    ) else (do
      ivarSet "@count" (← lit 0)
    )
  ivarSet "@count" (← binop .add (← ivar "@count") (← var "n"))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Counted.«bump_eq» (call : Callee) : denote call ObjectIntrospect.Counted.«bump».body = Counted.«bump» call := by
  simp only [ObjectIntrospect.Counted.«bump», Counted.«bump», denote_unfold] <;> rfl

/-- `module Counted` の `def count_or_nil()` を翻訳した Lean のコード。 -/
def Counted.«count_or_nil» (call : Callee) : RubyM Value := do
  if (← dispatch call (← selfVal) "%ivar_defined" [← strLit "@count"]).truthy then
    ivar "@count"
  else
    pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Counted.«count_or_nil_eq» (call : Callee) : denote call ObjectIntrospect.Counted.«count_or_nil».body = Counted.«count_or_nil» call := by
  simp only [ObjectIntrospect.Counted.«count_or_nil», Counted.«count_or_nil», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Box` の `def initialize(name)` を翻訳した Lean のコード。 -/
def Box.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@name" (← var "name")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Box.«initialize_eq» (call : Callee) : denote call ObjectIntrospect.Box.«initialize».body = Box.«initialize» call := by
  simp only [ObjectIntrospect.Box.«initialize», Box.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Box` の `def name()` を翻訳した Lean のコード。 -/
def Box.«name» (call : Callee) : RubyM Value := do
  ivar "@name"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Box.«name_eq» (call : Callee) : denote call ObjectIntrospect.Box.«name».body = Box.«name» call := by
  simp only [ObjectIntrospect.Box.«name», Box.«name», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Box` の `def greet(a, b)` を翻訳した Lean のコード。 -/
def Box.«greet» (call : Callee) : RubyM Value := do
  interp [← ivar "@name", ← strLit ":", ← binop .add (← var "a") (← var "b")]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Box.«greet_eq» (call : Callee) : denote call ObjectIntrospect.Box.«greet».body = Box.«greet» call := by
  simp only [ObjectIntrospect.Box.«greet», Box.«greet», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Note` の `def initialize(text)` を翻訳した Lean のコード。 -/
def Note.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@text" (← var "text")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Note.«initialize_eq» (call : Callee) : denote call ObjectIntrospect.Note.«initialize».body = Note.«initialize» call := by
  simp only [ObjectIntrospect.Note.«initialize», Note.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Note` の `def tag!()` を翻訳した Lean のコード。 -/
def Note.«tag!» (call : Callee) : RubyM Value := do
  ivarSet "@tag" .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Note.«tag!_eq» (call : Callee) : denote call ObjectIntrospect.Note.«tag!».body = Note.«tag!» call := by
  simp only [ObjectIntrospect.Note.«tag!», Note.«tag!», denote_unfold] <;> rfl

/-- `class Note` の `def tagged?()` を翻訳した Lean のコード。 -/
def Note.«tagged?» (call : Callee) : RubyM Value := do
  if (← dispatch call (← selfVal) "%ivar_defined" [← strLit "@tag"]).truthy then
    pure (.bool true)
  else
    pure (.bool false)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Note.«tagged?_eq» (call : Callee) : denote call ObjectIntrospect.Note.«tagged?».body = Note.«tagged?» call := by
  simp only [ObjectIntrospect.Note.«tagged?», Note.«tagged?», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Plain` の `def initialize(v)` を翻訳した Lean のコード。 -/
def Plain.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@v" (← var "v")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Plain.«initialize_eq» (call : Callee) : denote call ObjectIntrospect.Plain.«initialize».body = Plain.«initialize» call := by
  simp only [ObjectIntrospect.Plain.«initialize», Plain.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Plain` の `def v()` を翻訳した Lean のコード。 -/
def Plain.«v» (call : Callee) : RubyM Value := do
  ivar "@v"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Plain.«v_eq» (call : Callee) : denote call ObjectIntrospect.Plain.«v».body = Plain.«v» call := by
  simp only [ObjectIntrospect.Plain.«v», Plain.«v», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Plain` の `def twice()` を翻訳した Lean のコード。 -/
def Plain.«twice» (call : Callee) : RubyM Value := do
  binop .mul (← ivar "@v") (← lit 2)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Plain.«twice_eq» (call : Callee) : denote call ObjectIntrospect.Plain.«twice».body = Plain.«twice» call := by
  simp only [ObjectIntrospect.Plain.«twice», Plain.«twice», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ObjectIntrospect.Code
