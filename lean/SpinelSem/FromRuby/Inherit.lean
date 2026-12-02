-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/inherit.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.Inherit

open SpinelSem

/-- `class Animal` の `def initialize(name)` -/
def Animal.«initialize» : MethodDef where
  name := "initialize"
  params := ["name"]
  body := (.ivarSet "@name" (.var "name"))

/-- `class Animal` の `def speak()` -/
def Animal.«speak» : MethodDef where
  name := "speak"
  params := []
  body := (.str "...")

/-- `class Animal` の `def intro()` -/
def Animal.«intro» : MethodDef where
  name := "intro"
  params := []
  body := (.binop .add (.binop .add (.send .self "name" []) (.str " says ")) (.send .self "speak" []))

/-- `class Animal` -/
def «Animal» : ClassDef where
  name := "Animal"
  members := [.reader "name", .defn Animal.«initialize», .defn Animal.«speak», .defn Animal.«intro»]

/-- `class Dog` の `def speak()` -/
def Dog.«speak» : MethodDef where
  name := "speak"
  params := []
  body := (.str "Woof")

/-- `class Dog < Animal` -/
def «Dog» : ClassDef where
  name := "Dog"
  members := [.defn Dog.«speak»]
  parent := some "Animal"

/-- `class Puppy` の `def initialize(name, age)` -/
def Puppy.«initialize» : MethodDef where
  name := "initialize"
  params := ["name", "age"]
  body := (.seq (.assign "%ctor" (.call "Dog#initialize" [(.var "%ctor"), (.var "name")])) (.ivarSet "@age" (.var "age")))

/-- `class Puppy` の `def speak()` -/
def Puppy.«speak» : MethodDef where
  name := "speak"
  params := []
  body := (.binop .add (.call "Dog#speak" [.self]) (.str "!"))

/-- `class Puppy` の `def age()` -/
def Puppy.«age» : MethodDef where
  name := "age"
  params := []
  body := (.ivar "@age")

/-- `class Puppy < Dog` -/
def «Puppy» : ClassDef where
  name := "Puppy"
  members := [.defn Puppy.«initialize», .defn Puppy.«speak», .defn Puppy.«age»]
  parent := some "Dog"

/-- `class Cat` の `def intro()` -/
def Cat.«intro» : MethodDef where
  name := "intro"
  params := []
  body := (.binop .add (.call "Animal#intro" [.self]) (.str " (purr)"))

/-- `class Cat < Animal` -/
def «Cat» : ClassDef where
  name := "Cat"
  members := [.defn Cat.«intro»]
  parent := some "Animal"

/-- `tests/programs/inherit.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Animal»,
  .classDef «Dog»,
  .classDef «Puppy»,
  .classDef «Cat»,
  .expr (.puts [(.send (.new "Animal" [(.str "a")]) "intro" [])]),
  .expr (.puts [(.send (.new "Dog" [(.str "d")]) "intro" [])]),
  .expr (.assign "p" (.new "Puppy" [(.str "p"), (.int 1)])),
  .expr (.puts [(.send (.var "p") "intro" [])]),
  .expr (.puts [(.send (.var "p") "age" [])]),
  .expr (.puts [(.send (.new "Cat" [(.str "c")]) "intro" [])]),
  .expr (.puts [(.isA (.var "p") "Dog")]),
  .expr (.puts [(.isA (.var "p") "Animal")]),
  .expr (.puts [(.isA (.new "Dog" [(.str "x")]) "Puppy")]),
  .expr (.puts [(.isA (.new "Cat" [(.str "y")]) "Dog")]),
  .expr (.puts [(.isA (.var "p") "Object")]),
  .expr (.puts [(.isA (.var "p") "Comparable")])]

end SpinelSem.FromRuby.Inherit

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.Inherit.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `class Animal` の `def initialize(name)` を翻訳した Lean のコード。 -/
def Animal.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@name" (← var "name")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Animal.«initialize_eq» (call : Callee) : denote call Inherit.Animal.«initialize».body = Animal.«initialize» call := by
  simp only [Inherit.Animal.«initialize», Animal.«initialize», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class Animal` の `def speak()` を翻訳した Lean のコード。 -/
def Animal.«speak» (call : Callee) : RubyM Value := do
  strLit "..."

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Animal.«speak_eq» (call : Callee) : denote call Inherit.Animal.«speak».body = Animal.«speak» call := by
  simp only [Inherit.Animal.«speak», Animal.«speak», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class Animal` の `def intro()` を翻訳した Lean のコード。 -/
def Animal.«intro» (call : Callee) : RubyM Value := do
  binop .add (← binop .add (← dispatch call (← selfVal) "name" []) (← strLit " says ")) (← dispatch call (← selfVal) "speak" [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Animal.«intro_eq» (call : Callee) : denote call Inherit.Animal.«intro».body = Animal.«intro» call := by
  simp only [Inherit.Animal.«intro», Animal.«intro», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class Dog` の `def speak()` を翻訳した Lean のコード。 -/
def Dog.«speak» (call : Callee) : RubyM Value := do
  strLit "Woof"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Dog.«speak_eq» (call : Callee) : denote call Inherit.Dog.«speak».body = Dog.«speak» call := by
  simp only [Inherit.Dog.«speak», Dog.«speak», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class Puppy` の `def initialize(name, age)` を翻訳した Lean のコード。 -/
def Puppy.«initialize» (call : Callee) : RubyM Value := do
  let _ ← assign "%ctor" (← call "Dog#initialize" [← var "%ctor", ← var "name"])
  ivarSet "@age" (← var "age")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Puppy.«initialize_eq» (call : Callee) : denote call Inherit.Puppy.«initialize».body = Puppy.«initialize» call := by
  simp only [Inherit.Puppy.«initialize», Puppy.«initialize», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class Puppy` の `def speak()` を翻訳した Lean のコード。 -/
def Puppy.«speak» (call : Callee) : RubyM Value := do
  binop .add (← call "Dog#speak" [← selfVal]) (← strLit "!")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Puppy.«speak_eq» (call : Callee) : denote call Inherit.Puppy.«speak».body = Puppy.«speak» call := by
  simp only [Inherit.Puppy.«speak», Puppy.«speak», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class Puppy` の `def age()` を翻訳した Lean のコード。 -/
def Puppy.«age» (call : Callee) : RubyM Value := do
  ivar "@age"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Puppy.«age_eq» (call : Callee) : denote call Inherit.Puppy.«age».body = Puppy.«age» call := by
  simp only [Inherit.Puppy.«age», Puppy.«age», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class Cat` の `def intro()` を翻訳した Lean のコード。 -/
def Cat.«intro» (call : Callee) : RubyM Value := do
  binop .add (← call "Animal#intro" [← selfVal]) (← strLit " (purr)")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Cat.«intro_eq» (call : Callee) : denote call Inherit.Cat.«intro».body = Cat.«intro» call := by
  simp only [Inherit.Cat.«intro», Cat.«intro», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.Inherit.Code
