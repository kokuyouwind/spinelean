-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/stack.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.Stack

open SpinelSem

/-- `class Stack` の `def initialize()` -/
def Stack.«initialize» : MethodDef where
  name := "initialize"
  params := []
  body := (.seq (.ivarSet "@items" (.arr [])) (.ivarSet "@size" (.int 0)))

/-- `class Stack` の `def push(x)` -/
def Stack.«push» : MethodDef where
  name := "push"
  params := ["x"]
  body := (.seq (.send (.ivar "@items") "push" [(.var "x")]) (.seq (.ivarSet "@size" (.binop .add (.ivar "@size") (.int 1))) .self))

/-- `class Stack` の `def pop()` -/
def Stack.«pop» : MethodDef where
  name := "pop"
  params := []
  body := (.ite (.binop .eq (.ivar "@size") (.int 0)) .nil (.seq (.ivarSet "@size" (.binop .sub (.ivar "@size") (.int 1))) (.send (.ivar "@items") "pop" [])))

/-- `class Stack` の `def peek()` -/
def Stack.«peek» : MethodDef where
  name := "peek"
  params := []
  body := (.ite (.binop .eq (.ivar "@size") (.int 0)) .nil (.send (.ivar "@items") "[]" [(.binop .sub (.ivar "@size") (.int 1))]))

/-- `class Stack` の `def empty?()` -/
def Stack.«empty?» : MethodDef where
  name := "empty?"
  params := []
  body := (.binop .eq (.ivar "@size") (.int 0))

/-- `class Stack` の `def sum()` -/
def Stack.«sum» : MethodDef where
  name := "sum"
  params := []
  body := (.seq (.assign "t" (.int 0)) (.seq (.sendBlock (.ivar "@items") "each" [] ["x"] ["x"] (.assign "t" (.binop .add (.var "t") (.var "x")))) (.var "t")))

/-- `class Stack` -/
def «Stack» : ClassDef where
  name := "Stack"
  members := [.reader "size", .defn Stack.«initialize», .defn Stack.«push», .defn Stack.«pop», .defn Stack.«peek», .defn Stack.«empty?», .defn Stack.«sum»]

/-- `tests/programs/stack.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Stack»,
  .expr (.assign "s" (.new "Stack" [])),
  .expr (.send (.var "s") "push" [(.int 1)]),
  .expr (.send (.send (.var "s") "push" [(.int 2)]) "push" [(.int 3)]),
  .expr (.puts [(.send (.var "s") "size" [])]),
  .expr (.puts [(.send (.var "s") "sum" [])]),
  .expr (.puts [(.send (.var "s") "pop" [])]),
  .expr (.puts [(.send (.var "s") "peek" [])]),
  .expr (.assign "t" (.var "s")),
  .expr (.send (.var "t") "push" [(.int 10)]),
  .expr (.puts [(.send (.var "s") "peek" [])]),
  .expr (.puts [(.send (.var "s") "pop" [])]),
  .expr (.puts [(.send (.var "s") "pop" [])]),
  .expr (.puts [(.send (.var "s") "pop" [])]),
  .expr (.puts [(.send (.var "s") "empty?" [])]),
  .expr (.puts [(.binop .eq (.send (.var "s") "pop" []) .nil)])]

end SpinelSem.FromRuby.Stack

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.Stack.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `class Stack` の `def initialize()` を翻訳した Lean のコード。 -/
def Stack.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@items" (← arrLit [])
  ivarSet "@size" (← lit 0)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Stack.«initialize_eq» (call : Callee) : denote call Stack.Stack.«initialize».body = Stack.«initialize» call := by
  simp only [Stack.Stack.«initialize», Stack.«initialize», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class Stack` の `def push(x)` を翻訳した Lean のコード。 -/
def Stack.«push» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← ivar "@items") "push" [← var "x"]
  let _ ← ivarSet "@size" (← binop .add (← ivar "@size") (← lit 1))
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Stack.«push_eq» (call : Callee) : denote call Stack.Stack.«push».body = Stack.«push» call := by
  simp only [Stack.Stack.«push», Stack.«push», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class Stack` の `def pop()` を翻訳した Lean のコード。 -/
def Stack.«pop» (call : Callee) : RubyM Value := do
  if (← binop .eq (← ivar "@size") (← lit 0)).truthy then
    pure .nil
  else
    let _ ← ivarSet "@size" (← binop .sub (← ivar "@size") (← lit 1))
    dispatch call (← ivar "@items") "pop" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Stack.«pop_eq» (call : Callee) : denote call Stack.Stack.«pop».body = Stack.«pop» call := by
  simp only [Stack.Stack.«pop», Stack.«pop», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class Stack` の `def peek()` を翻訳した Lean のコード。 -/
def Stack.«peek» (call : Callee) : RubyM Value := do
  if (← binop .eq (← ivar "@size") (← lit 0)).truthy then
    pure .nil
  else
    dispatch call (← ivar "@items") "[]" [← binop .sub (← ivar "@size") (← lit 1)]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Stack.«peek_eq» (call : Callee) : denote call Stack.Stack.«peek».body = Stack.«peek» call := by
  simp only [Stack.Stack.«peek», Stack.«peek», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class Stack` の `def empty?()` を翻訳した Lean のコード。 -/
def Stack.«empty?» (call : Callee) : RubyM Value := do
  binop .eq (← ivar "@size") (← lit 0)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Stack.«empty?_eq» (call : Callee) : denote call Stack.Stack.«empty?».body = Stack.«empty?» call := by
  simp only [Stack.Stack.«empty?», Stack.«empty?», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class Stack` の `def sum()` を翻訳した Lean のコード。 -/
def Stack.«sum» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← sendBlock call (← ivar "@items") "each" [] (blockM ["x"] ["x"] (do
    assign "t" (← binop .add (← var "t") (← var "x"))
  ))
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Stack.«sum_eq» (call : Callee) : denote call Stack.Stack.«sum».body = Stack.«sum» call := by
  simp only [Stack.Stack.«sum», Stack.«sum», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.Stack.Code
