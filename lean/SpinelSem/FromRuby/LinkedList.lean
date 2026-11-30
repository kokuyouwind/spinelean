-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/linked_list.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.LinkedList

open SpinelSem

/-- `class Node` の `def initialize(head, tail)` -/
def Node.«initialize» : MethodDef where
  name := "initialize"
  params := ["head", "tail"]
  body := (.seq (.ivarSet "@head" (.var "head")) (.ivarSet "@tail" (.var "tail")))

/-- `class Node` -/
def «Node» : ClassDef where
  name := "Node"
  members := [.reader "head", .reader "tail", .defn Node.«initialize»]

/-- `def list_length(l)` -/
def «list_length» : MethodDef where
  name := "list_length"
  params := ["l"]
  body := (.ite (.binop .eq (.var "l") .nil) (.int 0) (.binop .add (.int 1) (.call "list_length" [(.send (.var "l") "tail" [])])))

/-- `def append(a, b)` -/
def «append» : MethodDef where
  name := "append"
  params := ["a", "b"]
  body := (.ite (.binop .eq (.var "a") .nil) (.var "b") (.new "Node" [(.send (.var "a") "head" []), (.call "append" [(.send (.var "a") "tail" []), (.var "b")])]))

/-- `def rev_onto(l, acc)` -/
def «rev_onto» : MethodDef where
  name := "rev_onto"
  params := ["l", "acc"]
  body := (.ite (.binop .eq (.var "l") .nil) (.var "acc") (.call "rev_onto" [(.send (.var "l") "tail" []), (.new "Node" [(.send (.var "l") "head" []), (.var "acc")])]))

/-- `def reverse(l)` -/
def «reverse» : MethodDef where
  name := "reverse"
  params := ["l"]
  body := (.call "rev_onto" [(.var "l"), .nil])

/-- `def range_list(n)` -/
def «range_list» : MethodDef where
  name := "range_list"
  params := ["n"]
  body := (.ite (.binop .eq (.var "n") (.int 0)) .nil (.new "Node" [(.var "n"), (.call "range_list" [(.binop .sub (.var "n") (.int 1))])]))

/-- `def show(l)` -/
def «show» : MethodDef where
  name := "show"
  params := ["l"]
  body := (.ite (.binop .eq (.var "l") .nil) (.str "") (.interp [(.send (.var "l") "head" []), (.str " "), (.call "show" [(.send (.var "l") "tail" [])])]))

/-- `tests/programs/linked_list.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Node»,
  .defn «list_length»,
  .defn «append»,
  .defn «rev_onto»,
  .defn «reverse»,
  .defn «range_list»,
  .defn «show»,
  .expr (.assign "a" (.call "range_list" [(.int 3)])),
  .expr (.assign "b" (.new "Node" [(.int 10), (.new "Node" [(.int 20), .nil])])),
  .expr (.puts [(.call "show" [(.var "a")])]),
  .expr (.puts [(.call "show" [(.call "append" [(.var "a"), (.var "b")])])]),
  .expr (.puts [(.call "show" [(.call "reverse" [(.call "append" [(.var "a"), (.var "b")])])])]),
  .expr (.puts [(.call "list_length" [(.call "append" [(.var "a"), (.var "b")])])]),
  .expr (.puts [(.call "list_length" [.nil])])]

end SpinelSem.FromRuby.LinkedList

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.LinkedList.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `class Node` の `def initialize(head, tail)` を翻訳した Lean のコード。 -/
def Node.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@head" (← var "head")
  ivarSet "@tail" (← var "tail")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Node.«initialize_eq» (call : Callee) : denote call LinkedList.Node.«initialize».body = Node.«initialize» call := by
  simp only [LinkedList.Node.«initialize», Node.«initialize», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def list_length(l)` を翻訳した Lean のコード（引数はローカル変数 `l`）。 -/
def «list_length» (call : Callee) : RubyM Value := do
  if (← binop .eq (← var "l") .nil).truthy then
    lit 0
  else
    binop .add (← lit 1) (← call "list_length" [← dispatch call (← var "l") "tail" []])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «list_length_eq» (call : Callee) : denote call LinkedList.«list_length».body = «list_length» call := by
  simp only [LinkedList.«list_length», «list_length», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def append(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «append» (call : Callee) : RubyM Value := do
  if (← binop .eq (← var "a") .nil).truthy then
    var "b"
  else
    newObj call "Node" [← dispatch call (← var "a") "head" [], ← call "append" [← dispatch call (← var "a") "tail" [], ← var "b"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «append_eq» (call : Callee) : denote call LinkedList.«append».body = «append» call := by
  simp only [LinkedList.«append», «append», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def rev_onto(l, acc)` を翻訳した Lean のコード（引数はローカル変数 `l`, `acc`）。 -/
def «rev_onto» (call : Callee) : RubyM Value := do
  if (← binop .eq (← var "l") .nil).truthy then
    var "acc"
  else
    call "rev_onto" [← dispatch call (← var "l") "tail" [], ← newObj call "Node" [← dispatch call (← var "l") "head" [], ← var "acc"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «rev_onto_eq» (call : Callee) : denote call LinkedList.«rev_onto».body = «rev_onto» call := by
  simp only [LinkedList.«rev_onto», «rev_onto», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def reverse(l)` を翻訳した Lean のコード（引数はローカル変数 `l`）。 -/
def «reverse» (call : Callee) : RubyM Value := do
  call "rev_onto" [← var "l", .nil]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «reverse_eq» (call : Callee) : denote call LinkedList.«reverse».body = «reverse» call := by
  simp only [LinkedList.«reverse», «reverse», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def range_list(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «range_list» (call : Callee) : RubyM Value := do
  if (← binop .eq (← var "n") (← lit 0)).truthy then
    pure .nil
  else
    newObj call "Node" [← var "n", ← call "range_list" [← binop .sub (← var "n") (← lit 1)]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_list_eq» (call : Callee) : denote call LinkedList.«range_list».body = «range_list» call := by
  simp only [LinkedList.«range_list», «range_list», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def show(l)` を翻訳した Lean のコード（引数はローカル変数 `l`）。 -/
def «show» (call : Callee) : RubyM Value := do
  if (← binop .eq (← var "l") .nil).truthy then
    strLit ""
  else
    interp [← dispatch call (← var "l") "head" [], ← strLit " ", ← call "show" [← dispatch call (← var "l") "tail" []]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «show_eq» (call : Callee) : denote call LinkedList.«show».body = «show» call := by
  simp only [LinkedList.«show», «show», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.LinkedList.Code
