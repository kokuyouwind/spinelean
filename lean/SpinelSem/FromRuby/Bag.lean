-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/bag.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.Bag

open SpinelSem

/-- `class Bag` の `def initialize()` -/
def Bag.«initialize» : MethodDef where
  name := "initialize"
  params := []
  body := (.ivarSet "@items" (.arr []))

/-- `class Bag` の `def add(x)` -/
def Bag.«add» : MethodDef where
  name := "add"
  params := ["x"]
  body := (.seq (.send (.ivar "@items") "push" [(.var "x")]) .self)

/-- `class Bag` の `def each()` -/
def Bag.«each» : MethodDef where
  name := "each"
  params := []
  body := (.seq (.assign "i" (.int 0)) (.seq (.whileLoop (.binop .lt (.var "i") (.send (.ivar "@items") "size" [])) (.seq (.yield [(.send (.ivar "@items") "[]" [(.var "i")])]) (.assign "i" (.binop .add (.var "i") (.int 1))))) .self))

/-- `class Bag` の `def inject(acc)` -/
def Bag.«inject» : MethodDef where
  name := "inject"
  params := ["acc"]
  body := (.seq (.sendBlock .self "each" [] ["x"] ["x"] (.assign "acc" (.yield [(.var "acc"), (.var "x")]))) (.var "acc"))

/-- `class Bag` の `def sum()` -/
def Bag.«sum» : MethodDef where
  name := "sum"
  params := []
  body := (.sendBlock .self "inject" [(.int 0)] ["s", "x"] ["s", "x"] (.binop .add (.var "s") (.var "x")))

/-- `class Bag` の `def count_if()` -/
def Bag.«count_if» : MethodDef where
  name := "count_if"
  params := []
  body := (.seq (.assign "n" (.int 0)) (.seq (.sendBlock .self "each" [] ["x"] ["x"] (.ite (.yield [(.var "x")]) (.assign "n" (.binop .add (.var "n") (.int 1))) .nil)) (.var "n")))

/-- `class Bag` -/
def «Bag» : ClassDef where
  name := "Bag"
  members := [.defn Bag.«initialize», .defn Bag.«add», .defn Bag.«each», .defn Bag.«inject», .defn Bag.«sum», .defn Bag.«count_if»]

/-- `tests/programs/bag.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Bag»,
  .expr (.assign "b" (.new "Bag" [])),
  .expr (.send (.send (.send (.send (.send (.var "b") "add" [(.int 3)]) "add" [(.int 1)]) "add" [(.int 4)]) "add" [(.int 1)]) "add" [(.int 5)]),
  .expr (.assign "t" (.int 0)),
  .expr (.sendBlock (.var "b") "each" [] ["x"] ["x"] (.assign "t" (.binop .add (.var "t") (.binop .mul (.var "x") (.var "x"))))),
  .expr (.puts [(.var "t")]),
  .expr (.puts [(.send (.var "b") "sum" [])]),
  .expr (.puts [(.sendBlock (.var "b") "inject" [(.int 1)] ["p", "x"] ["p", "x"] (.binop .mul (.var "p") (.var "x")))]),
  .expr (.puts [(.sendBlock (.var "b") "count_if" [] ["x"] ["x"] (.binop .gt (.var "x") (.int 2)))]),
  .expr (.puts [(.sendBlock (.var "b") "inject" [(.int 0)] ["m", "x"] ["m", "x"] (.ite (.binop .gt (.var "x") (.var "m")) (.var "x") (.var "m")))])]

end SpinelSem.FromRuby.Bag

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.Bag.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `class Bag` の `def initialize()` を翻訳した Lean のコード。 -/
def Bag.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@items" (← arrLit [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Bag.«initialize_eq» (call : Callee) : denote call Bag.Bag.«initialize».body = Bag.«initialize» call := by
  simp only [Bag.Bag.«initialize», Bag.«initialize», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class Bag` の `def add(x)` を翻訳した Lean のコード。 -/
def Bag.«add» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← ivar "@items") "push" [← var "x"]
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Bag.«add_eq» (call : Callee) : denote call Bag.Bag.«add».body = Bag.«add» call := by
  simp only [Bag.Bag.«add», Bag.«add», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class Bag` の `def each()` を翻訳した Lean のコード。 -/
def Bag.«each» (call : Callee) : RubyM Value := do
  let _ ← assign "i" (← lit 0)
  let _ ← whileM (do binop .lt (← var "i") (← dispatch call (← ivar "@items") "size" [])) (do
    let _ ← yieldM [← dispatch call (← ivar "@items") "[]" [← var "i"]]
    assign "i" (← binop .add (← var "i") (← lit 1))
  )
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Bag.«each_eq» (call : Callee) : denote call Bag.Bag.«each».body = Bag.«each» call := by
  simp only [Bag.Bag.«each», Bag.«each», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class Bag` の `def inject(acc)` を翻訳した Lean のコード。 -/
def Bag.«inject» (call : Callee) : RubyM Value := do
  let _ ← sendBlock call (← selfVal) "each" [] (blockM ["x"] ["x"] (do
    assign "acc" (← yieldM [← var "acc", ← var "x"])
  ))
  var "acc"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Bag.«inject_eq» (call : Callee) : denote call Bag.Bag.«inject».body = Bag.«inject» call := by
  simp only [Bag.Bag.«inject», Bag.«inject», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class Bag` の `def sum()` を翻訳した Lean のコード。 -/
def Bag.«sum» (call : Callee) : RubyM Value := do
  sendBlock call (← selfVal) "inject" [← lit 0] (blockM ["s", "x"] ["s", "x"] (do
    binop .add (← var "s") (← var "x")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Bag.«sum_eq» (call : Callee) : denote call Bag.Bag.«sum».body = Bag.«sum» call := by
  simp only [Bag.Bag.«sum», Bag.«sum», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class Bag` の `def count_if()` を翻訳した Lean のコード。 -/
def Bag.«count_if» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← lit 0)
  let _ ← sendBlock call (← selfVal) "each" [] (blockM ["x"] ["x"] (do
    if (← yieldM [← var "x"]).truthy then
      assign "n" (← binop .add (← var "n") (← lit 1))
    else
      pure .nil
  ))
  var "n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Bag.«count_if_eq» (call : Callee) : denote call Bag.Bag.«count_if».body = Bag.«count_if» call := by
  simp only [Bag.Bag.«count_if», Bag.«count_if», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.Bag.Code
