-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/inherit_exc.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.InheritExc

open SpinelSem

/-- `class AppError < StandardError` -/
def «AppError» : ClassDef where
  name := "AppError"
  members := []
  parent := some "StandardError"

/-- `class NotFound < AppError` -/
def «NotFound» : ClassDef where
  name := "NotFound"
  members := []
  parent := some "AppError"

/-- `class Counter` の `def initialize()` -/
def Counter.«initialize» : MethodDef where
  name := "initialize"
  params := []
  body := (.ivarSet "@count" (.int 0))

/-- `class Counter` の `def add(n)` -/
def Counter.«add» : MethodDef where
  name := "add"
  params := ["n"]
  body := (.seq (.ivarSet "@count" (.binop .add (.ivar "@count") (.var "n"))) .self)

/-- `class Counter` -/
def «Counter» : ClassDef where
  name := "Counter"
  members := [.reader "count", .defn Counter.«initialize», .defn Counter.«add»]

/-- `class StepCounter` の `def initialize(step)` -/
def StepCounter.«initialize» : MethodDef where
  name := "initialize"
  params := ["step"]
  body := (.seq (.assign "%ctor" (.call "Counter#initialize" [(.var "%ctor")])) (.ivarSet "@step" (.var "step")))

/-- `class StepCounter` の `def tick()` -/
def StepCounter.«tick» : MethodDef where
  name := "tick"
  params := []
  body := (.send .self "add" [(.ivar "@step")])

/-- `class StepCounter < Counter` -/
def «StepCounter» : ClassDef where
  name := "StepCounter"
  members := [.defn StepCounter.«initialize», .defn StepCounter.«tick»]
  parent := some "Counter"

/-- `def find(x)` -/
def «find» : MethodDef where
  name := "find"
  params := ["x"]
  body := (.seq (.ite (.binop .gt (.var "x") (.int 3)) (.raiseC "NotFound" (.interp [(.str "not found: "), (.var "x")])) .nil) (.binop .mul (.var "x") (.int 2)))

/-- `tests/programs/inherit_exc.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «AppError»,
  .classDef «NotFound»,
  .classDef «Counter»,
  .classDef «StepCounter»,
  .defn «find»,
  .expr (.rescue (.seq (.puts [(.call "find" [(.int 1)])]) (.puts [(.call "find" [(.int 5)])])) [{ classes := ["AppError"], var := some (.var "e") }] [(.seq (.puts [(.binop .add (.str "app error: ") (.send (.var "e") "message" []))]) (.seq (.puts [(.isA (.var "e") "NotFound")]) (.seq (.puts [(.isA (.var "e") "StandardError")]) (.puts [(.isA (.var "e") "RuntimeError")]))))]),
  .expr (.rescue (.raiseC "AppError" (.str "AppError")) [{ classes := ["NotFound"], var := none }, { classes := [], var := some (.var "e") }] [(.puts [(.str "not reached")]), (.puts [(.send (.var "e") "message" [])])]),
  .expr (.rescue (.call "find" [(.int 10)]) [{ classes := ["StandardError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])]),
  .expr (.assign "c" (.new "StepCounter" [(.int 3)])),
  .expr (.send (.var "c") "tick" []),
  .expr (.send (.var "c") "tick" []),
  .expr (.puts [(.send (.var "c") "count" [])]),
  .expr (.puts [(.isA (.var "c") "Counter")]),
  .expr (.assign "d" (.new "Counter" [])),
  .expr (.send (.var "d") "add" [(.int 2)]),
  .expr (.puts [(.send (.var "d") "count" [])]),
  .expr (.raiseC "NotFound" (.str "bye"))]

end SpinelSem.FromRuby.InheritExc

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.InheritExc.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `class Counter` の `def initialize()` を翻訳した Lean のコード。 -/
def Counter.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@count" (← lit 0)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Counter.«initialize_eq» (call : Callee) : denote call InheritExc.Counter.«initialize».body = Counter.«initialize» call := by
  simp only [InheritExc.Counter.«initialize», Counter.«initialize», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class Counter` の `def add(n)` を翻訳した Lean のコード。 -/
def Counter.«add» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@count" (← binop .add (← ivar "@count") (← var "n"))
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Counter.«add_eq» (call : Callee) : denote call InheritExc.Counter.«add».body = Counter.«add» call := by
  simp only [InheritExc.Counter.«add», Counter.«add», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class StepCounter` の `def initialize(step)` を翻訳した Lean のコード。 -/
def StepCounter.«initialize» (call : Callee) : RubyM Value := do
  let _ ← assign "%ctor" (← call "Counter#initialize" [← var "%ctor"])
  ivarSet "@step" (← var "step")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem StepCounter.«initialize_eq» (call : Callee) : denote call InheritExc.StepCounter.«initialize».body = StepCounter.«initialize» call := by
  simp only [InheritExc.StepCounter.«initialize», StepCounter.«initialize», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `class StepCounter` の `def tick()` を翻訳した Lean のコード。 -/
def StepCounter.«tick» (call : Callee) : RubyM Value := do
  dispatch call (← selfVal) "add" [← ivar "@step"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem StepCounter.«tick_eq» (call : Callee) : denote call InheritExc.StepCounter.«tick».body = StepCounter.«tick» call := by
  simp only [InheritExc.StepCounter.«tick», StepCounter.«tick», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def find(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «find» (call : Callee) : RubyM Value := do
  let _ ← if (← binop .gt (← var "x") (← lit 3)).truthy then (do
      raiseCM "NotFound" (← interp [← strLit "not found: ", ← var "x"])
    ) else (do
      pure .nil
    )
  binop .mul (← var "x") (← lit 2)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «find_eq» (call : Callee) : denote call InheritExc.«find».body = «find» call := by
  simp only [InheritExc.«find», «find», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.InheritExc.Code
