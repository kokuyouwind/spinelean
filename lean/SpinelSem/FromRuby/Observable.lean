-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/observable.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.Observable

open SpinelSem

/-- `module Observable` の `def add_observer(observer, func = :update)` -/
def Observable.«add_observer» : MethodDef where
  name := "add_observer"
  params := ["observer", "func"]
  body := (.seq (.ite (.send .self "%ivar_defined" [(.str "@observer_peers")]) .nil (.ivarSet "@observer_peers" (.hash [.nil]))) (.seq (.ite (.send (.var "observer") "respond_to?" [(.var "func")]) .nil (.raiseC "NoMethodError" (.interp [(.str "observer does not respond to `"), (.var "func"), (.str "'")]))) (.send (.ivar "@observer_peers") "[]=" [(.var "observer"), (.var "func")])))
  defaults := [(.sym "update")]

/-- `module Observable` の `def delete_observer(observer)` -/
def Observable.«delete_observer» : MethodDef where
  name := "delete_observer"
  params := ["observer"]
  body := (.ite (.send .self "%ivar_defined" [(.str "@observer_peers")]) (.send (.ivar "@observer_peers") "delete" [(.var "observer")]) .nil)

/-- `module Observable` の `def delete_observers()` -/
def Observable.«delete_observers» : MethodDef where
  name := "delete_observers"
  params := []
  body := (.ite (.send .self "%ivar_defined" [(.str "@observer_peers")]) (.send (.ivar "@observer_peers") "clear" []) .nil)

/-- `module Observable` の `def count_observers()` -/
def Observable.«count_observers» : MethodDef where
  name := "count_observers"
  params := []
  body := (.ite (.send .self "%ivar_defined" [(.str "@observer_peers")]) (.send (.ivar "@observer_peers") "size" []) (.int 0))

/-- `module Observable` の `def changed(state = true)` -/
def Observable.«changed» : MethodDef where
  name := "changed"
  params := ["state"]
  body := (.ivarSet "@observer_state" (.var "state"))
  defaults := [(.bool true)]

/-- `module Observable` の `def changed?()` -/
def Observable.«changed?» : MethodDef where
  name := "changed?"
  params := []
  body := (.ite (.andOp (.send .self "%ivar_defined" [(.str "@observer_state")]) (.ivar "@observer_state")) (.bool true) (.bool false))

/-- `module Observable` の `def notify_observers(*arg)` -/
def Observable.«notify_observers» : MethodDef where
  name := "notify_observers"
  params := []
  body := (.ite (.andOp (.send .self "%ivar_defined" [(.str "@observer_state")]) (.ivar "@observer_state")) (.seq (.ite (.send .self "%ivar_defined" [(.str "@observer_peers")]) (.sendBlock (.ivar "@observer_peers") "each" [] ["k", "v"] ["k", "v"] (.send (.var "k") "%splat" [(.var "v"), (.var "arg")])) .nil) (.ivarSet "@observer_state" (.bool false))) .nil)
  rest := some "arg"

/-- `module Observable` -/
def «Observable» : ClassDef where
  name := "Observable"
  members := [.defn Observable.«add_observer», .defn Observable.«delete_observer», .defn Observable.«delete_observers», .defn Observable.«count_observers», .defn Observable.«changed», .defn Observable.«changed?», .defn Observable.«notify_observers»]
  isModule := true

/-- `class Ticker` の `def tick(*args)` -/
def Ticker.«tick» : MethodDef where
  name := "tick"
  params := []
  body := (.seq (.send .self "changed" []) (.send .self "%splat" [(.sym "notify_observers"), (.var "args")]))
  rest := some "args"

/-- `class Ticker` -/
def «Ticker» : ClassDef where
  name := "Ticker"
  members := [.defn Ticker.«tick», .writer "%frozen"]
  includes := ["Observable"]

/-- `class Watcher` の `def initialize(name, out)` -/
def Watcher.«initialize» : MethodDef where
  name := "initialize"
  params := ["name", "out"]
  body := (.seq (.ivarSet "@name" (.var "name")) (.seq (.ivarSet "@out" (.var "out")) (.ivarSet "@count" (.int 0))))

/-- `class Watcher` の `def count()` -/
def Watcher.«count» : MethodDef where
  name := "count"
  params := []
  body := (.ivar "@count")

/-- `class Watcher` の `def update(*args)` -/
def Watcher.«update» : MethodDef where
  name := "update"
  params := []
  body := (.seq (.ivarSet "@count" (.binop .add (.ivar "@count") (.int 1))) (.send (.ivar "@out") "<<" [(.arr [(.ivar "@name"), (.var "args")])]))
  rest := some "args"

/-- `class Watcher` の `def deliver(item)` -/
def Watcher.«deliver» : MethodDef where
  name := "deliver"
  params := ["item"]
  body := (.send (.ivar "@out") "<<" [(.arr [(.ivar "@name"), (.sym "deliver"), (.var "item")])])

/-- `class Watcher` -/
def «Watcher» : ClassDef where
  name := "Watcher"
  members := [.defn Watcher.«initialize», .defn Watcher.«count», .defn Watcher.«update», .defn Watcher.«deliver»]

/-- `class Stock` の `def initialize(price)` -/
def Stock.«initialize» : MethodDef where
  name := "initialize"
  params := ["price"]
  body := (.ivarSet "@price" (.var "price"))

/-- `class Stock` の `def price=(value)` -/
def Stock.«price=» : MethodDef where
  name := "price="
  params := ["value"]
  body := (.seq (.ite (.binop .ne (.var "value") (.ivar "@price")) (.send .self "changed" []) .nil) (.seq (.ivarSet "@price" (.var "value")) (.send .self "notify_observers" [.self, (.var "value")])))

/-- `class Stock` -/
def «Stock» : ClassDef where
  name := "Stock"
  members := [.reader "price", .defn Stock.«initialize», .defn Stock.«price=»]
  includes := ["Observable"]

/-- `class Quitter` の `def initialize(subject, out)` -/
def Quitter.«initialize» : MethodDef where
  name := "initialize"
  params := ["subject", "out"]
  body := (.seq (.ivarSet "@subject" (.var "subject")) (.seq (.ivarSet "@out" (.var "out")) (.ivarSet "@calls" (.int 0))))

/-- `class Quitter` の `def update(*args)` -/
def Quitter.«update» : MethodDef where
  name := "update"
  params := []
  body := (.seq (.ivarSet "@calls" (.binop .add (.ivar "@calls") (.int 1))) (.seq (.send (.ivar "@out") "<<" [(.var "args")]) (.send (.ivar "@subject") "delete_observer" [.self])))
  rest := some "args"

/-- `class Quitter` -/
def «Quitter» : ClassDef where
  name := "Quitter"
  members := [.defn Quitter.«initialize», .defn Quitter.«update»]

/-- `class Switcher` の `def initialize(subject, target, out)` -/
def Switcher.«initialize» : MethodDef where
  name := "initialize"
  params := ["subject", "target", "out"]
  body := (.seq (.ivarSet "@subject" (.var "subject")) (.seq (.ivarSet "@target" (.var "target")) (.seq (.ivarSet "@out" (.var "out")) (.ivarSet "@calls" (.int 0)))))

/-- `class Switcher` の `def update(*args)` -/
def Switcher.«update» : MethodDef where
  name := "update"
  params := []
  body := (.seq (.ivarSet "@calls" (.binop .add (.ivar "@calls") (.int 1))) (.seq (.send (.ivar "@out") "<<" [(.arr [(.sym "switch"), (.var "args")])]) (.send (.ivar "@subject") "add_observer" [(.ivar "@target"), (.sym "deliver")])))
  rest := some "args"

/-- `class Switcher` -/
def «Switcher» : ClassDef where
  name := "Switcher"
  members := [.defn Switcher.«initialize», .defn Switcher.«update»]

/-- `class Recruiter` の `def initialize(subject, recruit)` -/
def Recruiter.«initialize» : MethodDef where
  name := "initialize"
  params := ["subject", "recruit"]
  body := (.seq (.ivarSet "@subject" (.var "subject")) (.seq (.ivarSet "@recruit" (.var "recruit")) (.ivarSet "@calls" (.int 0))))

/-- `class Recruiter` の `def update(*args)` -/
def Recruiter.«update» : MethodDef where
  name := "update"
  params := []
  body := (.seq (.ivarSet "@calls" (.binop .add (.ivar "@calls") (.int 1))) (.send (.ivar "@subject") "add_observer" [(.ivar "@recruit")]))
  rest := some "args"

/-- `class Recruiter` -/
def «Recruiter» : ClassDef where
  name := "Recruiter"
  members := [.defn Recruiter.«initialize», .defn Recruiter.«update»]

/-- `class Log` の `def initialize()` -/
def Log.«initialize» : MethodDef where
  name := "initialize"
  params := []
  body := (.seq (.ivarSet "@lines" (.arr [])) (.ivarSet "@last" .nil))

/-- `class Log` の `def update(stock, value)` -/
def Log.«update» : MethodDef where
  name := "update"
  params := ["stock", "value"]
  body := (.seq (.ivarSet "@last" (.var "stock")) (.send (.ivar "@lines") "<<" [(.interp [(.str "price "), (.var "value")])]))

/-- `class Log` の `def lines()` -/
def Log.«lines» : MethodDef where
  name := "lines"
  params := []
  body := (.ivar "@lines")

/-- `class Log` -/
def «Log» : ClassDef where
  name := "Log"
  members := [.defn Log.«initialize», .defn Log.«update», .defn Log.«lines»]

/-- `tests/programs/observable.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Observable»,
  .classDef «Ticker»,
  .classDef «Watcher»,
  .classDef «Stock»,
  .classDef «Quitter»,
  .classDef «Switcher»,
  .classDef «Recruiter»,
  .classDef «Log»,
  .expr (.assign "out" (.arr [])),
  .expr (.assign "ticker" (.new "Ticker" [])),
  .expr (.pOut [(.send (.var "ticker") "count_observers" [])]),
  .expr (.assign "w1" (.new "Watcher" [(.str "w1"), (.var "out")])),
  .expr (.assign "w2" (.new "Watcher" [(.str "w2"), (.var "out")])),
  .expr (.pOut [(.send (.var "ticker") "add_observer" [(.var "w1")])]),
  .expr (.pOut [(.send (.var "ticker") "count_observers" [])]),
  .expr (.send (.var "ticker") "tick" [(.str "test"), (.int 123)]),
  .expr (.send (.var "ticker") "add_observer" [(.var "w2")]),
  .expr (.pOut [(.send (.var "ticker") "count_observers" [])]),
  .expr (.send (.var "ticker") "tick" [(.int 42)]),
  .expr (.send (.var "ticker") "tick" []),
  .expr (.pOut [(.var "out")]),
  .expr (.pOut [(.send (.send (.var "ticker") "delete_observer" [(.var "w1")]) "inspect" [])]),
  .expr (.send (.var "ticker") "tick" [(.sym "cats")]),
  .expr (.pOut [(.send (.var "out") "last" []), (.send (.var "w1") "count" []), (.send (.var "w2") "count" [])]),
  .expr (.send (.var "ticker") "add_observer" [(.var "w1"), (.sym "deliver")]),
  .expr (.send (.var "ticker") "tick" [(.int 7)]),
  .expr (.pOut [(.send (.var "out") "last" [(.int 2)])]),
  .expr (.pOut [(.send (.var "ticker") "add_observer" [(.var "w2"), (.sym "deliver")])]),
  .expr (.pOut [(.send (.var "ticker") "count_observers" [])]),
  .expr (.send (.var "ticker") "notify_observers" [(.int 1)]),
  .expr (.pOut [(.send (.var "ticker") "changed?" [])]),
  .expr (.send (.var "ticker") "changed" []),
  .expr (.pOut [(.send (.var "ticker") "changed?" [])]),
  .expr (.send (.var "ticker") "notify_observers" [(.int 2)]),
  .expr (.pOut [(.send (.var "out") "last" [(.int 2)])]),
  .expr (.send (.var "ticker") "delete_observers" []),
  .expr (.pOut [(.send (.var "ticker") "count_observers" [])]),
  .expr (.send (.var "ticker") "tick" [(.str "nope")]),
  .expr (.pOut [(.send (.var "out") "size" [])]),
  .expr (.rescue (.send (.var "ticker") "add_observer" [(.new "Log" []), (.sym "missing")]) [{ classes := ["NoMethodError"], var := some (.var "e") }] [(.pOut [(.send (.var "e") "message" [])])]),
  .expr (.assign "s" (.new "Stock" [(.int 10)])),
  .expr (.pOut [(.send (.var "s") "changed?" [])]),
  .expr (.assign "log" (.new "Log" [])),
  .expr (.send (.var "s") "add_observer" [(.var "log")]),
  .expr (.seq (.send (.var "s") "price=" [(.int 10)]) (.int 10)),
  .expr (.seq (.send (.var "s") "price=" [(.int 12)]) (.int 12)),
  .expr (.seq (.send (.var "s") "price=" [(.int 12)]) (.int 12)),
  .expr (.seq (.send (.var "s") "price=" [(.int 9)]) (.int 9)),
  .expr (.pOut [(.send (.var "log") "lines" [])]),
  .expr (.pOut [(.send (.var "s") "changed?" [])]),
  .expr (.pOut [(.send (.var "s") "changed" [])]),
  .expr (.pOut [(.send (.var "s") "changed?" [])]),
  .expr (.pOut [(.send (.var "s") "changed" [(.bool false)])]),
  .expr (.pOut [(.send (.var "s") "changed?" [])]),
  .expr (.pOut [(.send (.var "s") "notify_observers" [(.var "s"), (.int 0)])]),
  .expr (.pOut [(.send (.send (.var "log") "lines" []) "size" [])]),
  .expr (.send (.var "s") "changed" []),
  .expr (.pOut [(.send (.var "s") "notify_observers" [(.var "s"), (.int 1)])]),
  .expr (.pOut [(.send (.var "s") "changed?" []), (.send (.send (.var "log") "lines" []) "last" [])]),
  .expr (.pOut [(.seq (.send (.var "s") "price=" [(.int 20)]) (.int 20))]),
  .expr (.pOut [(.send (.send (.var "log") "lines" []) "last" [])]),
  .expr (.assign "out2" (.arr [])),
  .expr (.assign "t2" (.new "Ticker" [])),
  .expr (.assign "w3" (.new "Watcher" [(.str "w3"), (.var "out2")])),
  .expr (.send (.var "t2") "add_observer" [(.var "w3")]),
  .expr (.send (.var "t2") "add_observer" [(.new "Quitter" [(.var "t2"), (.var "out2")])]),
  .expr (.send (.var "t2") "tick" [(.int 1)]),
  .expr (.pOut [(.send (.var "t2") "count_observers" [])]),
  .expr (.send (.var "t2") "tick" [(.int 2)]),
  .expr (.pOut [(.var "out2")]),
  .expr (.assign "out3" (.arr [])),
  .expr (.assign "t3" (.new "Ticker" [])),
  .expr (.assign "w4" (.new "Watcher" [(.str "w4"), (.var "out3")])),
  .expr (.send (.var "t3") "add_observer" [(.new "Switcher" [(.var "t3"), (.var "w4"), (.var "out3")])]),
  .expr (.send (.var "t3") "add_observer" [(.var "w4")]),
  .expr (.send (.var "t3") "tick" [(.int 1)]),
  .expr (.pOut [(.var "out3")]),
  .expr (.assign "out4" (.arr [])),
  .expr (.assign "t4" (.new "Ticker" [])),
  .expr (.assign "w5" (.new "Watcher" [(.str "w5"), (.var "out4")])),
  .expr (.assign "w6" (.new "Watcher" [(.str "w6"), (.var "out4")])),
  .expr (.assign "w7" (.new "Watcher" [(.str "w7"), (.var "out4")])),
  .expr (.send (.var "t4") "add_observer" [(.var "w5")]),
  .expr (.send (.var "t4") "add_observer" [(.new "Recruiter" [(.var "t4"), (.var "w7")])]),
  .expr (.send (.var "t4") "add_observer" [(.var "w6")]),
  .expr (.rescue (.send (.var "t4") "tick" [(.int 1)]) [{ classes := ["RuntimeError"], var := some (.var "e") }] [(.pOut [(.send (.var "e") "message" [])])]),
  .expr (.pOut [(.var "out4"), (.send (.var "t4") "changed?" [])])]

end SpinelSem.FromRuby.Observable

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.Observable.Code

open SpinelSem

/-- `module Observable` の `def add_observer(observer, func = :update)` を翻訳した Lean のコード。 -/
def Observable.«add_observer» (call : Callee) : RubyM Value := do
  let _ ← if (← dispatch call (← selfVal) "%ivar_defined" [← strLit "@observer_peers"]).truthy then (do
      pure .nil
    ) else (do
      ivarSet "@observer_peers" (← hashLit [.nil])
    )
  let _ ← if (← dispatch call (← var "observer") "respond_to?" [← var "func"]).truthy then (do
      pure .nil
    ) else (do
      raiseCM "NoMethodError" (← interp [← strLit "observer does not respond to `", ← var "func", ← strLit "'"])
    )
  dispatch call (← ivar "@observer_peers") "[]=" [← var "observer", ← var "func"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Observable.«add_observer_eq» (call : Callee) : denote call Observable.Observable.«add_observer».body = Observable.«add_observer» call := by
  simp only [Observable.Observable.«add_observer», Observable.«add_observer», denote_unfold] <;> rfl

/-- `module Observable` の `def delete_observer(observer)` を翻訳した Lean のコード。 -/
def Observable.«delete_observer» (call : Callee) : RubyM Value := do
  if (← dispatch call (← selfVal) "%ivar_defined" [← strLit "@observer_peers"]).truthy then
    dispatch call (← ivar "@observer_peers") "delete" [← var "observer"]
  else
    pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Observable.«delete_observer_eq» (call : Callee) : denote call Observable.Observable.«delete_observer».body = Observable.«delete_observer» call := by
  simp only [Observable.Observable.«delete_observer», Observable.«delete_observer», denote_unfold] <;> rfl

/-- `module Observable` の `def delete_observers()` を翻訳した Lean のコード。 -/
def Observable.«delete_observers» (call : Callee) : RubyM Value := do
  if (← dispatch call (← selfVal) "%ivar_defined" [← strLit "@observer_peers"]).truthy then
    dispatch call (← ivar "@observer_peers") "clear" []
  else
    pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Observable.«delete_observers_eq» (call : Callee) : denote call Observable.Observable.«delete_observers».body = Observable.«delete_observers» call := by
  simp only [Observable.Observable.«delete_observers», Observable.«delete_observers», denote_unfold] <;> rfl

/-- `module Observable` の `def count_observers()` を翻訳した Lean のコード。 -/
def Observable.«count_observers» (call : Callee) : RubyM Value := do
  if (← dispatch call (← selfVal) "%ivar_defined" [← strLit "@observer_peers"]).truthy then
    dispatch call (← ivar "@observer_peers") "size" []
  else
    lit 0

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Observable.«count_observers_eq» (call : Callee) : denote call Observable.Observable.«count_observers».body = Observable.«count_observers» call := by
  simp only [Observable.Observable.«count_observers», Observable.«count_observers», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `module Observable` の `def changed(state = true)` を翻訳した Lean のコード。 -/
def Observable.«changed» (call : Callee) : RubyM Value := do
  ivarSet "@observer_state" (← var "state")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Observable.«changed_eq» (call : Callee) : denote call Observable.Observable.«changed».body = Observable.«changed» call := by
  simp only [Observable.Observable.«changed», Observable.«changed», denote_unfold] <;> rfl

/-- `module Observable` の `def changed?()` を翻訳した Lean のコード。 -/
def Observable.«changed?» (call : Callee) : RubyM Value := do
  if (← andM (do dispatch call (← selfVal) "%ivar_defined" [← strLit "@observer_state"]) (do ivar "@observer_state")).truthy then
    pure (.bool true)
  else
    pure (.bool false)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Observable.«changed?_eq» (call : Callee) : denote call Observable.Observable.«changed?».body = Observable.«changed?» call := by
  simp only [Observable.Observable.«changed?», Observable.«changed?», denote_unfold] <;> rfl

/-- `module Observable` の `def notify_observers(*arg)` を翻訳した Lean のコード。 -/
def Observable.«notify_observers» (call : Callee) : RubyM Value := do
  if (← andM (do dispatch call (← selfVal) "%ivar_defined" [← strLit "@observer_state"]) (do ivar "@observer_state")).truthy then
    let _ ← if (← dispatch call (← selfVal) "%ivar_defined" [← strLit "@observer_peers"]).truthy then (do
        sendBlock call (← ivar "@observer_peers") "each" [] (blockM ["k", "v"] ["k", "v"] (do
          dispatch call (← var "k") "%splat" [← var "v", ← var "arg"]
        ))
      ) else (do
        pure .nil
      )
    ivarSet "@observer_state" (.bool false)
  else
    pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Observable.«notify_observers_eq» (call : Callee) : denote call Observable.Observable.«notify_observers».body = Observable.«notify_observers» call := by
  simp only [Observable.Observable.«notify_observers», Observable.«notify_observers», denote_unfold] <;> rfl

/-- `class Ticker` の `def tick(*args)` を翻訳した Lean のコード。 -/
def Ticker.«tick» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← selfVal) "changed" []
  dispatch call (← selfVal) "%splat" [← symLit "notify_observers", ← var "args"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Ticker.«tick_eq» (call : Callee) : denote call Observable.Ticker.«tick».body = Ticker.«tick» call := by
  simp only [Observable.Ticker.«tick», Ticker.«tick», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Watcher` の `def initialize(name, out)` を翻訳した Lean のコード。 -/
def Watcher.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@name" (← var "name")
  let _ ← ivarSet "@out" (← var "out")
  ivarSet "@count" (← lit 0)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Watcher.«initialize_eq» (call : Callee) : denote call Observable.Watcher.«initialize».body = Watcher.«initialize» call := by
  simp only [Observable.Watcher.«initialize», Watcher.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Watcher` の `def count()` を翻訳した Lean のコード。 -/
def Watcher.«count» (call : Callee) : RubyM Value := do
  ivar "@count"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Watcher.«count_eq» (call : Callee) : denote call Observable.Watcher.«count».body = Watcher.«count» call := by
  simp only [Observable.Watcher.«count», Watcher.«count», denote_unfold] <;> rfl

/-- `class Watcher` の `def update(*args)` を翻訳した Lean のコード。 -/
def Watcher.«update» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@count" (← binop .add (← ivar "@count") (← lit 1))
  dispatch call (← ivar "@out") "<<" [← arrLit [← ivar "@name", ← var "args"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Watcher.«update_eq» (call : Callee) : denote call Observable.Watcher.«update».body = Watcher.«update» call := by
  simp only [Observable.Watcher.«update», Watcher.«update», denote_unfold] <;> rfl

/-- `class Watcher` の `def deliver(item)` を翻訳した Lean のコード。 -/
def Watcher.«deliver» (call : Callee) : RubyM Value := do
  dispatch call (← ivar "@out") "<<" [← arrLit [← ivar "@name", ← symLit "deliver", ← var "item"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Watcher.«deliver_eq» (call : Callee) : denote call Observable.Watcher.«deliver».body = Watcher.«deliver» call := by
  simp only [Observable.Watcher.«deliver», Watcher.«deliver», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Stock` の `def initialize(price)` を翻訳した Lean のコード。 -/
def Stock.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@price" (← var "price")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Stock.«initialize_eq» (call : Callee) : denote call Observable.Stock.«initialize».body = Stock.«initialize» call := by
  simp only [Observable.Stock.«initialize», Stock.«initialize», denote_unfold] <;> rfl

/-- `class Stock` の `def price=(value)` を翻訳した Lean のコード。 -/
def Stock.«price=» (call : Callee) : RubyM Value := do
  let _ ← if (← binop .ne (← var "value") (← ivar "@price")).truthy then (do
      dispatch call (← selfVal) "changed" []
    ) else (do
      pure .nil
    )
  let _ ← ivarSet "@price" (← var "value")
  dispatch call (← selfVal) "notify_observers" [← selfVal, ← var "value"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Stock.«price=_eq» (call : Callee) : denote call Observable.Stock.«price=».body = Stock.«price=» call := by
  simp only [Observable.Stock.«price=», Stock.«price=», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Quitter` の `def initialize(subject, out)` を翻訳した Lean のコード。 -/
def Quitter.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@subject" (← var "subject")
  let _ ← ivarSet "@out" (← var "out")
  ivarSet "@calls" (← lit 0)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Quitter.«initialize_eq» (call : Callee) : denote call Observable.Quitter.«initialize».body = Quitter.«initialize» call := by
  simp only [Observable.Quitter.«initialize», Quitter.«initialize», denote_unfold] <;> rfl

/-- `class Quitter` の `def update(*args)` を翻訳した Lean のコード。 -/
def Quitter.«update» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@calls" (← binop .add (← ivar "@calls") (← lit 1))
  let _ ← dispatch call (← ivar "@out") "<<" [← var "args"]
  dispatch call (← ivar "@subject") "delete_observer" [← selfVal]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Quitter.«update_eq» (call : Callee) : denote call Observable.Quitter.«update».body = Quitter.«update» call := by
  simp only [Observable.Quitter.«update», Quitter.«update», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Switcher` の `def initialize(subject, target, out)` を翻訳した Lean のコード。 -/
def Switcher.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@subject" (← var "subject")
  let _ ← ivarSet "@target" (← var "target")
  let _ ← ivarSet "@out" (← var "out")
  ivarSet "@calls" (← lit 0)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Switcher.«initialize_eq» (call : Callee) : denote call Observable.Switcher.«initialize».body = Switcher.«initialize» call := by
  simp only [Observable.Switcher.«initialize», Switcher.«initialize», denote_unfold] <;> rfl

/-- `class Switcher` の `def update(*args)` を翻訳した Lean のコード。 -/
def Switcher.«update» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@calls" (← binop .add (← ivar "@calls") (← lit 1))
  let _ ← dispatch call (← ivar "@out") "<<" [← arrLit [← symLit "switch", ← var "args"]]
  dispatch call (← ivar "@subject") "add_observer" [← ivar "@target", ← symLit "deliver"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Switcher.«update_eq» (call : Callee) : denote call Observable.Switcher.«update».body = Switcher.«update» call := by
  simp only [Observable.Switcher.«update», Switcher.«update», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Recruiter` の `def initialize(subject, recruit)` を翻訳した Lean のコード。 -/
def Recruiter.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@subject" (← var "subject")
  let _ ← ivarSet "@recruit" (← var "recruit")
  ivarSet "@calls" (← lit 0)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Recruiter.«initialize_eq» (call : Callee) : denote call Observable.Recruiter.«initialize».body = Recruiter.«initialize» call := by
  simp only [Observable.Recruiter.«initialize», Recruiter.«initialize», denote_unfold] <;> rfl

/-- `class Recruiter` の `def update(*args)` を翻訳した Lean のコード。 -/
def Recruiter.«update» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@calls" (← binop .add (← ivar "@calls") (← lit 1))
  dispatch call (← ivar "@subject") "add_observer" [← ivar "@recruit"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Recruiter.«update_eq» (call : Callee) : denote call Observable.Recruiter.«update».body = Recruiter.«update» call := by
  simp only [Observable.Recruiter.«update», Recruiter.«update», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Log` の `def initialize()` を翻訳した Lean のコード。 -/
def Log.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@lines" (← arrLit [])
  ivarSet "@last" .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Log.«initialize_eq» (call : Callee) : denote call Observable.Log.«initialize».body = Log.«initialize» call := by
  simp only [Observable.Log.«initialize», Log.«initialize», denote_unfold] <;> rfl

/-- `class Log` の `def update(stock, value)` を翻訳した Lean のコード。 -/
def Log.«update» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@last" (← var "stock")
  dispatch call (← ivar "@lines") "<<" [← interp [← strLit "price ", ← var "value"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Log.«update_eq» (call : Callee) : denote call Observable.Log.«update».body = Log.«update» call := by
  simp only [Observable.Log.«update», Log.«update», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Log` の `def lines()` を翻訳した Lean のコード。 -/
def Log.«lines» (call : Callee) : RubyM Value := do
  ivar "@lines"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Log.«lines_eq» (call : Callee) : denote call Observable.Log.«lines».body = Log.«lines» call := by
  simp only [Observable.Log.«lines», Log.«lines», denote_unfold] <;> rfl

end SpinelSem.FromRuby.Observable.Code
