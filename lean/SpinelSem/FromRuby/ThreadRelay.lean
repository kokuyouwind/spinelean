-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/thread_relay.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ThreadRelay

open SpinelSem

/-- `class Thread` の `def __sr_library()` -/
def Thread.«__sr_library» : MethodDef where
  name := "__sr_library"
  params := []
  body := .nil

/-- `class Thread` の `def initialize(step, state)` -/
def Thread.«initialize» : MethodDef where
  name := "initialize"
  params := ["step", "state"]
  body := (.seq (.ivarSet "@state" (.int 1)) (.seq (.ivarSet "@value" .nil) (.seq (.ivarSet "@error" .nil) (.seq (.ivarSet "@locals" (.hash [.nil])) (.seq (.ivarSet "@variables" (.hash [.nil])) (.seq (.ivarSet "@name" .nil) (.seq (.ivarSet "@priority" (.int 0)) (.seq (.ivarSet "@report" (.send (.const "$__sr_report") "[]" [(.int 0)])) (.ite (.binop .eq (.var "state") (.int 4)) (.seq (.ivarSet "@state" (.int 4)) (.seq (.ivarSet "@step" (.var "step")) (.seq (.send (.const "$__sr_live") "[]=" [(.int 0), (.binop .add (.send (.const "$__sr_live") "[]" [(.int 0)]) (.int 1))]) (.send (.send (.const "$__sr_late") "[]" [(.int 0)]) "<<" [.self])))) (.send .self "__sr_run" [(.var "step"), (.var "state")]))))))))))

/-- `class Thread` の `def __sr_run(step, state)` -/
def Thread.«__sr_run» : MethodDef where
  name := "__sr_run"
  params := ["step", "state"]
  body := (.seq (.assign "before" (.send (.const "$__sr_thread") "[]" [(.int 0)])) (.seq (.send (.const "$__sr_thread") "[]=" [(.int 0), .self]) (.seq (.assign "apart" (.send (.const "$__sr_apart") "[]" [(.int 0)])) (.seq (.ite (.binop .eq (.var "state") (.int 2)) (.send (.const "$__sr_apart") "[]=" [(.int 0), (.bool true)]) .nil) (.seq (.ensure (.rescue (.ivarSet "@value" (.send (.var "step") "call" [])) [{ classes := ["Exception"], var := some (.var "e") }] [(.ivarSet "@error" (.var "e"))]) (.seq (.send (.const "$__sr_thread") "[]=" [(.int 0), (.var "before")]) (.send (.const "$__sr_apart") "[]=" [(.int 0), (.var "apart")]))) (.seq (.ivarSet "@state" (.var "state")) (.ite (.binop .eq (.var "state") (.int 2)) (.send (.const "$__sr_live") "[]=" [(.int 0), (.binop .add (.send (.const "$__sr_live") "[]" [(.int 0)]) (.int 1))]) .nil)))))))

/-- `class Thread` の `def __sr_start()` -/
def Thread.«__sr_start» : MethodDef where
  name := "__sr_start"
  params := []
  body := (.ite (.binop .eq (.ivar "@state") (.int 4)) (.seq (.ivarSet "@state" (.int 1)) (.seq (.send (.const "$__sr_live") "[]=" [(.int 0), (.binop .sub (.send (.const "$__sr_live") "[]" [(.int 0)]) (.int 1))]) (.send .self "__sr_run" [(.ivar "@step"), (.int 2)]))) .nil)

/-- `class Thread` の `def join(limit = nil)` -/
def Thread.«join» : MethodDef where
  name := "join"
  params := ["limit"]
  body := (.seq (.ite (.isA (.var "limit") "NilClass") (.send .self "__sr_start" []) .nil) (.seq (.ite (.binop .lt (.ivar "@state") (.int 2)) (.send .nil "%oom:Thread#join of a Thread that has not ended" []) .nil) (.seq (.ite (.binop .eq (.ivar "@state") (.int 2)) (.seq (.ite (.isA (.var "limit") "NilClass") .nil (.send .nil "%oom:Thread#join with a time limit" [])) (.seq (.ite (.send (.const "$__sr_apart") "[]" [(.int 0)]) (.send .nil "%oom:Thread#join in a Thread that runs side by side" []) .nil) (.seq (.ivarSet "@state" (.int 3)) (.send (.const "$__sr_live") "[]=" [(.int 0), (.binop .sub (.send (.const "$__sr_live") "[]" [(.int 0)]) (.int 1))])))) .nil) (.seq (.ite (.ivar "@error") (.raiseV (.ivar "@error")) .nil) .self))))
  defaults := [.nil]

/-- `class Thread` の `def value()` -/
def Thread.«value» : MethodDef where
  name := "value"
  params := []
  body := (.seq (.send .self "join" []) (.seq (.ite (.binop .eq (.ivar "@value") (.sym "__sr_queue")) (.send .nil "%oom:a Queue as the value of a Thread" []) .nil) (.ivar "@value")))

/-- `class Thread` の `def inspect()` -/
def Thread.«inspect» : MethodDef where
  name := "inspect"
  params := []
  body := (.send .nil "%oom:a Thread shown as a String" [])

/-- `class Thread` の `def self.current()` -/
def Thread.«self.current» : MethodDef where
  name := "current"
  params := []
  body := (.send (.const "$__sr_thread") "[]" [(.int 0)])

/-- `class Thread` の `def self.main()` -/
def Thread.«self.main» : MethodDef where
  name := "main"
  params := []
  body := (.send (.const "$__sr_main") "[]" [(.int 0)])

/-- `class Thread` の `def self.pass()` -/
def Thread.«self.pass» : MethodDef where
  name := "pass"
  params := []
  body := .nil

/-- `class Thread` -/
def «Thread» : ClassDef where
  name := "Thread"
  members := [.defn Thread.«__sr_library», .defn Thread.«initialize», .defn Thread.«__sr_run», .defn Thread.«__sr_start», .defn Thread.«join», .defn Thread.«value», .defn Thread.«inspect»]
  smethods := [Thread.«self.current», Thread.«self.main», Thread.«self.pass»]

/-- `def __sr_still(v)` -/
def «__sr_still» : MethodDef where
  name := "__sr_still"
  params := ["v"]
  body := (.seq (.ite (.andOp (.binop .gt (.send (.const "$__sr_live") "[]" [(.int 0)]) (.int 0)) (.notOp (.send (.const "$__sr_apart") "[]" [(.int 0)]))) (.send .nil "%oom:a value that a running Thread may read is changed" []) .nil) (.var "v"))

/-- `def __sr_take(q)` -/
def «__sr_take» : MethodDef where
  name := "__sr_take"
  params := ["q"]
  body := (.seq (.whileLoop (.andOp (.send (.var "q") "empty?" []) (.notOp (.send (.var "q") "closed?" []))) (.seq (.assign "t" (.send (.send (.const "$__sr_late") "[]" [(.int 0)]) "shift" [])) (.seq (.ite (.isA (.var "t") "NilClass") (.send .nil "%oom:Queue#pop that waits for a Thread that cannot go on" []) .nil) (.send (.var "t") "__sr_start" [])))) (.send (.var "q") "pop" []))

/-- `def relay(a, b)` -/
def «relay» : MethodDef where
  name := "relay"
  params := ["a", "b"]
  body := (.seq (.call "__sr_still" [(.cassign "source" (.new "Thread::Queue" []))]) (.seq (.call "__sr_still" [(.cassign "sink" (.new "Thread::Queue" []))]) (.seq (.call "__sr_still" [(.cassign "out" (.arr []))]) (.seq (.assign "middle" (.new "Thread" [(.procLit false [] ["source", "sink"] (.seq (.whileLoop (.assign "x" (.call "__sr_take" [(.cvar "source")])) (.send (.cvar "sink") "<<" [(.arr [(.var "x"), (.sym "seen")])])) (.seq (.send (.cvar "sink") "close" []) (.sym "__sr_queue")))), (.int 4)])) (.seq (.assign "last" (.new "Thread" [(.procLit false [] ["sink", "out"] (.seq (.whileLoop (.assign "y" (.call "__sr_take" [(.cvar "sink")])) (.send (.cvar "out") "<<" [(.send (.var "y") "[]" [(.int 0)])])) (.sym "done"))), (.int 4)])) (.seq (.send (.send (.cvar "source") "<<" [(.var "a")]) "<<" [(.var "b")]) (.seq (.send (.cvar "source") "close" []) (.seq (.send (.var "middle") "join" []) (.seq (.assign "done" (.send (.var "last") "value" [])) (.seq (.call "__sr_still" [(.send (.call "__sr_still" [(.cvar "out")]) "<<" [(.var "done")])]) (.call "__sr_still" [(.cvar "out")])))))))))))

/-- `tests/programs/thread_relay.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Thread»,
  .expr (.seq (.constSet "$__sr_report" (.arr [.nil])) (.seq (.constSet "$__sr_live" (.arr [.nil])) (.seq (.constSet "$__sr_late" (.arr [.nil])) (.seq (.constSet "$__sr_thread" (.arr [.nil])) (.seq (.constSet "$__sr_apart" (.arr [.nil])) (.seq (.constSet "$__sr_main" (.arr [.nil])) (.send (.const "$__sr_live") "[]=" [(.int 0), (.int 0)]))))))),
  .expr (.send (.const "$__sr_apart") "[]=" [(.int 0), (.bool false)]),
  .expr (.send (.const "$__sr_late") "[]=" [(.int 0), (.arr [])]),
  .expr (.send (.const "$__sr_report") "[]=" [(.int 0), (.bool true)]),
  .expr (.send (.const "$__sr_thread") "[]=" [(.int 0), .nil]),
  .expr (.send (.const "$__sr_main") "[]=" [(.int 0), (.new "Thread" [(.procLit false [] [] .nil), (.int 0)])]),
  .expr (.send (.const "$__sr_thread") "[]=" [(.int 0), (.send (.const "$__sr_main") "[]" [(.int 0)])]),
  .defn «__sr_still»,
  .defn «__sr_take»,
  .defn «relay»,
  .expr (.pOut [(.call "relay" [(.int 1), (.int 2)])]),
  .expr (.pOut [(.call "relay" [(.send .nil "%conv" [(.str "%str_lit"), (.str "a")]), (.float 25 (-1))])])]

end SpinelSem.FromRuby.ThreadRelay

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ThreadRelay.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Thread` の `def __sr_library()` を翻訳した Lean のコード。 -/
def Thread.«__sr_library» (call : Callee) : RubyM Value := do
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Thread.«__sr_library_eq» (call : Callee) : denote call ThreadRelay.Thread.«__sr_library».body = Thread.«__sr_library» call := by
  simp only [ThreadRelay.Thread.«__sr_library», Thread.«__sr_library», denote_unfold] <;> rfl

/-- `class Thread` の `def initialize(step, state)` を翻訳した Lean のコード。 -/
def Thread.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@state" (← lit 1)
  let _ ← ivarSet "@value" .nil
  let _ ← ivarSet "@error" .nil
  let _ ← ivarSet "@locals" (← hashLit [.nil])
  let _ ← ivarSet "@variables" (← hashLit [.nil])
  let _ ← ivarSet "@name" .nil
  let _ ← ivarSet "@priority" (← lit 0)
  let _ ← ivarSet "@report" (← dispatch call (← constM "$__sr_report") "[]" [← lit 0])
  if (← binop .eq (← var "state") (← lit 4)).truthy then
    let _ ← ivarSet "@state" (← lit 4)
    let _ ← ivarSet "@step" (← var "step")
    let _ ← dispatch call (← constM "$__sr_live") "[]=" [← lit 0, ← binop .add (← dispatch call (← constM "$__sr_live") "[]" [← lit 0]) (← lit 1)]
    dispatch call (← dispatch call (← constM "$__sr_late") "[]" [← lit 0]) "<<" [← selfVal]
  else
    dispatch call (← selfVal) "__sr_run" [← var "step", ← var "state"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Thread.«initialize_eq» (call : Callee) : denote call ThreadRelay.Thread.«initialize».body = Thread.«initialize» call := by
  simp only [ThreadRelay.Thread.«initialize», Thread.«initialize», denote_unfold] <;> rfl

/-- `class Thread` の `def __sr_run(step, state)` を翻訳した Lean のコード。 -/
def Thread.«__sr_run» (call : Callee) : RubyM Value := do
  let _ ← assign "before" (← dispatch call (← constM "$__sr_thread") "[]" [← lit 0])
  let _ ← dispatch call (← constM "$__sr_thread") "[]=" [← lit 0, ← selfVal]
  let _ ← assign "apart" (← dispatch call (← constM "$__sr_apart") "[]" [← lit 0])
  let _ ← if (← binop .eq (← var "state") (← lit 2)).truthy then (do
      dispatch call (← constM "$__sr_apart") "[]=" [← lit 0, (.bool true)]
    ) else (do
      pure .nil
    )
  let _ ← ensureM (do
    rescueM (do
      ivarSet "@value" (← dispatch call (← var "step") "call" [])
    ) [{ classes := ["Exception"], var := some (.var "e") }] [
      (do
        ivarSet "@error" (← var "e")
      )]
  ) (do
    let _ ← dispatch call (← constM "$__sr_thread") "[]=" [← lit 0, ← var "before"]
    dispatch call (← constM "$__sr_apart") "[]=" [← lit 0, ← var "apart"]
  )
  let _ ← ivarSet "@state" (← var "state")
  if (← binop .eq (← var "state") (← lit 2)).truthy then
    dispatch call (← constM "$__sr_live") "[]=" [← lit 0, ← binop .add (← dispatch call (← constM "$__sr_live") "[]" [← lit 0]) (← lit 1)]
  else
    pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Thread.«__sr_run_eq» (call : Callee) : denote call ThreadRelay.Thread.«__sr_run».body = Thread.«__sr_run» call := by
  simp only [ThreadRelay.Thread.«__sr_run», Thread.«__sr_run», denote_unfold] <;> rfl

/-- `class Thread` の `def __sr_start()` を翻訳した Lean のコード。 -/
def Thread.«__sr_start» (call : Callee) : RubyM Value := do
  if (← binop .eq (← ivar "@state") (← lit 4)).truthy then
    let _ ← ivarSet "@state" (← lit 1)
    let _ ← dispatch call (← constM "$__sr_live") "[]=" [← lit 0, ← binop .sub (← dispatch call (← constM "$__sr_live") "[]" [← lit 0]) (← lit 1)]
    dispatch call (← selfVal) "__sr_run" [← ivar "@step", ← lit 2]
  else
    pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Thread.«__sr_start_eq» (call : Callee) : denote call ThreadRelay.Thread.«__sr_start».body = Thread.«__sr_start» call := by
  simp only [ThreadRelay.Thread.«__sr_start», Thread.«__sr_start», denote_unfold] <;> rfl

/-- `class Thread` の `def join(limit = nil)` を翻訳した Lean のコード。 -/
def Thread.«join» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "NilClass" (← var "limit")).truthy then (do
      dispatch call (← selfVal) "__sr_start" []
    ) else (do
      pure .nil
    )
  let _ ← if (← binop .lt (← ivar "@state") (← lit 2)).truthy then (do
      dispatch call .nil "%oom:Thread#join of a Thread that has not ended" []
    ) else (do
      pure .nil
    )
  let _ ← if (← binop .eq (← ivar "@state") (← lit 2)).truthy then (do
      let _ ← if (← isAM "NilClass" (← var "limit")).truthy then (do
          pure .nil
        ) else (do
          dispatch call .nil "%oom:Thread#join with a time limit" []
        )
      let _ ← if (← dispatch call (← constM "$__sr_apart") "[]" [← lit 0]).truthy then (do
          dispatch call .nil "%oom:Thread#join in a Thread that runs side by side" []
        ) else (do
          pure .nil
        )
      let _ ← ivarSet "@state" (← lit 3)
      dispatch call (← constM "$__sr_live") "[]=" [← lit 0, ← binop .sub (← dispatch call (← constM "$__sr_live") "[]" [← lit 0]) (← lit 1)]
    ) else (do
      pure .nil
    )
  let _ ← if (← ivar "@error").truthy then (do
      raiseVM (← ivar "@error")
    ) else (do
      pure .nil
    )
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Thread.«join_eq» (call : Callee) : denote call ThreadRelay.Thread.«join».body = Thread.«join» call := by
  simp only [ThreadRelay.Thread.«join», Thread.«join», denote_unfold] <;> rfl

/-- `class Thread` の `def value()` を翻訳した Lean のコード。 -/
def Thread.«value» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← selfVal) "join" []
  let _ ← if (← binop .eq (← ivar "@value") (← symLit "__sr_queue")).truthy then (do
      dispatch call .nil "%oom:a Queue as the value of a Thread" []
    ) else (do
      pure .nil
    )
  ivar "@value"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Thread.«value_eq» (call : Callee) : denote call ThreadRelay.Thread.«value».body = Thread.«value» call := by
  simp only [ThreadRelay.Thread.«value», Thread.«value», denote_unfold] <;> rfl

/-- `class Thread` の `def inspect()` を翻訳した Lean のコード。 -/
def Thread.«inspect» (call : Callee) : RubyM Value := do
  dispatch call .nil "%oom:a Thread shown as a String" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Thread.«inspect_eq» (call : Callee) : denote call ThreadRelay.Thread.«inspect».body = Thread.«inspect» call := by
  simp only [ThreadRelay.Thread.«inspect», Thread.«inspect», denote_unfold] <;> rfl

/-- `class Thread` の `def self.current()` を翻訳した Lean のコード。 -/
def Thread.«self.current» (call : Callee) : RubyM Value := do
  dispatch call (← constM "$__sr_thread") "[]" [← lit 0]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Thread.«self.current_eq» (call : Callee) : denote call ThreadRelay.Thread.«self.current».body = Thread.«self.current» call := by
  simp only [ThreadRelay.Thread.«self.current», Thread.«self.current», denote_unfold] <;> rfl

/-- `class Thread` の `def self.main()` を翻訳した Lean のコード。 -/
def Thread.«self.main» (call : Callee) : RubyM Value := do
  dispatch call (← constM "$__sr_main") "[]" [← lit 0]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Thread.«self.main_eq» (call : Callee) : denote call ThreadRelay.Thread.«self.main».body = Thread.«self.main» call := by
  simp only [ThreadRelay.Thread.«self.main», Thread.«self.main», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Thread` の `def self.pass()` を翻訳した Lean のコード。 -/
def Thread.«self.pass» (call : Callee) : RubyM Value := do
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Thread.«self.pass_eq» (call : Callee) : denote call ThreadRelay.Thread.«self.pass».body = Thread.«self.pass» call := by
  simp only [ThreadRelay.Thread.«self.pass», Thread.«self.pass», denote_unfold] <;> rfl

/-- `def __sr_still(v)` を翻訳した Lean のコード（引数はローカル変数 `v`）。 -/
def «__sr_still» (call : Callee) : RubyM Value := do
  let _ ← if (← andM (do binop .gt (← dispatch call (← constM "$__sr_live") "[]" [← lit 0]) (← lit 0)) (do notM (← dispatch call (← constM "$__sr_apart") "[]" [← lit 0]))).truthy then (do
      dispatch call .nil "%oom:a value that a running Thread may read is changed" []
    ) else (do
      pure .nil
    )
  var "v"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_still_eq» (call : Callee) : denote call ThreadRelay.«__sr_still».body = «__sr_still» call := by
  simp only [ThreadRelay.«__sr_still», «__sr_still», denote_unfold] <;> rfl

/-- `def __sr_take(q)` を翻訳した Lean のコード（引数はローカル変数 `q`）。 -/
def «__sr_take» (call : Callee) : RubyM Value := do
  let _ ← whileM (do andM (do dispatch call (← var "q") "empty?" []) (do notM (← dispatch call (← var "q") "closed?" []))) (do
    let _ ← assign "t" (← dispatch call (← dispatch call (← constM "$__sr_late") "[]" [← lit 0]) "shift" [])
    let _ ← if (← isAM "NilClass" (← var "t")).truthy then (do
        dispatch call .nil "%oom:Queue#pop that waits for a Thread that cannot go on" []
      ) else (do
        pure .nil
      )
    dispatch call (← var "t") "__sr_start" []
  )
  dispatch call (← var "q") "pop" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_take_eq» (call : Callee) : denote call ThreadRelay.«__sr_take».body = «__sr_take» call := by
  simp only [ThreadRelay.«__sr_take», «__sr_take», denote_unfold] <;> rfl

/-- `def relay(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «relay» (call : Callee) : RubyM Value := do
  let _ ← call "__sr_still" [← cassign "source" (← newObj call "Thread::Queue" [])]
  let _ ← call "__sr_still" [← cassign "sink" (← newObj call "Thread::Queue" [])]
  let _ ← call "__sr_still" [← cassign "out" (← arrLit [])]
  let _ ← assign "middle" (← newObj call "Thread" [← procM false [] ["source", "sink"] (.seq (.whileLoop (.assign "x" (.call "__sr_take" [(.cvar "source")])) (.send (.cvar "sink") "<<" [(.arr [(.var "x"), (.sym "seen")])])) (.seq (.send (.cvar "sink") "close" []) (.sym "__sr_queue"))), ← lit 4])
  let _ ← assign "last" (← newObj call "Thread" [← procM false [] ["sink", "out"] (.seq (.whileLoop (.assign "y" (.call "__sr_take" [(.cvar "sink")])) (.send (.cvar "out") "<<" [(.send (.var "y") "[]" [(.int 0)])])) (.sym "done")), ← lit 4])
  let _ ← dispatch call (← dispatch call (← cvar "source") "<<" [← var "a"]) "<<" [← var "b"]
  let _ ← dispatch call (← cvar "source") "close" []
  let _ ← dispatch call (← var "middle") "join" []
  let _ ← assign "done" (← dispatch call (← var "last") "value" [])
  let _ ← call "__sr_still" [← dispatch call (← call "__sr_still" [← cvar "out"]) "<<" [← var "done"]]
  call "__sr_still" [← cvar "out"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «relay_eq» (call : Callee) : denote call ThreadRelay.«relay».body = «relay» call := by
  simp only [ThreadRelay.«relay», «relay», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ThreadRelay.Code
