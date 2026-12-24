-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/thread_gather.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ThreadGather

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
  body := (.seq (.ivarSet "@state" (.int 1)) (.seq (.ivarSet "@value" .nil) (.seq (.ivarSet "@error" .nil) (.seq (.ivarSet "@locals" (.hash [.nil])) (.seq (.ivarSet "@variables" (.hash [.nil])) (.seq (.ivarSet "@name" .nil) (.seq (.ivarSet "@priority" (.int 0)) (.seq (.ivarSet "@report" (.send (.const "$__sr_report") "[]" [(.int 0)])) (.seq (.assign "before" (.send (.const "$__sr_thread") "[]" [(.int 0)])) (.seq (.send (.const "$__sr_thread") "[]=" [(.int 0), .self]) (.seq (.assign "apart" (.send (.const "$__sr_apart") "[]" [(.int 0)])) (.seq (.ite (.binop .eq (.var "state") (.int 2)) (.send (.const "$__sr_apart") "[]=" [(.int 0), (.bool true)]) .nil) (.seq (.ensure (.rescue (.ivarSet "@value" (.send (.var "step") "call" [])) [{ classes := ["Exception"], var := some (.var "e") }] [(.ivarSet "@error" (.var "e"))]) (.seq (.send (.const "$__sr_thread") "[]=" [(.int 0), (.var "before")]) (.send (.const "$__sr_apart") "[]=" [(.int 0), (.var "apart")]))) (.seq (.ivarSet "@state" (.var "state")) (.ite (.binop .eq (.var "state") (.int 2)) (.send (.const "$__sr_live") "[]=" [(.int 0), (.binop .add (.send (.const "$__sr_live") "[]" [(.int 0)]) (.int 1))]) .nil)))))))))))))))

/-- `class Thread` の `def join(limit = nil)` -/
def Thread.«join» : MethodDef where
  name := "join"
  params := ["limit"]
  body := (.seq (.ite (.binop .lt (.ivar "@state") (.int 2)) (.send .nil "%oom:Thread#join of a Thread that has not ended" []) .nil) (.seq (.ite (.binop .eq (.ivar "@state") (.int 2)) (.seq (.ite (.isA (.var "limit") "NilClass") .nil (.send .nil "%oom:Thread#join with a time limit" [])) (.seq (.ite (.send (.const "$__sr_apart") "[]" [(.int 0)]) (.send .nil "%oom:Thread#join in a Thread that runs side by side" []) .nil) (.seq (.ivarSet "@state" (.int 3)) (.send (.const "$__sr_live") "[]=" [(.int 0), (.binop .sub (.send (.const "$__sr_live") "[]" [(.int 0)]) (.int 1))])))) .nil) (.seq (.ite (.ivar "@error") (.raiseV (.ivar "@error")) .nil) .self)))
  defaults := [.nil]

/-- `class Thread` の `def value()` -/
def Thread.«value» : MethodDef where
  name := "value"
  params := []
  body := (.seq (.send .self "join" []) (.ivar "@value"))

/-- `class Thread` の `def report_on_exception=(v)` -/
def Thread.«report_on_exception=» : MethodDef where
  name := "report_on_exception="
  params := ["v"]
  body := (.ivarSet "@report" (.ite (.var "v") (.bool true) (.bool false)))

/-- `class Thread` の `def __sr_key(k)` -/
def Thread.«__sr_key» : MethodDef where
  name := "__sr_key"
  params := ["k"]
  body := (.seq (.ite (.orOp (.isA (.var "k") "Symbol") (.isA (.var "k") "String")) (.ret (.send (.var "k") "to_sym" [])) .nil) (.raiseC "TypeError" (.binop .add (.send (.var "k") "inspect" []) (.str " is not a symbol nor a string"))))

/-- `class Thread` の `def __sr_local_aref(k)` -/
def Thread.«__sr_local_aref» : MethodDef where
  name := "__sr_local_aref"
  params := ["k"]
  body := (.send (.ivar "@locals") "[]" [(.send .self "__sr_key" [(.var "k")])])

/-- `class Thread` の `def __sr_local_aset(k, v)` -/
def Thread.«__sr_local_aset» : MethodDef where
  name := "__sr_local_aset"
  params := ["k", "v"]
  body := (.seq (.assign "k" (.send .self "__sr_key" [(.var "k")])) (.seq (.ite (.isA (.var "v") "NilClass") (.send (.ivar "@locals") "delete" [(.var "k")]) (.send (.ivar "@locals") "[]=" [(.var "k"), (.var "v")])) (.var "v")))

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

/-- `class Thread` の `def self.report_on_exception()` -/
def Thread.«self.report_on_exception» : MethodDef where
  name := "report_on_exception"
  params := []
  body := (.send (.const "$__sr_report") "[]" [(.int 0)])

/-- `class Thread` の `def self.__sr_report_on_exception(v)` -/
def Thread.«self.__sr_report_on_exception» : MethodDef where
  name := "__sr_report_on_exception"
  params := ["v"]
  body := (.seq (.send (.const "$__sr_report") "[]=" [(.int 0), (.ite (.var "v") (.bool true) (.bool false))]) (.var "v"))

/-- `class Thread` -/
def «Thread» : ClassDef where
  name := "Thread"
  members := [.defn Thread.«__sr_library», .defn Thread.«initialize», .defn Thread.«join», .defn Thread.«value», .defn Thread.«report_on_exception=», .defn Thread.«__sr_key», .defn Thread.«__sr_local_aref», .defn Thread.«__sr_local_aset», .defn Thread.«inspect»]
  smethods := [Thread.«self.current», Thread.«self.main», Thread.«self.pass», Thread.«self.report_on_exception», Thread.«self.__sr_report_on_exception»]

/-- `def __sr_still(v)` -/
def «__sr_still» : MethodDef where
  name := "__sr_still"
  params := ["v"]
  body := (.seq (.ite (.andOp (.binop .gt (.send (.const "$__sr_live") "[]" [(.int 0)]) (.int 0)) (.notOp (.send (.const "$__sr_apart") "[]" [(.int 0)]))) (.send .nil "%oom:a value that a running Thread may read is changed" []) .nil) (.var "v"))

/-- `def __sr_thread_aref(r, k)` -/
def «__sr_thread_aref» : MethodDef where
  name := "__sr_thread_aref"
  params := ["r", "k"]
  body := (.ite (.isA (.var "r") "Thread") (.send (.var "r") "__sr_local_aref" [(.var "k")]) (.send (.var "r") "[]" [(.var "k")]))

/-- `def __sr_thread_aset(r, k, v)` -/
def «__sr_thread_aset» : MethodDef where
  name := "__sr_thread_aset"
  params := ["r", "k", "v"]
  body := (.seq (.ite (.isA (.var "r") "Thread") (.send (.var "r") "__sr_local_aset" [(.var "k"), (.var "v")]) (.send (.var "r") "[]=" [(.var "k"), (.var "v")])) (.var "v"))

/-- `def gather(a, b)` -/
def «gather» : MethodDef where
  name := "gather"
  params := ["a", "b"]
  body := (.seq (.assign "log" (.arr [])) (.seq (.assign "t" (.seq (.cassign "__sr_1" (.var "a")) (.new "Thread" [(.procLit false [] ["__sr_1"] (.send (.procLit false ["x"] [] (.arr [(.var "x"), (.sym "first")])) "call" [(.cvar "__sr_1")])), (.int 2)]))) (.seq (.assign "u" (.new "Thread" [(.procLit false [] [] (.raiseC "ArgumentError" (.str "late"))), (.int 2)])) (.seq (.assign "v" (.seq (.cassign "__sr_2" (.var "b")) (.new "Thread" [(.procLit false [] ["__sr_2"] (.send (.procLit false ["y"] [] (.var "y")) "call" [(.cvar "__sr_2")])), (.int 2)]))) (.seq (.call "__sr_still" [(.send (.var "log") "<<" [(.sym "started")])]) (.seq (.rescue (.send (.var "u") "value" []) [{ classes := ["ArgumentError"], var := some (.var "e") }] [(.call "__sr_still" [(.send (.var "log") "<<" [(.send (.var "e") "message" [])])])]) (.seq (.call "__sr_still" [(.send (.var "log") "<<" [(.send (.var "v") "value" [])])]) (.seq (.call "__sr_still" [(.send (.var "log") "<<" [(.call "__sr_thread_aref" [(.send (.var "t") "value" []), (.int 0)])])]) (.var "log")))))))))

/-- `tests/programs/thread_gather.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Thread»,
  .expr (.seq (.constSet "$__sr_report" (.arr [.nil])) (.seq (.constSet "$__sr_thread" (.arr [.nil])) (.seq (.constSet "$__sr_apart" (.arr [.nil])) (.seq (.constSet "$__sr_live" (.arr [.nil])) (.seq (.constSet "$__sr_main" (.arr [.nil])) (.send (.const "$__sr_live") "[]=" [(.int 0), (.int 0)])))))),
  .expr (.send (.const "$__sr_apart") "[]=" [(.int 0), (.bool false)]),
  .expr (.send (.const "$__sr_report") "[]=" [(.int 0), (.bool true)]),
  .expr (.send (.const "$__sr_thread") "[]=" [(.int 0), .nil]),
  .expr (.send (.const "$__sr_main") "[]=" [(.int 0), (.new "Thread" [(.procLit false [] [] .nil), (.int 0)])]),
  .expr (.send (.const "$__sr_thread") "[]=" [(.int 0), (.send (.const "$__sr_main") "[]" [(.int 0)])]),
  .defn «__sr_still»,
  .defn «__sr_thread_aref»,
  .defn «__sr_thread_aset»,
  .defn «gather»,
  .expr (.call "Thread.__sr_report_on_exception" [(.bool false)]),
  .expr (.pOut [(.call "gather" [(.int 1), (.int 2)])]),
  .expr (.pOut [(.call "gather" [(.str "a"), .nil])])]

end SpinelSem.FromRuby.ThreadGather

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ThreadGather.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Thread` の `def __sr_library()` を翻訳した Lean のコード。 -/
def Thread.«__sr_library» (call : Callee) : RubyM Value := do
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Thread.«__sr_library_eq» (call : Callee) : denote call ThreadGather.Thread.«__sr_library».body = Thread.«__sr_library» call := by
  simp only [ThreadGather.Thread.«__sr_library», Thread.«__sr_library», denote_unfold] <;> rfl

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
theorem Thread.«initialize_eq» (call : Callee) : denote call ThreadGather.Thread.«initialize».body = Thread.«initialize» call := by
  simp only [ThreadGather.Thread.«initialize», Thread.«initialize», denote_unfold] <;> rfl

/-- `class Thread` の `def join(limit = nil)` を翻訳した Lean のコード。 -/
def Thread.«join» (call : Callee) : RubyM Value := do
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
theorem Thread.«join_eq» (call : Callee) : denote call ThreadGather.Thread.«join».body = Thread.«join» call := by
  simp only [ThreadGather.Thread.«join», Thread.«join», denote_unfold] <;> rfl

/-- `class Thread` の `def value()` を翻訳した Lean のコード。 -/
def Thread.«value» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← selfVal) "join" []
  ivar "@value"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Thread.«value_eq» (call : Callee) : denote call ThreadGather.Thread.«value».body = Thread.«value» call := by
  simp only [ThreadGather.Thread.«value», Thread.«value», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Thread` の `def report_on_exception=(v)` を翻訳した Lean のコード。 -/
def Thread.«report_on_exception=» (call : Callee) : RubyM Value := do
  ivarSet "@report" (← (if (← var "v").truthy then (do pure (.bool true)) else (do pure (.bool false))))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Thread.«report_on_exception=_eq» (call : Callee) : denote call ThreadGather.Thread.«report_on_exception=».body = Thread.«report_on_exception=» call := by
  simp only [ThreadGather.Thread.«report_on_exception=», Thread.«report_on_exception=», denote_unfold] <;> rfl

/-- `class Thread` の `def __sr_key(k)` を翻訳した Lean のコード。 -/
def Thread.«__sr_key» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do isAM "Symbol" (← var "k")) (do isAM "String" (← var "k"))).truthy then (do
      returnM (← dispatch call (← var "k") "to_sym" [])
    ) else (do
      pure .nil
    )
  raiseCM "TypeError" (← binop .add (← dispatch call (← var "k") "inspect" []) (← strLit " is not a symbol nor a string"))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Thread.«__sr_key_eq» (call : Callee) : denote call ThreadGather.Thread.«__sr_key».body = Thread.«__sr_key» call := by
  simp only [ThreadGather.Thread.«__sr_key», Thread.«__sr_key», denote_unfold] <;> rfl

/-- `class Thread` の `def __sr_local_aref(k)` を翻訳した Lean のコード。 -/
def Thread.«__sr_local_aref» (call : Callee) : RubyM Value := do
  dispatch call (← ivar "@locals") "[]" [← dispatch call (← selfVal) "__sr_key" [← var "k"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Thread.«__sr_local_aref_eq» (call : Callee) : denote call ThreadGather.Thread.«__sr_local_aref».body = Thread.«__sr_local_aref» call := by
  simp only [ThreadGather.Thread.«__sr_local_aref», Thread.«__sr_local_aref», denote_unfold] <;> rfl

/-- `class Thread` の `def __sr_local_aset(k, v)` を翻訳した Lean のコード。 -/
def Thread.«__sr_local_aset» (call : Callee) : RubyM Value := do
  let _ ← assign "k" (← dispatch call (← selfVal) "__sr_key" [← var "k"])
  let _ ← if (← isAM "NilClass" (← var "v")).truthy then (do
      dispatch call (← ivar "@locals") "delete" [← var "k"]
    ) else (do
      dispatch call (← ivar "@locals") "[]=" [← var "k", ← var "v"]
    )
  var "v"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Thread.«__sr_local_aset_eq» (call : Callee) : denote call ThreadGather.Thread.«__sr_local_aset».body = Thread.«__sr_local_aset» call := by
  simp only [ThreadGather.Thread.«__sr_local_aset», Thread.«__sr_local_aset», denote_unfold] <;> rfl

/-- `class Thread` の `def inspect()` を翻訳した Lean のコード。 -/
def Thread.«inspect» (call : Callee) : RubyM Value := do
  dispatch call .nil "%oom:a Thread shown as a String" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Thread.«inspect_eq» (call : Callee) : denote call ThreadGather.Thread.«inspect».body = Thread.«inspect» call := by
  simp only [ThreadGather.Thread.«inspect», Thread.«inspect», denote_unfold] <;> rfl

/-- `class Thread` の `def self.current()` を翻訳した Lean のコード。 -/
def Thread.«self.current» (call : Callee) : RubyM Value := do
  dispatch call (← constM "$__sr_thread") "[]" [← lit 0]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Thread.«self.current_eq» (call : Callee) : denote call ThreadGather.Thread.«self.current».body = Thread.«self.current» call := by
  simp only [ThreadGather.Thread.«self.current», Thread.«self.current», denote_unfold] <;> rfl

/-- `class Thread` の `def self.main()` を翻訳した Lean のコード。 -/
def Thread.«self.main» (call : Callee) : RubyM Value := do
  dispatch call (← constM "$__sr_main") "[]" [← lit 0]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Thread.«self.main_eq» (call : Callee) : denote call ThreadGather.Thread.«self.main».body = Thread.«self.main» call := by
  simp only [ThreadGather.Thread.«self.main», Thread.«self.main», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Thread` の `def self.pass()` を翻訳した Lean のコード。 -/
def Thread.«self.pass» (call : Callee) : RubyM Value := do
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Thread.«self.pass_eq» (call : Callee) : denote call ThreadGather.Thread.«self.pass».body = Thread.«self.pass» call := by
  simp only [ThreadGather.Thread.«self.pass», Thread.«self.pass», denote_unfold] <;> rfl

/-- `class Thread` の `def self.report_on_exception()` を翻訳した Lean のコード。 -/
def Thread.«self.report_on_exception» (call : Callee) : RubyM Value := do
  dispatch call (← constM "$__sr_report") "[]" [← lit 0]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Thread.«self.report_on_exception_eq» (call : Callee) : denote call ThreadGather.Thread.«self.report_on_exception».body = Thread.«self.report_on_exception» call := by
  simp only [ThreadGather.Thread.«self.report_on_exception», Thread.«self.report_on_exception», denote_unfold] <;> rfl

/-- `class Thread` の `def self.__sr_report_on_exception(v)` を翻訳した Lean のコード。 -/
def Thread.«self.__sr_report_on_exception» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← constM "$__sr_report") "[]=" [← lit 0, ← (if (← var "v").truthy then (do pure (.bool true)) else (do pure (.bool false)))]
  var "v"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Thread.«self.__sr_report_on_exception_eq» (call : Callee) : denote call ThreadGather.Thread.«self.__sr_report_on_exception».body = Thread.«self.__sr_report_on_exception» call := by
  simp only [ThreadGather.Thread.«self.__sr_report_on_exception», Thread.«self.__sr_report_on_exception», denote_unfold] <;> rfl

/-- `def __sr_still(v)` を翻訳した Lean のコード（引数はローカル変数 `v`）。 -/
def «__sr_still» (call : Callee) : RubyM Value := do
  let _ ← if (← andM (do binop .gt (← dispatch call (← constM "$__sr_live") "[]" [← lit 0]) (← lit 0)) (do notM (← dispatch call (← constM "$__sr_apart") "[]" [← lit 0]))).truthy then (do
      dispatch call .nil "%oom:a value that a running Thread may read is changed" []
    ) else (do
      pure .nil
    )
  var "v"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_still_eq» (call : Callee) : denote call ThreadGather.«__sr_still».body = «__sr_still» call := by
  simp only [ThreadGather.«__sr_still», «__sr_still», denote_unfold] <;> rfl

/-- `def __sr_thread_aref(r, k)` を翻訳した Lean のコード（引数はローカル変数 `r`, `k`）。 -/
def «__sr_thread_aref» (call : Callee) : RubyM Value := do
  if (← isAM "Thread" (← var "r")).truthy then
    dispatch call (← var "r") "__sr_local_aref" [← var "k"]
  else
    dispatch call (← var "r") "[]" [← var "k"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_thread_aref_eq» (call : Callee) : denote call ThreadGather.«__sr_thread_aref».body = «__sr_thread_aref» call := by
  simp only [ThreadGather.«__sr_thread_aref», «__sr_thread_aref», denote_unfold] <;> rfl

/-- `def __sr_thread_aset(r, k, v)` を翻訳した Lean のコード（引数はローカル変数 `r`, `k`, `v`）。 -/
def «__sr_thread_aset» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "Thread" (← var "r")).truthy then (do
      dispatch call (← var "r") "__sr_local_aset" [← var "k", ← var "v"]
    ) else (do
      dispatch call (← var "r") "[]=" [← var "k", ← var "v"]
    )
  var "v"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_thread_aset_eq» (call : Callee) : denote call ThreadGather.«__sr_thread_aset».body = «__sr_thread_aset» call := by
  simp only [ThreadGather.«__sr_thread_aset», «__sr_thread_aset», denote_unfold] <;> rfl

/-- `def gather(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «gather» (call : Callee) : RubyM Value := do
  let _ ← assign "log" (← arrLit [])
  let _ ← assign "t" (← (do let _ ← cassign "__sr_1" (← var "a"); newObj call "Thread" [← procM false [] ["__sr_1"] (.send (.procLit false ["x"] [] (.arr [(.var "x"), (.sym "first")])) "call" [(.cvar "__sr_1")]), ← lit 2]))
  let _ ← assign "u" (← newObj call "Thread" [← procM false [] [] (.raiseC "ArgumentError" (.str "late")), ← lit 2])
  let _ ← assign "v" (← (do let _ ← cassign "__sr_2" (← var "b"); newObj call "Thread" [← procM false [] ["__sr_2"] (.send (.procLit false ["y"] [] (.var "y")) "call" [(.cvar "__sr_2")]), ← lit 2]))
  let _ ← call "__sr_still" [← dispatch call (← var "log") "<<" [← symLit "started"]]
  let _ ← rescueM (do
    dispatch call (← var "u") "value" []
  ) [{ classes := ["ArgumentError"], var := some (.var "e") }] [
    (do
      call "__sr_still" [← dispatch call (← var "log") "<<" [← dispatch call (← var "e") "message" []]]
    )]
  let _ ← call "__sr_still" [← dispatch call (← var "log") "<<" [← dispatch call (← var "v") "value" []]]
  let _ ← call "__sr_still" [← dispatch call (← var "log") "<<" [← call "__sr_thread_aref" [← dispatch call (← var "t") "value" [], ← lit 0]]]
  var "log"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «gather_eq» (call : Callee) : denote call ThreadGather.«gather».body = «gather» call := by
  simp only [ThreadGather.«gather», «gather», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ThreadGather.Code
