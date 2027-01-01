-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/fiber_interleave.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.FiberInterleave

open SpinelSem

/-- `class FiberError < StandardError` -/
def «FiberError» : ClassDef where
  name := "FiberError"
  members := []
  parent := some "StandardError"

/-- `class Fiber` の `def __sr_library()` -/
def Fiber.«__sr_library» : MethodDef where
  name := "__sr_library"
  params := []
  body := .nil

/-- `class Fiber` の `def initialize(step)` -/
def Fiber.«initialize» : MethodDef where
  name := "initialize"
  params := ["step"]
  body := (.seq (.ivarSet "@step" (.var "step")) (.ivarSet "@state" (.int 0)))

/-- `class Fiber` の `def resume(*as)` -/
def Fiber.«resume» : MethodDef where
  name := "resume"
  params := []
  body := (.seq (.ite (.binop .eq (.ivar "@state") (.int 2)) (.raiseC "FiberError" (.str "attempt to resume a terminated fiber")) .nil) (.seq (.ite (.binop .eq (.ivar "@state") (.int 1)) (.raiseC "FiberError" (.send .nil "%conv" [(.str "%msg"), (.ite (.send .nil "%conv" [(.str "%same_frozen"), (.send (.const "$__sr_fiber") "[]" [(.int 0)]), .self]) (.str "attempt to resume the current fiber") (.str "attempt to resume a resuming fiber"))])) .nil) (.seq (.ivarSet "@state" (.int 1)) (.seq (.assign "before" (.send (.const "$__sr_fiber") "[]" [(.int 0)])) (.seq (.send (.const "$__sr_fiber") "[]=" [(.int 0), .self]) (.seq (.assign "done" (.bool false)) (.seq (.ensure (.seq (.assign "out" (.send (.ivar "@step") "call" [(.ite (.binop .gt (.send (.var "as") "size" []) (.int 1)) (.var "as") (.send (.var "as") "[]" [(.int 0)])), (.var "as")])) (.assign "done" (.bool true))) (.seq (.send (.const "$__sr_fiber") "[]=" [(.int 0), (.var "before")]) (.ite (.var "done") .nil (.ivarSet "@state" (.int 2))))) (.seq (.ivarSet "@state" (.ite (.send (.var "out") "[]" [(.int 0)]) (.int 0) (.int 2))) (.ite (.orOp (.isA (.var "out") "String") (.isA (.var "out") "MatchData")) (.seq (.assign "%fs1" (.send (.var "out") "[]" [(.int 1)])) (.ite (.isA (.var "%fs1") "String") (.send (.var "%fs1") "%str_new" []) (.var "%fs1"))) (.send .nil "%conv" [(.str "%made"), (.str "[]"), (.var "out"), (.send (.var "out") "[]" [(.int 1)])]))))))))))
  rest := some "as"

/-- `class Fiber` の `def alive?()` -/
def Fiber.«alive?» : MethodDef where
  name := "alive?"
  params := []
  body := (.binop .ne (.ivar "@state") (.int 2))

/-- `class Fiber` の `def inspect()` -/
def Fiber.«inspect» : MethodDef where
  name := "inspect"
  params := []
  body := (.send .nil "%oom:a Fiber shown as a String" [])

/-- `class Fiber` -/
def «Fiber» : ClassDef where
  name := "Fiber"
  members := [.defn Fiber.«__sr_library», .defn Fiber.«initialize», .defn Fiber.«resume», .defn Fiber.«alive?», .defn Fiber.«inspect»]

/-- `def __sr_fiber_integer(n)` -/
def «__sr_fiber_integer» : MethodDef where
  name := "__sr_fiber_integer"
  params := ["n"]
  body := (.ite (.isA (.var "n") "Integer") (.var "n") (.send .nil "%oom:Fiber.yield in a loop over a value that is not an Integer" []))

/-- `def __sr_fiber_list(v)` -/
def «__sr_fiber_list» : MethodDef where
  name := "__sr_fiber_list"
  params := ["v"]
  body := (.seq (.ite (.orOp (.isA (.var "v") "Array") (.andOp (.andOp (.isA (.var "v") "Range") (.isA (.send (.var "v") "begin" []) "Integer")) (.orOp (.isA (.send (.var "v") "end" []) "NilClass") (.isA (.send (.var "v") "end" []) "Integer")))) (.ret (.var "v")) .nil) (.send .nil "%oom:Fiber.yield in each of a value other than an Array and a Range of Integers" []))

/-- `def __sr_fiber_stop(v)` -/
def «__sr_fiber_stop» : MethodDef where
  name := "__sr_fiber_stop"
  params := ["v"]
  body := (.ite (.andOp (.isA (.var "v") "Range") (.send (.var "v") "end" [])) (.binop .add (.binop .sub (.send (.var "v") "end" []) (.send (.var "v") "begin" [])) (.ite (.send (.var "v") "exclude_end?" []) (.int 0) (.int 1))) .nil)

/-- `def interleave(a, b, c)` -/
def «interleave» : MethodDef where
  name := "interleave"
  params := ["a", "b", "c"]
  body := (.seq (.cassign "log" (.arr [])) (.seq (.assign "f" (.send (.procLit false [] ["log", "b"] (.seq (.cassign "__sr_pc2" (.int 0)) (.seq (.cassign "__sr_3" .nil) (.seq (.cassign "__sr_4" .nil) (.seq (.cassign "__sr_f1_x" .nil) (.seq (.cassign "__sr_f1_y" .nil) (.new "Fiber" [(.procLit false ["__sr_v2", "__sr_as2"] ["__sr_pc2", "__sr_f1_x", "log", "b", "__sr_4", "__sr_f1_y", "__sr_3"] (.seq (.assign "__sr_out2" .nil) (.seq (.whileLoop (.isA (.var "__sr_out2") "NilClass") (.ite (.binop .eq (.cvar "__sr_pc2") (.int 0)) (.seq (.cassign "__sr_f1_x" (.send (.var "__sr_as2") "[]" [(.int 0)])) (.seq (.send (.cvar "log") "<<" [(.cvar "__sr_f1_x")]) (.seq (.assign "__sr_out2" (.arr [(.bool true), (.cvar "b")])) (.cassign "__sr_pc2" (.int 2))))) (.ite (.binop .eq (.cvar "__sr_pc2") (.int 2)) (.seq (.cassign "__sr_4" (.var "__sr_v2")) (.seq (.cassign "__sr_f1_y" (.cvar "__sr_4")) (.seq (.send (.cvar "log") "<<" [(.cvar "__sr_f1_y")]) (.seq (.cassign "__sr_3" (.sym "done")) (.cassign "__sr_pc2" (.int 1)))))) (.assign "__sr_out2" (.arr [(.bool false), (.cvar "__sr_3")]))))) (.var "__sr_out2"))))]))))))) "call" [])) (.seq (.send (.cvar "log") "<<" [(.send (.var "f") "resume" [(.var "a")])]) (.seq (.send (.cvar "log") "<<" [(.send (.var "f") "alive?" [])]) (.seq (.send (.cvar "log") "<<" [(.send (.var "f") "resume" [(.var "c")])]) (.seq (.send (.cvar "log") "<<" [(.send (.var "f") "alive?" [])]) (.cvar "log")))))))

/-- `tests/programs/fiber_interleave.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «FiberError»,
  .classDef «Fiber»,
  .expr (.seq (.constSet "$__sr_fiber" (.arr [.nil])) (.send (.const "$__sr_fiber") "[]=" [(.int 0), .nil])),
  .defn «__sr_fiber_integer»,
  .defn «__sr_fiber_list»,
  .defn «__sr_fiber_stop»,
  .defn «interleave»,
  .expr (.pOut [(.call "interleave" [(.int 1), (.int 2), (.int 3)])]),
  .expr (.pOut [(.call "interleave" [(.send .nil "%conv" [(.str "%lit"), (.str "a")]), .nil, (.float 25 (-1))])])]

end SpinelSem.FromRuby.FiberInterleave

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.FiberInterleave.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Fiber` の `def __sr_library()` を翻訳した Lean のコード。 -/
def Fiber.«__sr_library» (call : Callee) : RubyM Value := do
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Fiber.«__sr_library_eq» (call : Callee) : denote call FiberInterleave.Fiber.«__sr_library».body = Fiber.«__sr_library» call := by
  simp only [FiberInterleave.Fiber.«__sr_library», Fiber.«__sr_library», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Fiber` の `def initialize(step)` を翻訳した Lean のコード。 -/
def Fiber.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@step" (← var "step")
  ivarSet "@state" (← lit 0)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Fiber.«initialize_eq» (call : Callee) : denote call FiberInterleave.Fiber.«initialize».body = Fiber.«initialize» call := by
  simp only [FiberInterleave.Fiber.«initialize», Fiber.«initialize», denote_unfold] <;> rfl

/-- `class Fiber` の `def resume(*as)` を翻訳した Lean のコード。 -/
def Fiber.«resume» (call : Callee) : RubyM Value := do
  let _ ← if (← binop .eq (← ivar "@state") (← lit 2)).truthy then (do
      raiseCM "FiberError" (← strLit "attempt to resume a terminated fiber")
    ) else (do
      pure .nil
    )
  let _ ← if (← binop .eq (← ivar "@state") (← lit 1)).truthy then (do
      raiseCM "FiberError" (← dispatch call .nil "%conv" [← strLit "%msg", ← (if (← dispatch call .nil "%conv" [← strLit "%same_frozen", ← dispatch call (← constM "$__sr_fiber") "[]" [← lit 0], ← selfVal]).truthy then (do strLit "attempt to resume the current fiber") else (do strLit "attempt to resume a resuming fiber"))])
    ) else (do
      pure .nil
    )
  let _ ← ivarSet "@state" (← lit 1)
  let _ ← assign "before" (← dispatch call (← constM "$__sr_fiber") "[]" [← lit 0])
  let _ ← dispatch call (← constM "$__sr_fiber") "[]=" [← lit 0, ← selfVal]
  let _ ← assign "done" (.bool false)
  let _ ← ensureM (do
    let _ ← assign "out" (← dispatch call (← ivar "@step") "call" [← (if (← binop .gt (← dispatch call (← var "as") "size" []) (← lit 1)).truthy then (do var "as") else (do dispatch call (← var "as") "[]" [← lit 0])), ← var "as"])
    assign "done" (.bool true)
  ) (do
    let _ ← dispatch call (← constM "$__sr_fiber") "[]=" [← lit 0, ← var "before"]
    if (← var "done").truthy then
      pure .nil
    else
      ivarSet "@state" (← lit 2)
  )
  let _ ← ivarSet "@state" (← (if (← dispatch call (← var "out") "[]" [← lit 0]).truthy then (do lit 0) else (do lit 2)))
  if (← orM (do isAM "String" (← var "out")) (do isAM "MatchData" (← var "out"))).truthy then
    let _ ← assign "%fs1" (← dispatch call (← var "out") "[]" [← lit 1])
    if (← isAM "String" (← var "%fs1")).truthy then
      dispatch call (← var "%fs1") "%str_new" []
    else
      var "%fs1"
  else
    dispatch call .nil "%conv" [← strLit "%made", ← strLit "[]", ← var "out", ← dispatch call (← var "out") "[]" [← lit 1]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Fiber.«resume_eq» (call : Callee) : denote call FiberInterleave.Fiber.«resume».body = Fiber.«resume» call := by
  simp only [FiberInterleave.Fiber.«resume», Fiber.«resume», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Fiber` の `def alive?()` を翻訳した Lean のコード。 -/
def Fiber.«alive?» (call : Callee) : RubyM Value := do
  binop .ne (← ivar "@state") (← lit 2)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Fiber.«alive?_eq» (call : Callee) : denote call FiberInterleave.Fiber.«alive?».body = Fiber.«alive?» call := by
  simp only [FiberInterleave.Fiber.«alive?», Fiber.«alive?», denote_unfold] <;> rfl

/-- `class Fiber` の `def inspect()` を翻訳した Lean のコード。 -/
def Fiber.«inspect» (call : Callee) : RubyM Value := do
  dispatch call .nil "%oom:a Fiber shown as a String" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Fiber.«inspect_eq» (call : Callee) : denote call FiberInterleave.Fiber.«inspect».body = Fiber.«inspect» call := by
  simp only [FiberInterleave.Fiber.«inspect», Fiber.«inspect», denote_unfold] <;> rfl

/-- `def __sr_fiber_integer(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «__sr_fiber_integer» (call : Callee) : RubyM Value := do
  if (← isAM "Integer" (← var "n")).truthy then
    var "n"
  else
    dispatch call .nil "%oom:Fiber.yield in a loop over a value that is not an Integer" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_fiber_integer_eq» (call : Callee) : denote call FiberInterleave.«__sr_fiber_integer».body = «__sr_fiber_integer» call := by
  simp only [FiberInterleave.«__sr_fiber_integer», «__sr_fiber_integer», denote_unfold] <;> rfl

/-- `def __sr_fiber_list(v)` を翻訳した Lean のコード（引数はローカル変数 `v`）。 -/
def «__sr_fiber_list» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do isAM "Array" (← var "v")) (do andM (do andM (do isAM "Range" (← var "v")) (do isAM "Integer" (← dispatch call (← var "v") "begin" []))) (do orM (do isAM "NilClass" (← dispatch call (← var "v") "end" [])) (do isAM "Integer" (← dispatch call (← var "v") "end" []))))).truthy then (do
      returnM (← var "v")
    ) else (do
      pure .nil
    )
  dispatch call .nil "%oom:Fiber.yield in each of a value other than an Array and a Range of Integers" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_fiber_list_eq» (call : Callee) : denote call FiberInterleave.«__sr_fiber_list».body = «__sr_fiber_list» call := by
  simp only [FiberInterleave.«__sr_fiber_list», «__sr_fiber_list», denote_unfold] <;> rfl

/-- `def __sr_fiber_stop(v)` を翻訳した Lean のコード（引数はローカル変数 `v`）。 -/
def «__sr_fiber_stop» (call : Callee) : RubyM Value := do
  if (← andM (do isAM "Range" (← var "v")) (do dispatch call (← var "v") "end" [])).truthy then
    binop .add (← binop .sub (← dispatch call (← var "v") "end" []) (← dispatch call (← var "v") "begin" [])) (← (if (← dispatch call (← var "v") "exclude_end?" []).truthy then (do lit 0) else (do lit 1)))
  else
    pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_fiber_stop_eq» (call : Callee) : denote call FiberInterleave.«__sr_fiber_stop».body = «__sr_fiber_stop» call := by
  simp only [FiberInterleave.«__sr_fiber_stop», «__sr_fiber_stop», denote_unfold] <;> rfl

/-- `def interleave(a, b, c)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`, `c`）。 -/
def «interleave» (call : Callee) : RubyM Value := do
  let _ ← cassign "log" (← arrLit [])
  let _ ← assign "f" (← dispatch call (← procM false [] ["log", "b"] (.seq (.cassign "__sr_pc2" (.int 0)) (.seq (.cassign "__sr_3" .nil) (.seq (.cassign "__sr_4" .nil) (.seq (.cassign "__sr_f1_x" .nil) (.seq (.cassign "__sr_f1_y" .nil) (.new "Fiber" [(.procLit false ["__sr_v2", "__sr_as2"] ["__sr_pc2", "__sr_f1_x", "log", "b", "__sr_4", "__sr_f1_y", "__sr_3"] (.seq (.assign "__sr_out2" .nil) (.seq (.whileLoop (.isA (.var "__sr_out2") "NilClass") (.ite (.binop .eq (.cvar "__sr_pc2") (.int 0)) (.seq (.cassign "__sr_f1_x" (.send (.var "__sr_as2") "[]" [(.int 0)])) (.seq (.send (.cvar "log") "<<" [(.cvar "__sr_f1_x")]) (.seq (.assign "__sr_out2" (.arr [(.bool true), (.cvar "b")])) (.cassign "__sr_pc2" (.int 2))))) (.ite (.binop .eq (.cvar "__sr_pc2") (.int 2)) (.seq (.cassign "__sr_4" (.var "__sr_v2")) (.seq (.cassign "__sr_f1_y" (.cvar "__sr_4")) (.seq (.send (.cvar "log") "<<" [(.cvar "__sr_f1_y")]) (.seq (.cassign "__sr_3" (.sym "done")) (.cassign "__sr_pc2" (.int 1)))))) (.assign "__sr_out2" (.arr [(.bool false), (.cvar "__sr_3")]))))) (.var "__sr_out2"))))]))))))) "call" [])
  let _ ← dispatch call (← cvar "log") "<<" [← dispatch call (← var "f") "resume" [← var "a"]]
  let _ ← dispatch call (← cvar "log") "<<" [← dispatch call (← var "f") "alive?" []]
  let _ ← dispatch call (← cvar "log") "<<" [← dispatch call (← var "f") "resume" [← var "c"]]
  let _ ← dispatch call (← cvar "log") "<<" [← dispatch call (← var "f") "alive?" []]
  cvar "log"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «interleave_eq» (call : Callee) : denote call FiberInterleave.«interleave».body = «interleave» call := by
  simp only [FiberInterleave.«interleave», «interleave», denote_unfold] <;> rfl

end SpinelSem.FromRuby.FiberInterleave.Code
