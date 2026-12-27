-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/early_exit.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EarlyExit

open SpinelSem

/-- `class SystemExit < Exception` -/
def «SystemExit» : ClassDef where
  name := "SystemExit"
  members := []
  parent := some "Exception"

/-- `class Finished < SystemExit` -/
def «Finished» : ClassDef where
  name := "Finished"
  members := []
  parent := some "SystemExit"

/-- `class Exception__sr_error` の `def initialize(m = nil)` -/
def Exception__sr_error.«initialize» : MethodDef where
  name := "initialize"
  params := ["m"]
  body := (.ivarSet "@__sr_error_text" (.var "m"))
  defaults := [.nil]

/-- `class Exception__sr_error` の `def __sr_error_text()` -/
def Exception__sr_error.«__sr_error_text» : MethodDef where
  name := "__sr_error_text"
  params := []
  body := (.ite (.orOp (.orOp (.isA (.ivar "@__sr_error_text") "Float") (.isA (.ivar "@__sr_error_text") "TrueClass")) (.isA (.ivar "@__sr_error_text") "FalseClass")) (.send (.interp [(.ivar "@__sr_error_text")]) "to_sym" []) (.ivar "@__sr_error_text"))

/-- `class Exception__sr_error` の `def __sr_error_name()` -/
def Exception__sr_error.«__sr_error_name» : MethodDef where
  name := "__sr_error_name"
  params := []
  body := (.str "")

/-- `class Exception__sr_error` の `def message()` -/
def Exception__sr_error.«message» : MethodDef where
  name := "message"
  params := []
  body := (.ite (.isA (.ivar "@__sr_error_text") "NilClass") (.send .self "__sr_error_name" []) (.interp [(.ivar "@__sr_error_text")]))

/-- `class Exception__sr_error` -/
def «Exception__sr_error» : ClassDef where
  name := "Exception__sr_error"
  members := [.defn Exception__sr_error.«initialize», .defn Exception__sr_error.«__sr_error_text», .defn Exception__sr_error.«__sr_error_name», .defn Exception__sr_error.«message»]

/-- `def __sr_error_with(e, s)` -/
def «__sr_error_with» : MethodDef where
  name := "__sr_error_with"
  params := ["e", "s"]
  body := (.seq (.assign "e" (.send .nil "%exc" [(.str "catch"), (.var "e"), (.var "s")])) (.var "e"))

/-- `def __sr_error_body(e)` -/
def «__sr_error_body» : MethodDef where
  name := "__sr_error_body"
  params := ["e"]
  body := (.send (.var "e") "cause" [])

/-- `def __sr_error_of_status(r)` -/
def «__sr_error_of_status» : MethodDef where
  name := "__sr_error_of_status"
  params := ["r"]
  body := (.ite (.isA (.var "r") "SystemExit") (.call "__sr_error_body" [(.var "r")]) (.var "r"))

/-- `def __sr_error_of_success_p(r)` -/
def «__sr_error_of_success_p» : MethodDef where
  name := "__sr_error_of_success_p"
  params := ["r"]
  body := (.ite (.isA (.var "r") "SystemExit") (.call "__sr_error_body" [(.var "r")]) (.var "r"))

/-- `class SystemExit__sr_error` の `def __sr_error()` -/
def SystemExit__sr_error.«__sr_error» : MethodDef where
  name := "__sr_error"
  params := []
  body := (.call "__sr_error_with" [(.send .nil "%conv" [(.str "%class_new"), (.send .nil "%conv" [(.str "%class_const"), (.str "SystemExit")]), (.send .self "__sr_error_text" [])]), .self])

/-- `class SystemExit__sr_error` の `def __sr_error_name()` -/
def SystemExit__sr_error.«__sr_error_name» : MethodDef where
  name := "__sr_error_name"
  params := []
  body := (.str "SystemExit")

/-- `class SystemExit__sr_error` の `def status()` -/
def SystemExit__sr_error.«status» : MethodDef where
  name := "status"
  params := []
  body := (.ivar "@status")

/-- `class SystemExit__sr_error` の `def success?()` -/
def SystemExit__sr_error.«success?» : MethodDef where
  name := "success?"
  params := []
  body := (.orOp (.isA (.ivar "@status") "NilClass") (.binop .eq (.ivar "@status") (.int 0)))

/-- `class SystemExit__sr_error` の `def initialize(*r)` -/
def SystemExit__sr_error.«initialize» : MethodDef where
  name := "initialize"
  params := []
  body := (.seq (.assign "a" (.send (.var "r") "[]" [(.int 0)])) (.seq (.assign "n" (.int 1)) (.seq (.ite (.send (.var "r") "empty?" []) (.seq (.assign "n" (.int 0)) (.ivarSet "@status" (.int 0))) (.ite (.isA (.var "a") "TrueClass") (.ivarSet "@status" (.int 0)) (.ite (.isA (.var "a") "FalseClass") (.ivarSet "@status" (.int 1)) (.ite (.isA (.var "a") "Integer") (.ivarSet "@status" (.var "a")) (.ite (.isA (.var "a") "Float") (.ivarSet "@status" (.send (.var "a") "to_i" [])) (.ite (.orOp (.orOp (.isA (.var "a") "NilClass") (.isA (.var "a") "String")) (.isA (.var "a") "Symbol")) (.seq (.assign "n" (.int 0)) (.ivarSet "@status" (.int 0))) (.send .nil "%oom:SystemExit.new with these arguments" []))))))) (.seq (.ite (.binop .gt (.binop .sub (.send (.var "r") "size" []) (.var "n")) (.int 1)) (.raiseC "ArgumentError" (.interp [(.str "wrong number of arguments (given "), (.binop .sub (.send (.var "r") "size" []) (.var "n")), (.str ", expected 0..1)")])) .nil) (.seq (.assign "b" (.send (.var "r") "[]" [(.var "n")])) (.seq (.ite (.orOp (.orOp (.isA (.var "b") "NilClass") (.isA (.var "b") "String")) (.isA (.var "b") "Symbol")) .nil (.send .nil "%oom:SystemExit.new with these arguments" [])) (.assign "%ctor" (.call "Exception__sr_error#initialize" [(.var "%ctor"), (.var "b")]))))))))
  rest := some "r"

/-- `class SystemExit__sr_error < Exception__sr_error` -/
def «SystemExit__sr_error» : ClassDef where
  name := "SystemExit__sr_error"
  members := [.defn SystemExit__sr_error.«__sr_error», .defn SystemExit__sr_error.«__sr_error_name», .defn SystemExit__sr_error.«status», .defn SystemExit__sr_error.«success?», .defn SystemExit__sr_error.«initialize»]
  parent := some "Exception__sr_error"

/-- `def __sr_quit(e)` -/
def «__sr_quit» : MethodDef where
  name := "__sr_quit"
  params := ["e"]
  body := (.seq (.assign "s" (.send (.call "__sr_error_of_status" [(.var "e")]) "status" [])) (.seq (.ite (.andOp (.isA (.var "s") "Integer") (.binop .eq (.binop .mod (.var "s") (.int 256)) (.int 0))) (.send (.const "$__sr_exited") "[]=" [(.int 0), (.bool true)]) (.ite (.orOp (.isA (.var "s") "NilClass") (.andOp (.isA (.var "s") "Integer") (.binop .eq (.binop .mod (.var "s") (.int 256)) (.int 1)))) (.raiseV (.send (.new "SystemExit__sr_error" [(.str "exit")]) "__sr_error" [])) (.send .nil "%oom:an exit status other than 0 and 1" []))) .nil))

/-- `def __sr_exit(v)` -/
def «__sr_exit» : MethodDef where
  name := "__sr_exit"
  params := ["v"]
  body := (.seq (.ite (.isA (.var "v") "TrueClass") (.assign "s" (.int 0)) (.ite (.isA (.var "v") "FalseClass") (.assign "s" (.int 1)) (.ite (.andOp (.isA (.var "v") "Integer") (.binop .lt (.send (.var "v") "abs" []) (.int 2147483648))) (.assign "s" (.var "v")) (.ite (.andOp (.isA (.var "v") "Float") (.binop .lt (.send (.var "v") "abs" []) (.float 21474836480 (-1)))) (.assign "s" (.send (.var "v") "to_i" [])) (.ite (.isA (.var "v") "NilClass") (.raiseC "TypeError" (.str "no implicit conversion from nil to integer")) (.ite (.orOp (.orOp (.orOp (.isA (.var "v") "String") (.isA (.var "v") "Symbol")) (.isA (.var "v") "Array")) (.isA (.var "v") "Hash")) (.raiseC "TypeError" (.interp [(.str "no implicit conversion of "), (.send .nil "%conv" [(.str "%class"), (.var "v")]), (.str " into Integer")])) (.send .nil "%oom:exit with this status" []))))))) (.raiseV (.send (.new "SystemExit__sr_error" [(.var "s"), (.str "exit")]) "__sr_error" [])))

/-- `def __sr_abort(m = "exit")` -/
def «__sr_abort» : MethodDef where
  name := "__sr_abort"
  params := ["m"]
  body := (.seq (.ite (.isA (.var "m") "String") .nil (.send .nil "%oom:abort with a message other than a String" [])) (.raiseV (.send (.new "SystemExit__sr_error" [(.int 1), (.var "m")]) "__sr_error" [])))
  defaults := [(.str "exit")]

/-- `def check(args)` -/
def «check» : MethodDef where
  name := "check"
  params := ["args"]
  body := (.seq (.ite (.send (.var "args") "empty?" []) (.call "__sr_abort" [(.str "no arguments")]) .nil) (.seq (.ite (.binop .gt (.send (.var "args") "size" []) (.int 2)) (.call "__sr_exit" [(.int 2)]) .nil) (.send (.var "args") "size" [])))

/-- `def status_of(args)` -/
def «status_of» : MethodDef where
  name := "status_of"
  params := ["args"]
  body := (.rescue (.interp [(.str "ok "), (.call "check" [(.var "args")])]) [{ classes := ["StandardError"], var := none }, { classes := ["SystemExit"], var := some (.var "e") }] [(.str "not here"), (.interp [(.send .nil "%conv" [(.str "%class"), (.var "e")]), (.str " "), (.send (.call "__sr_error_of_status" [(.var "e")]) "status" []), (.str " "), (.send (.call "__sr_error_of_success_p" [(.var "e")]) "success?" []), (.str " "), (.send (.var "e") "message" [])])])

/-- `class Finished__sr_error` の `def __sr_error()` -/
def Finished__sr_error.«__sr_error» : MethodDef where
  name := "__sr_error"
  params := []
  body := (.call "__sr_error_with" [(.send .nil "%conv" [(.str "%class_new"), (.send .nil "%conv" [(.str "%class_const"), (.str "Finished")]), (.send .self "__sr_error_text" [])]), .self])

/-- `class Finished__sr_error` の `def __sr_error_name()` -/
def Finished__sr_error.«__sr_error_name» : MethodDef where
  name := "__sr_error_name"
  params := []
  body := (.str "Finished")

/-- `class Finished__sr_error < SystemExit__sr_error` -/
def «Finished__sr_error» : ClassDef where
  name := "Finished__sr_error"
  members := [.defn Finished__sr_error.«__sr_error», .defn Finished__sr_error.«__sr_error_name»]
  parent := some "SystemExit__sr_error"

/-- `tests/programs/early_exit.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «SystemExit»,
  .classDef «Finished»,
  .classDef «Exception__sr_error»,
  .defn «__sr_error_with»,
  .defn «__sr_error_body»,
  .defn «__sr_error_of_status»,
  .defn «__sr_error_of_success_p»,
  .classDef «SystemExit__sr_error»,
  .expr (.seq (.constSet "$__sr_exited" (.arr [.nil])) (.send (.const "$__sr_exited") "[]=" [(.int 0), .nil])),
  .defn «__sr_quit»,
  .defn «__sr_exit»,
  .defn «__sr_abort»,
  .defn «check»,
  .defn «status_of»,
  .expr (.rescue (.puts [(.call "status_of" [(.arr [])]), (.call "status_of" [(.arr [(.int 1)])]), (.call "status_of" [(.arr [(.int 1), (.int 2), (.int 3)])])]) [{ classes := ["SystemExit"], var := some (.var "__sr_1") }] [(.call "__sr_quit" [(.var "__sr_1")])]),
  .classDef «Finished__sr_error»,
  .expr (.ite (.isA (.send (.const "$__sr_exited") "[]" [(.int 0)]) "NilClass") (.rescue (.seq (.rescue (.raiseV (.send (.new "Finished__sr_error" [(.bool true), (.str "all done")]) "__sr_error" [])) [{ classes := ["SystemExit"], var := some (.var "e") }] [(.puts [(.interp [(.send (.var "e") "message" []), (.str ": "), (.send (.call "__sr_error_of_status" [(.var "e")]) "status" [])])])]) (.seq (.sendBlock (.arr [(.int 3), (.int 1), (.int 4)]) "each" [] ["x"] ["x"] (.ensure (.seq (.puts [(.var "x")]) (.ite (.binop .eq (.var "x") (.int 1)) (.call "__sr_exit" [(.bool true)]) .nil)) (.puts [(.interp [(.str "checked "), (.var "x")])]))) (.puts [(.str "never printed")]))) [{ classes := ["SystemExit"], var := some (.var "__sr_2") }] [(.call "__sr_quit" [(.var "__sr_2")])]) .nil)]

end SpinelSem.FromRuby.EarlyExit

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EarlyExit.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Exception__sr_error` の `def initialize(m = nil)` を翻訳した Lean のコード。 -/
def Exception__sr_error.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@__sr_error_text" (← var "m")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Exception__sr_error.«initialize_eq» (call : Callee) : denote call EarlyExit.Exception__sr_error.«initialize».body = Exception__sr_error.«initialize» call := by
  simp only [EarlyExit.Exception__sr_error.«initialize», Exception__sr_error.«initialize», denote_unfold] <;> rfl

/-- `class Exception__sr_error` の `def __sr_error_text()` を翻訳した Lean のコード。 -/
def Exception__sr_error.«__sr_error_text» (call : Callee) : RubyM Value := do
  if (← orM (do orM (do isAM "Float" (← ivar "@__sr_error_text")) (do isAM "TrueClass" (← ivar "@__sr_error_text"))) (do isAM "FalseClass" (← ivar "@__sr_error_text"))).truthy then
    dispatch call (← interp [← ivar "@__sr_error_text"]) "to_sym" []
  else
    ivar "@__sr_error_text"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Exception__sr_error.«__sr_error_text_eq» (call : Callee) : denote call EarlyExit.Exception__sr_error.«__sr_error_text».body = Exception__sr_error.«__sr_error_text» call := by
  simp only [EarlyExit.Exception__sr_error.«__sr_error_text», Exception__sr_error.«__sr_error_text», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Exception__sr_error` の `def __sr_error_name()` を翻訳した Lean のコード。 -/
def Exception__sr_error.«__sr_error_name» (call : Callee) : RubyM Value := do
  strLit ""

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Exception__sr_error.«__sr_error_name_eq» (call : Callee) : denote call EarlyExit.Exception__sr_error.«__sr_error_name».body = Exception__sr_error.«__sr_error_name» call := by
  simp only [EarlyExit.Exception__sr_error.«__sr_error_name», Exception__sr_error.«__sr_error_name», denote_unfold] <;> rfl

/-- `class Exception__sr_error` の `def message()` を翻訳した Lean のコード。 -/
def Exception__sr_error.«message» (call : Callee) : RubyM Value := do
  if (← isAM "NilClass" (← ivar "@__sr_error_text")).truthy then
    dispatch call (← selfVal) "__sr_error_name" []
  else
    interp [← ivar "@__sr_error_text"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Exception__sr_error.«message_eq» (call : Callee) : denote call EarlyExit.Exception__sr_error.«message».body = Exception__sr_error.«message» call := by
  simp only [EarlyExit.Exception__sr_error.«message», Exception__sr_error.«message», denote_unfold] <;> rfl

/-- `def __sr_error_with(e, s)` を翻訳した Lean のコード（引数はローカル変数 `e`, `s`）。 -/
def «__sr_error_with» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call .nil "%exc" [← strLit "catch", ← var "e", ← var "s"])
  var "e"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_error_with_eq» (call : Callee) : denote call EarlyExit.«__sr_error_with».body = «__sr_error_with» call := by
  simp only [EarlyExit.«__sr_error_with», «__sr_error_with», denote_unfold] <;> rfl

/-- `def __sr_error_body(e)` を翻訳した Lean のコード（引数はローカル変数 `e`）。 -/
def «__sr_error_body» (call : Callee) : RubyM Value := do
  dispatch call (← var "e") "cause" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_error_body_eq» (call : Callee) : denote call EarlyExit.«__sr_error_body».body = «__sr_error_body» call := by
  simp only [EarlyExit.«__sr_error_body», «__sr_error_body», denote_unfold] <;> rfl

/-- `def __sr_error_of_status(r)` を翻訳した Lean のコード（引数はローカル変数 `r`）。 -/
def «__sr_error_of_status» (call : Callee) : RubyM Value := do
  if (← isAM "SystemExit" (← var "r")).truthy then
    call "__sr_error_body" [← var "r"]
  else
    var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_error_of_status_eq» (call : Callee) : denote call EarlyExit.«__sr_error_of_status».body = «__sr_error_of_status» call := by
  simp only [EarlyExit.«__sr_error_of_status», «__sr_error_of_status», denote_unfold] <;> rfl

/-- `def __sr_error_of_success_p(r)` を翻訳した Lean のコード（引数はローカル変数 `r`）。 -/
def «__sr_error_of_success_p» (call : Callee) : RubyM Value := do
  if (← isAM "SystemExit" (← var "r")).truthy then
    call "__sr_error_body" [← var "r"]
  else
    var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_error_of_success_p_eq» (call : Callee) : denote call EarlyExit.«__sr_error_of_success_p».body = «__sr_error_of_success_p» call := by
  simp only [EarlyExit.«__sr_error_of_success_p», «__sr_error_of_success_p», denote_unfold] <;> rfl

/-- `class SystemExit__sr_error` の `def __sr_error()` を翻訳した Lean のコード。 -/
def SystemExit__sr_error.«__sr_error» (call : Callee) : RubyM Value := do
  call "__sr_error_with" [← dispatch call .nil "%conv" [← strLit "%class_new", ← dispatch call .nil "%conv" [← strLit "%class_const", ← strLit "SystemExit"], ← dispatch call (← selfVal) "__sr_error_text" []], ← selfVal]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem SystemExit__sr_error.«__sr_error_eq» (call : Callee) : denote call EarlyExit.SystemExit__sr_error.«__sr_error».body = SystemExit__sr_error.«__sr_error» call := by
  simp only [EarlyExit.SystemExit__sr_error.«__sr_error», SystemExit__sr_error.«__sr_error», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class SystemExit__sr_error` の `def __sr_error_name()` を翻訳した Lean のコード。 -/
def SystemExit__sr_error.«__sr_error_name» (call : Callee) : RubyM Value := do
  strLit "SystemExit"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem SystemExit__sr_error.«__sr_error_name_eq» (call : Callee) : denote call EarlyExit.SystemExit__sr_error.«__sr_error_name».body = SystemExit__sr_error.«__sr_error_name» call := by
  simp only [EarlyExit.SystemExit__sr_error.«__sr_error_name», SystemExit__sr_error.«__sr_error_name», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class SystemExit__sr_error` の `def status()` を翻訳した Lean のコード。 -/
def SystemExit__sr_error.«status» (call : Callee) : RubyM Value := do
  ivar "@status"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem SystemExit__sr_error.«status_eq» (call : Callee) : denote call EarlyExit.SystemExit__sr_error.«status».body = SystemExit__sr_error.«status» call := by
  simp only [EarlyExit.SystemExit__sr_error.«status», SystemExit__sr_error.«status», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class SystemExit__sr_error` の `def success?()` を翻訳した Lean のコード。 -/
def SystemExit__sr_error.«success?» (call : Callee) : RubyM Value := do
  orM (do isAM "NilClass" (← ivar "@status")) (do binop .eq (← ivar "@status") (← lit 0))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem SystemExit__sr_error.«success?_eq» (call : Callee) : denote call EarlyExit.SystemExit__sr_error.«success?».body = SystemExit__sr_error.«success?» call := by
  simp only [EarlyExit.SystemExit__sr_error.«success?», SystemExit__sr_error.«success?», denote_unfold] <;> rfl

/-- `class SystemExit__sr_error` の `def initialize(*r)` を翻訳した Lean のコード。 -/
def SystemExit__sr_error.«initialize» (call : Callee) : RubyM Value := do
  let _ ← assign "a" (← dispatch call (← var "r") "[]" [← lit 0])
  let _ ← assign "n" (← lit 1)
  let _ ← if (← dispatch call (← var "r") "empty?" []).truthy then (do
      let _ ← assign "n" (← lit 0)
      ivarSet "@status" (← lit 0)
    ) else (do
      if (← isAM "TrueClass" (← var "a")).truthy then
        ivarSet "@status" (← lit 0)
      else
        if (← isAM "FalseClass" (← var "a")).truthy then
          ivarSet "@status" (← lit 1)
        else
          if (← isAM "Integer" (← var "a")).truthy then
            ivarSet "@status" (← var "a")
          else
            if (← isAM "Float" (← var "a")).truthy then
              ivarSet "@status" (← dispatch call (← var "a") "to_i" [])
            else
              if (← orM (do orM (do isAM "NilClass" (← var "a")) (do isAM "String" (← var "a"))) (do isAM "Symbol" (← var "a"))).truthy then
                let _ ← assign "n" (← lit 0)
                ivarSet "@status" (← lit 0)
              else
                dispatch call .nil "%oom:SystemExit.new with these arguments" []
    )
  let _ ← if (← binop .gt (← binop .sub (← dispatch call (← var "r") "size" []) (← var "n")) (← lit 1)).truthy then (do
      raiseCM "ArgumentError" (← interp [← strLit "wrong number of arguments (given ", ← binop .sub (← dispatch call (← var "r") "size" []) (← var "n"), ← strLit ", expected 0..1)"])
    ) else (do
      pure .nil
    )
  let _ ← assign "b" (← dispatch call (← var "r") "[]" [← var "n"])
  let _ ← if (← orM (do orM (do isAM "NilClass" (← var "b")) (do isAM "String" (← var "b"))) (do isAM "Symbol" (← var "b"))).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:SystemExit.new with these arguments" []
    )
  assign "%ctor" (← call "Exception__sr_error#initialize" [← var "%ctor", ← var "b"])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem SystemExit__sr_error.«initialize_eq» (call : Callee) : denote call EarlyExit.SystemExit__sr_error.«initialize».body = SystemExit__sr_error.«initialize» call := by
  simp only [EarlyExit.SystemExit__sr_error.«initialize», SystemExit__sr_error.«initialize», denote_unfold] <;> rfl

/-- `def __sr_quit(e)` を翻訳した Lean のコード（引数はローカル変数 `e`）。 -/
def «__sr_quit» (call : Callee) : RubyM Value := do
  let _ ← assign "s" (← dispatch call (← call "__sr_error_of_status" [← var "e"]) "status" [])
  let _ ← if (← andM (do isAM "Integer" (← var "s")) (do binop .eq (← binop .mod (← var "s") (← lit 256)) (← lit 0))).truthy then (do
      dispatch call (← constM "$__sr_exited") "[]=" [← lit 0, (.bool true)]
    ) else (do
      if (← orM (do isAM "NilClass" (← var "s")) (do andM (do isAM "Integer" (← var "s")) (do binop .eq (← binop .mod (← var "s") (← lit 256)) (← lit 1)))).truthy then
        raiseVM (← dispatch call (← newObj call "SystemExit__sr_error" [← strLit "exit"]) "__sr_error" [])
      else
        dispatch call .nil "%oom:an exit status other than 0 and 1" []
    )
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_quit_eq» (call : Callee) : denote call EarlyExit.«__sr_quit».body = «__sr_quit» call := by
  simp only [EarlyExit.«__sr_quit», «__sr_quit», denote_unfold] <;> rfl

/-- `def __sr_exit(v)` を翻訳した Lean のコード（引数はローカル変数 `v`）。 -/
def «__sr_exit» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "TrueClass" (← var "v")).truthy then (do
      assign "s" (← lit 0)
    ) else (do
      if (← isAM "FalseClass" (← var "v")).truthy then
        assign "s" (← lit 1)
      else
        if (← andM (do isAM "Integer" (← var "v")) (do binop .lt (← dispatch call (← var "v") "abs" []) (← lit 2147483648))).truthy then
          assign "s" (← var "v")
        else
          if (← andM (do isAM "Float" (← var "v")) (do binop .lt (← dispatch call (← var "v") "abs" []) (← floatLitM 21474836480 (-1)))).truthy then
            assign "s" (← dispatch call (← var "v") "to_i" [])
          else
            if (← isAM "NilClass" (← var "v")).truthy then
              raiseCM "TypeError" (← strLit "no implicit conversion from nil to integer")
            else
              if (← orM (do orM (do orM (do isAM "String" (← var "v")) (do isAM "Symbol" (← var "v"))) (do isAM "Array" (← var "v"))) (do isAM "Hash" (← var "v"))).truthy then
                raiseCM "TypeError" (← interp [← strLit "no implicit conversion of ", ← dispatch call .nil "%conv" [← strLit "%class", ← var "v"], ← strLit " into Integer"])
              else
                dispatch call .nil "%oom:exit with this status" []
    )
  raiseVM (← dispatch call (← newObj call "SystemExit__sr_error" [← var "s", ← strLit "exit"]) "__sr_error" [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_exit_eq» (call : Callee) : denote call EarlyExit.«__sr_exit».body = «__sr_exit» call := by
  simp only [EarlyExit.«__sr_exit», «__sr_exit», denote_unfold] <;> rfl

/-- `def __sr_abort(m = "exit")` を翻訳した Lean のコード（引数はローカル変数 `m`）。 -/
def «__sr_abort» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "String" (← var "m")).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:abort with a message other than a String" []
    )
  raiseVM (← dispatch call (← newObj call "SystemExit__sr_error" [← lit 1, ← var "m"]) "__sr_error" [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_abort_eq» (call : Callee) : denote call EarlyExit.«__sr_abort».body = «__sr_abort» call := by
  simp only [EarlyExit.«__sr_abort», «__sr_abort», denote_unfold] <;> rfl

/-- `def check(args)` を翻訳した Lean のコード（引数はローカル変数 `args`）。 -/
def «check» (call : Callee) : RubyM Value := do
  let _ ← if (← dispatch call (← var "args") "empty?" []).truthy then (do
      call "__sr_abort" [← strLit "no arguments"]
    ) else (do
      pure .nil
    )
  let _ ← if (← binop .gt (← dispatch call (← var "args") "size" []) (← lit 2)).truthy then (do
      call "__sr_exit" [← lit 2]
    ) else (do
      pure .nil
    )
  dispatch call (← var "args") "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «check_eq» (call : Callee) : denote call EarlyExit.«check».body = «check» call := by
  simp only [EarlyExit.«check», «check», denote_unfold] <;> rfl

/-- `def status_of(args)` を翻訳した Lean のコード（引数はローカル変数 `args`）。 -/
def «status_of» (call : Callee) : RubyM Value := do
  rescueM (do
    interp [← strLit "ok ", ← call "check" [← var "args"]]
  ) [{ classes := ["StandardError"], var := none }, { classes := ["SystemExit"], var := some (.var "e") }] [
    (do
      strLit "not here"
    ),
    (do
      interp [← dispatch call .nil "%conv" [← strLit "%class", ← var "e"], ← strLit " ", ← dispatch call (← call "__sr_error_of_status" [← var "e"]) "status" [], ← strLit " ", ← dispatch call (← call "__sr_error_of_success_p" [← var "e"]) "success?" [], ← strLit " ", ← dispatch call (← var "e") "message" []]
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «status_of_eq» (call : Callee) : denote call EarlyExit.«status_of».body = «status_of» call := by
  simp only [EarlyExit.«status_of», «status_of», denote_unfold] <;> rfl

/-- `class Finished__sr_error` の `def __sr_error()` を翻訳した Lean のコード。 -/
def Finished__sr_error.«__sr_error» (call : Callee) : RubyM Value := do
  call "__sr_error_with" [← dispatch call .nil "%conv" [← strLit "%class_new", ← dispatch call .nil "%conv" [← strLit "%class_const", ← strLit "Finished"], ← dispatch call (← selfVal) "__sr_error_text" []], ← selfVal]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Finished__sr_error.«__sr_error_eq» (call : Callee) : denote call EarlyExit.Finished__sr_error.«__sr_error».body = Finished__sr_error.«__sr_error» call := by
  simp only [EarlyExit.Finished__sr_error.«__sr_error», Finished__sr_error.«__sr_error», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Finished__sr_error` の `def __sr_error_name()` を翻訳した Lean のコード。 -/
def Finished__sr_error.«__sr_error_name» (call : Callee) : RubyM Value := do
  strLit "Finished"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Finished__sr_error.«__sr_error_name_eq» (call : Callee) : denote call EarlyExit.Finished__sr_error.«__sr_error_name».body = Finished__sr_error.«__sr_error_name» call := by
  simp only [EarlyExit.Finished__sr_error.«__sr_error_name», Finished__sr_error.«__sr_error_name», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EarlyExit.Code
