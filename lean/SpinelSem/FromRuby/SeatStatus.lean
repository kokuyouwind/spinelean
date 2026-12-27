-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/seat_status.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.SeatStatus

open SpinelSem

/-- `class BookingError < StandardError` -/
def «BookingError» : ClassDef where
  name := "BookingError"
  members := []
  parent := some "StandardError"

/-- `class SeatError < BookingError` -/
def «SeatError» : ClassDef where
  name := "SeatError"
  members := []
  parent := some "BookingError"

/-- `class FullError < SeatError` -/
def «FullError» : ClassDef where
  name := "FullError"
  members := []
  parent := some "SeatError"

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

/-- `def __sr_error_of_code(r)` -/
def «__sr_error_of_code» : MethodDef where
  name := "__sr_error_of_code"
  params := ["r"]
  body := (.ite (.isA (.var "r") "BookingError") (.call "__sr_error_body" [(.var "r")]) (.ite (.isA (.var "r") "Exception") (.raiseC "NoMethodError" (.interp [(.str "undefined method 'code' for an instance of "), (.send (.send .nil "%conv" [(.str "%class"), (.var "r")]) "name" [])])) (.var "r")))

/-- `class BookingError__sr_error` の `def __sr_error()` -/
def BookingError__sr_error.«__sr_error» : MethodDef where
  name := "__sr_error"
  params := []
  body := (.call "__sr_error_with" [(.send .nil "%conv" [(.str "%class_new"), (.send .nil "%conv" [(.str "%class_const"), (.str "BookingError")]), (.send .self "__sr_error_text" [])]), .self])

/-- `class BookingError__sr_error` の `def __sr_error_name()` -/
def BookingError__sr_error.«__sr_error_name» : MethodDef where
  name := "__sr_error_name"
  params := []
  body := (.str "BookingError")

/-- `class BookingError__sr_error` の `def code()` -/
def BookingError__sr_error.«code» : MethodDef where
  name := "code"
  params := []
  body := (.int 409)

/-- `class BookingError__sr_error < Exception__sr_error` -/
def «BookingError__sr_error» : ClassDef where
  name := "BookingError__sr_error"
  members := [.defn BookingError__sr_error.«__sr_error», .defn BookingError__sr_error.«__sr_error_name», .defn BookingError__sr_error.«code»]
  parent := some "Exception__sr_error"

/-- `class SeatError__sr_error` の `def __sr_error()` -/
def SeatError__sr_error.«__sr_error» : MethodDef where
  name := "__sr_error"
  params := []
  body := (.call "__sr_error_with" [(.send .nil "%conv" [(.str "%class_new"), (.send .nil "%conv" [(.str "%class_const"), (.str "SeatError")]), (.send .self "__sr_error_text" [])]), .self])

/-- `class SeatError__sr_error` の `def __sr_error_name()` -/
def SeatError__sr_error.«__sr_error_name» : MethodDef where
  name := "__sr_error_name"
  params := []
  body := (.str "SeatError")

/-- `class SeatError__sr_error < BookingError__sr_error` -/
def «SeatError__sr_error» : ClassDef where
  name := "SeatError__sr_error"
  members := [.defn SeatError__sr_error.«__sr_error», .defn SeatError__sr_error.«__sr_error_name»]
  parent := some "BookingError__sr_error"

/-- `class FullError__sr_error` の `def __sr_error()` -/
def FullError__sr_error.«__sr_error» : MethodDef where
  name := "__sr_error"
  params := []
  body := (.call "__sr_error_with" [(.send .nil "%conv" [(.str "%class_new"), (.send .nil "%conv" [(.str "%class_const"), (.str "FullError")]), (.send .self "__sr_error_text" [])]), .self])

/-- `class FullError__sr_error` の `def __sr_error_name()` -/
def FullError__sr_error.«__sr_error_name» : MethodDef where
  name := "__sr_error_name"
  params := []
  body := (.str "FullError")

/-- `class FullError__sr_error < SeatError__sr_error` -/
def «FullError__sr_error» : ClassDef where
  name := "FullError__sr_error"
  members := [.defn FullError__sr_error.«__sr_error», .defn FullError__sr_error.«__sr_error_name»]
  parent := some "SeatError__sr_error"

/-- `def reserve(seats, wanted)` -/
def «reserve» : MethodDef where
  name := "reserve"
  params := ["seats", "wanted"]
  body := (.seq (.ite (.binop .gt (.var "wanted") (.var "seats")) (.raiseV (.send (.new "FullError__sr_error" [(.str "full")]) "__sr_error" [])) .nil) (.binop .sub (.var "seats") (.var "wanted")))

/-- `def status(seats, wanted)` -/
def «status» : MethodDef where
  name := "status"
  params := ["seats", "wanted"]
  body := (.rescue (.call "reserve" [(.var "seats"), (.var "wanted")]) [{ classes := ["BookingError"], var := some (.var "e") }] [(.send (.call "__sr_error_of_code" [(.var "e")]) "code" [])])

/-- `tests/programs/seat_status.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «BookingError»,
  .classDef «SeatError»,
  .classDef «FullError»,
  .classDef «Exception__sr_error»,
  .defn «__sr_error_with»,
  .defn «__sr_error_body»,
  .defn «__sr_error_of_code»,
  .classDef «BookingError__sr_error»,
  .classDef «SeatError__sr_error»,
  .classDef «FullError__sr_error»,
  .defn «reserve»,
  .defn «status»,
  .expr (.pOut [(.call "status" [(.int 5), (.int 2)]), (.call "status" [(.int 5), (.int 6)])]),
  .expr (.rescue (.call "reserve" [(.int 1), (.int 2)]) [{ classes := ["SeatError"], var := some (.var "e") }] [(.pOut [(.send .nil "%conv" [(.str "%class"), (.var "e")]), (.send (.var "e") "message" []), (.send (.call "__sr_error_of_code" [(.var "e")]) "code" [])])])]

end SpinelSem.FromRuby.SeatStatus

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.SeatStatus.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Exception__sr_error` の `def initialize(m = nil)` を翻訳した Lean のコード。 -/
def Exception__sr_error.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@__sr_error_text" (← var "m")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Exception__sr_error.«initialize_eq» (call : Callee) : denote call SeatStatus.Exception__sr_error.«initialize».body = Exception__sr_error.«initialize» call := by
  simp only [SeatStatus.Exception__sr_error.«initialize», Exception__sr_error.«initialize», denote_unfold] <;> rfl

/-- `class Exception__sr_error` の `def __sr_error_text()` を翻訳した Lean のコード。 -/
def Exception__sr_error.«__sr_error_text» (call : Callee) : RubyM Value := do
  if (← orM (do orM (do isAM "Float" (← ivar "@__sr_error_text")) (do isAM "TrueClass" (← ivar "@__sr_error_text"))) (do isAM "FalseClass" (← ivar "@__sr_error_text"))).truthy then
    dispatch call (← interp [← ivar "@__sr_error_text"]) "to_sym" []
  else
    ivar "@__sr_error_text"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Exception__sr_error.«__sr_error_text_eq» (call : Callee) : denote call SeatStatus.Exception__sr_error.«__sr_error_text».body = Exception__sr_error.«__sr_error_text» call := by
  simp only [SeatStatus.Exception__sr_error.«__sr_error_text», Exception__sr_error.«__sr_error_text», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Exception__sr_error` の `def __sr_error_name()` を翻訳した Lean のコード。 -/
def Exception__sr_error.«__sr_error_name» (call : Callee) : RubyM Value := do
  strLit ""

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Exception__sr_error.«__sr_error_name_eq» (call : Callee) : denote call SeatStatus.Exception__sr_error.«__sr_error_name».body = Exception__sr_error.«__sr_error_name» call := by
  simp only [SeatStatus.Exception__sr_error.«__sr_error_name», Exception__sr_error.«__sr_error_name», denote_unfold] <;> rfl

/-- `class Exception__sr_error` の `def message()` を翻訳した Lean のコード。 -/
def Exception__sr_error.«message» (call : Callee) : RubyM Value := do
  if (← isAM "NilClass" (← ivar "@__sr_error_text")).truthy then
    dispatch call (← selfVal) "__sr_error_name" []
  else
    interp [← ivar "@__sr_error_text"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Exception__sr_error.«message_eq» (call : Callee) : denote call SeatStatus.Exception__sr_error.«message».body = Exception__sr_error.«message» call := by
  simp only [SeatStatus.Exception__sr_error.«message», Exception__sr_error.«message», denote_unfold] <;> rfl

/-- `def __sr_error_with(e, s)` を翻訳した Lean のコード（引数はローカル変数 `e`, `s`）。 -/
def «__sr_error_with» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call .nil "%exc" [← strLit "catch", ← var "e", ← var "s"])
  var "e"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_error_with_eq» (call : Callee) : denote call SeatStatus.«__sr_error_with».body = «__sr_error_with» call := by
  simp only [SeatStatus.«__sr_error_with», «__sr_error_with», denote_unfold] <;> rfl

/-- `def __sr_error_body(e)` を翻訳した Lean のコード（引数はローカル変数 `e`）。 -/
def «__sr_error_body» (call : Callee) : RubyM Value := do
  dispatch call (← var "e") "cause" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_error_body_eq» (call : Callee) : denote call SeatStatus.«__sr_error_body».body = «__sr_error_body» call := by
  simp only [SeatStatus.«__sr_error_body», «__sr_error_body», denote_unfold] <;> rfl

/-- `def __sr_error_of_code(r)` を翻訳した Lean のコード（引数はローカル変数 `r`）。 -/
def «__sr_error_of_code» (call : Callee) : RubyM Value := do
  if (← isAM "BookingError" (← var "r")).truthy then
    call "__sr_error_body" [← var "r"]
  else
    if (← isAM "Exception" (← var "r")).truthy then
      raiseCM "NoMethodError" (← interp [← strLit "undefined method 'code' for an instance of ", ← dispatch call (← dispatch call .nil "%conv" [← strLit "%class", ← var "r"]) "name" []])
    else
      var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_error_of_code_eq» (call : Callee) : denote call SeatStatus.«__sr_error_of_code».body = «__sr_error_of_code» call := by
  simp only [SeatStatus.«__sr_error_of_code», «__sr_error_of_code», denote_unfold] <;> rfl

/-- `class BookingError__sr_error` の `def __sr_error()` を翻訳した Lean のコード。 -/
def BookingError__sr_error.«__sr_error» (call : Callee) : RubyM Value := do
  call "__sr_error_with" [← dispatch call .nil "%conv" [← strLit "%class_new", ← dispatch call .nil "%conv" [← strLit "%class_const", ← strLit "BookingError"], ← dispatch call (← selfVal) "__sr_error_text" []], ← selfVal]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem BookingError__sr_error.«__sr_error_eq» (call : Callee) : denote call SeatStatus.BookingError__sr_error.«__sr_error».body = BookingError__sr_error.«__sr_error» call := by
  simp only [SeatStatus.BookingError__sr_error.«__sr_error», BookingError__sr_error.«__sr_error», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class BookingError__sr_error` の `def __sr_error_name()` を翻訳した Lean のコード。 -/
def BookingError__sr_error.«__sr_error_name» (call : Callee) : RubyM Value := do
  strLit "BookingError"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem BookingError__sr_error.«__sr_error_name_eq» (call : Callee) : denote call SeatStatus.BookingError__sr_error.«__sr_error_name».body = BookingError__sr_error.«__sr_error_name» call := by
  simp only [SeatStatus.BookingError__sr_error.«__sr_error_name», BookingError__sr_error.«__sr_error_name», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class BookingError__sr_error` の `def code()` を翻訳した Lean のコード。 -/
def BookingError__sr_error.«code» (call : Callee) : RubyM Value := do
  lit 409

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem BookingError__sr_error.«code_eq» (call : Callee) : denote call SeatStatus.BookingError__sr_error.«code».body = BookingError__sr_error.«code» call := by
  simp only [SeatStatus.BookingError__sr_error.«code», BookingError__sr_error.«code», denote_unfold] <;> rfl

/-- `class SeatError__sr_error` の `def __sr_error()` を翻訳した Lean のコード。 -/
def SeatError__sr_error.«__sr_error» (call : Callee) : RubyM Value := do
  call "__sr_error_with" [← dispatch call .nil "%conv" [← strLit "%class_new", ← dispatch call .nil "%conv" [← strLit "%class_const", ← strLit "SeatError"], ← dispatch call (← selfVal) "__sr_error_text" []], ← selfVal]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem SeatError__sr_error.«__sr_error_eq» (call : Callee) : denote call SeatStatus.SeatError__sr_error.«__sr_error».body = SeatError__sr_error.«__sr_error» call := by
  simp only [SeatStatus.SeatError__sr_error.«__sr_error», SeatError__sr_error.«__sr_error», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class SeatError__sr_error` の `def __sr_error_name()` を翻訳した Lean のコード。 -/
def SeatError__sr_error.«__sr_error_name» (call : Callee) : RubyM Value := do
  strLit "SeatError"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem SeatError__sr_error.«__sr_error_name_eq» (call : Callee) : denote call SeatStatus.SeatError__sr_error.«__sr_error_name».body = SeatError__sr_error.«__sr_error_name» call := by
  simp only [SeatStatus.SeatError__sr_error.«__sr_error_name», SeatError__sr_error.«__sr_error_name», denote_unfold] <;> rfl

/-- `class FullError__sr_error` の `def __sr_error()` を翻訳した Lean のコード。 -/
def FullError__sr_error.«__sr_error» (call : Callee) : RubyM Value := do
  call "__sr_error_with" [← dispatch call .nil "%conv" [← strLit "%class_new", ← dispatch call .nil "%conv" [← strLit "%class_const", ← strLit "FullError"], ← dispatch call (← selfVal) "__sr_error_text" []], ← selfVal]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FullError__sr_error.«__sr_error_eq» (call : Callee) : denote call SeatStatus.FullError__sr_error.«__sr_error».body = FullError__sr_error.«__sr_error» call := by
  simp only [SeatStatus.FullError__sr_error.«__sr_error», FullError__sr_error.«__sr_error», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class FullError__sr_error` の `def __sr_error_name()` を翻訳した Lean のコード。 -/
def FullError__sr_error.«__sr_error_name» (call : Callee) : RubyM Value := do
  strLit "FullError"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FullError__sr_error.«__sr_error_name_eq» (call : Callee) : denote call SeatStatus.FullError__sr_error.«__sr_error_name».body = FullError__sr_error.«__sr_error_name» call := by
  simp only [SeatStatus.FullError__sr_error.«__sr_error_name», FullError__sr_error.«__sr_error_name», denote_unfold] <;> rfl

/-- `def reserve(seats, wanted)` を翻訳した Lean のコード（引数はローカル変数 `seats`, `wanted`）。 -/
def «reserve» (call : Callee) : RubyM Value := do
  let _ ← if (← binop .gt (← var "wanted") (← var "seats")).truthy then (do
      raiseVM (← dispatch call (← newObj call "FullError__sr_error" [← strLit "full"]) "__sr_error" [])
    ) else (do
      pure .nil
    )
  binop .sub (← var "seats") (← var "wanted")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «reserve_eq» (call : Callee) : denote call SeatStatus.«reserve».body = «reserve» call := by
  simp only [SeatStatus.«reserve», «reserve», denote_unfold] <;> rfl

/-- `def status(seats, wanted)` を翻訳した Lean のコード（引数はローカル変数 `seats`, `wanted`）。 -/
def «status» (call : Callee) : RubyM Value := do
  rescueM (do
    call "reserve" [← var "seats", ← var "wanted"]
  ) [{ classes := ["BookingError"], var := some (.var "e") }] [
    (do
      dispatch call (← call "__sr_error_of_code" [← var "e"]) "code" []
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «status_eq» (call : Callee) : denote call SeatStatus.«status».body = «status» call := by
  simp only [SeatStatus.«status», «status», denote_unfold] <;> rfl

end SpinelSem.FromRuby.SeatStatus.Code
