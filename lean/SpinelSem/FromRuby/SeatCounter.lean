-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/seat_counter.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.SeatCounter

open SpinelSem

/-- `class SeatCounter` の `def initialize(left)` -/
def SeatCounter.«initialize» : MethodDef where
  name := "initialize"
  params := ["left"]
  body := (.ivarSet "@left" (.var "left"))

/-- `class SeatCounter` の `def left()` -/
def SeatCounter.«left» : MethodDef where
  name := "left"
  params := []
  body := (.ivar "@left")

/-- `class SeatCounter` の `def left=(value)` -/
def SeatCounter.«left=» : MethodDef where
  name := "left="
  params := ["value"]
  body := (.seq (.ivarSet "@left" (.ite (.binop .lt (.var "value") (.int 0)) (.int 0) (.var "value"))) (.sym "stored"))

/-- `class SeatCounter` の `def __sr_name_Integer(text)` -/
def SeatCounter.«__sr_name_Integer» : MethodDef where
  name := "__sr_name_Integer"
  params := ["text"]
  body := (.interp [(.str "seat "), (.var "text")])

/-- `class SeatCounter` の `def label()` -/
def SeatCounter.«label» : MethodDef where
  name := "label"
  params := []
  body := (.send .self "__sr_name_Integer" [(.str "7")])

/-- `class SeatCounter` -/
def «SeatCounter» : ClassDef where
  name := "SeatCounter"
  members := [.defn SeatCounter.«initialize», .defn SeatCounter.«left», .defn SeatCounter.«left=», .defn SeatCounter.«__sr_name_Integer», .defn SeatCounter.«label»]

/-- `def take(counter, n)` -/
def «take» : MethodDef where
  name := "take"
  params := ["counter", "n"]
  body := (.seq (.assign "__sr_1" (.var "counter")) (.seq (.assign "%asgn1r" (.var "__sr_1")) (.seq (.assign "%asgn1v" (.binop .sub (.send (.var "__sr_1") "left" []) (.var "n"))) (.seq (.send (.var "%asgn1r") "left=" [(.var "%asgn1v")]) (.var "%asgn1v")))))

/-- `tests/programs/seat_counter.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «SeatCounter»,
  .defn «take»,
  .expr (.assign "counter" (.new "SeatCounter" [(.int 5)])),
  .expr (.pOut [(.call "take" [(.var "counter"), (.int 3)]), (.send (.var "counter") "left" [])]),
  .expr (.pOut [(.call "take" [(.var "counter"), (.int 4)]), (.send (.var "counter") "left" [])]),
  .expr (.pOut [(.send (.var "counter") "label" []), (.send .nil "%conv" [(.str "Integer"), (.str "7")])]),
  .expr (.rescue (.seq (.var "counter") (.raiseC "NoMethodError" (.str "undefined method 'reserve' for main"))) [{ classes := ["NoMethodError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])])]

end SpinelSem.FromRuby.SeatCounter

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.SeatCounter.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class SeatCounter` の `def initialize(left)` を翻訳した Lean のコード。 -/
def SeatCounter.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@left" (← var "left")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem SeatCounter.«initialize_eq» (call : Callee) : denote call SeatCounter.SeatCounter.«initialize».body = SeatCounter.«initialize» call := by
  simp only [SeatCounter.SeatCounter.«initialize», SeatCounter.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class SeatCounter` の `def left()` を翻訳した Lean のコード。 -/
def SeatCounter.«left» (call : Callee) : RubyM Value := do
  ivar "@left"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem SeatCounter.«left_eq» (call : Callee) : denote call SeatCounter.SeatCounter.«left».body = SeatCounter.«left» call := by
  simp only [SeatCounter.SeatCounter.«left», SeatCounter.«left», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class SeatCounter` の `def left=(value)` を翻訳した Lean のコード。 -/
def SeatCounter.«left=» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@left" (← (if (← binop .lt (← var "value") (← lit 0)).truthy then (do lit 0) else (do var "value")))
  symLit "stored"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem SeatCounter.«left=_eq» (call : Callee) : denote call SeatCounter.SeatCounter.«left=».body = SeatCounter.«left=» call := by
  simp only [SeatCounter.SeatCounter.«left=», SeatCounter.«left=», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class SeatCounter` の `def __sr_name_Integer(text)` を翻訳した Lean のコード。 -/
def SeatCounter.«__sr_name_Integer» (call : Callee) : RubyM Value := do
  interp [← strLit "seat ", ← var "text"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem SeatCounter.«__sr_name_Integer_eq» (call : Callee) : denote call SeatCounter.SeatCounter.«__sr_name_Integer».body = SeatCounter.«__sr_name_Integer» call := by
  simp only [SeatCounter.SeatCounter.«__sr_name_Integer», SeatCounter.«__sr_name_Integer», denote_unfold] <;> rfl

/-- `class SeatCounter` の `def label()` を翻訳した Lean のコード。 -/
def SeatCounter.«label» (call : Callee) : RubyM Value := do
  dispatch call (← selfVal) "__sr_name_Integer" [← strLit "7"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem SeatCounter.«label_eq» (call : Callee) : denote call SeatCounter.SeatCounter.«label».body = SeatCounter.«label» call := by
  simp only [SeatCounter.SeatCounter.«label», SeatCounter.«label», denote_unfold] <;> rfl

/-- `def take(counter, n)` を翻訳した Lean のコード（引数はローカル変数 `counter`, `n`）。 -/
def «take» (call : Callee) : RubyM Value := do
  let _ ← assign "__sr_1" (← var "counter")
  let _ ← assign "%asgn1r" (← var "__sr_1")
  let _ ← assign "%asgn1v" (← binop .sub (← dispatch call (← var "__sr_1") "left" []) (← var "n"))
  let _ ← dispatch call (← var "%asgn1r") "left=" [← var "%asgn1v"]
  var "%asgn1v"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «take_eq» (call : Callee) : denote call SeatCounter.«take».body = «take» call := by
  simp only [SeatCounter.«take», «take», denote_unfold] <;> rfl

end SpinelSem.FromRuby.SeatCounter.Code
