-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/seat_records.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.SeatRecords

open SpinelSem

/-- `Seat = Struct.new(:row, :number)` -/
def «Seat» : ClassDef where
  name := "Seat"
  members := []
  struct := some ["row", "number"]

/-- `Ticket = Data.define(:seat, :price)` -/
def «Ticket» : ClassDef where
  name := "Ticket"
  members := []
  struct := some ["seat", "price"]
  data := true

/-- `class Shelf` の `def initialize(low, high)` -/
def Shelf.«initialize» : MethodDef where
  name := "initialize"
  params := ["low", "high"]
  body := (.seq (.ivarSet "@low" (.var "low")) (.ivarSet "@high" (.var "high")))

/-- `class Shelf` の `def each()` -/
def Shelf.«each» : MethodDef where
  name := "each"
  params := []
  body := (.seq (.yield [(.ivar "@low")]) (.seq (.yield [(.ivar "@high")]) .self))

/-- `class Shelf` -/
def «Shelf» : ClassDef where
  name := "Shelf"
  members := [.defn Shelf.«initialize», .defn Shelf.«each», .writer "%frozen"]
  includes := ["Enumerable"]

/-- `def same_ticket?(price, other)` -/
def «same_ticket?» : MethodDef where
  name := "same_ticket?"
  params := ["price", "other"]
  body := (.send (.new "Ticket" [(.int 1), (.var "price")]) "eql?" [(.new "Ticket" [(.int 1), (.var "other")])])

/-- `def ends(row, number)` -/
def «ends» : MethodDef where
  name := "ends"
  params := ["row", "number"]
  body := (.send (.new "Seat" [(.var "row"), (.var "number")]) "values_at" [(.int 0), (.int (-1))])

/-- `tests/programs/seat_records.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Seat»,
  .classDef «Ticket»,
  .classDef «Shelf»,
  .defn «same_ticket?»,
  .defn «ends»,
  .expr (.pOut [(.call "same_ticket?" [(.int 300), (.int 300)]), (.call "same_ticket?" [(.int 300), (.float 3000 (-1))])]),
  .expr (.pOut [(.call "ends" [(.int 4), (.int 12)])]),
  .expr (.pOut [(.send (.new "Shelf" [(.int 3), (.int 40)]) "grep" [(.range (.int 1) (.int 10) false)]), (.send (.new "Shelf" [(.int 3), (.int 40)]) "grep_v" [(.range (.int 1) (.int 10) false)])]),
  .expr (.pOut [(.send (.new "Seat" [(.int 1), (.int 2)]) "===" [(.new "Seat" [(.int 1), (.int 2)])]), (.send (.new "Seat" [(.int 1), (.int 2)]) "<=>" [(.new "Seat" [(.int 1), (.int 3)])])])]

end SpinelSem.FromRuby.SeatRecords

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.SeatRecords.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Shelf` の `def initialize(low, high)` を翻訳した Lean のコード。 -/
def Shelf.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@low" (← var "low")
  ivarSet "@high" (← var "high")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Shelf.«initialize_eq» (call : Callee) : denote call SeatRecords.Shelf.«initialize».body = Shelf.«initialize» call := by
  simp only [SeatRecords.Shelf.«initialize», Shelf.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Shelf` の `def each()` を翻訳した Lean のコード。 -/
def Shelf.«each» (call : Callee) : RubyM Value := do
  let _ ← yieldM [← ivar "@low"]
  let _ ← yieldM [← ivar "@high"]
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Shelf.«each_eq» (call : Callee) : denote call SeatRecords.Shelf.«each».body = Shelf.«each» call := by
  simp only [SeatRecords.Shelf.«each», Shelf.«each», denote_unfold] <;> rfl

/-- `def same_ticket?(price, other)` を翻訳した Lean のコード（引数はローカル変数 `price`, `other`）。 -/
def «same_ticket?» (call : Callee) : RubyM Value := do
  dispatch call (← newObj call "Ticket" [← lit 1, ← var "price"]) "eql?" [← newObj call "Ticket" [← lit 1, ← var "other"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «same_ticket?_eq» (call : Callee) : denote call SeatRecords.«same_ticket?».body = «same_ticket?» call := by
  simp only [SeatRecords.«same_ticket?», «same_ticket?», denote_unfold] <;> rfl

/-- `def ends(row, number)` を翻訳した Lean のコード（引数はローカル変数 `row`, `number`）。 -/
def «ends» (call : Callee) : RubyM Value := do
  dispatch call (← newObj call "Seat" [← var "row", ← var "number"]) "values_at" [← lit 0, ← lit (-1)]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ends_eq» (call : Callee) : denote call SeatRecords.«ends».body = «ends» call := by
  simp only [SeatRecords.«ends», «ends», denote_unfold] <;> rfl

end SpinelSem.FromRuby.SeatRecords.Code
