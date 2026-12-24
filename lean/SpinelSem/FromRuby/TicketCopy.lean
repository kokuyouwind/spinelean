-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/ticket_copy.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.TicketCopy

open SpinelSem

/-- `def __sr_dup_of(x)` -/
def «__sr_dup_of» : MethodDef where
  name := "__sr_dup_of"
  params := ["x"]
  body := (.seq (.ite (.isA (.var "x") "Ticket") (.ret (.send (.var "x") "__sr_copy_dup" [])) .nil) (.seq (.ite (.orOp (.orOp (.orOp (.orOp (.isA (.var "x") "NilClass") (.isA (.var "x") "TrueClass")) (.isA (.var "x") "FalseClass")) (.isA (.var "x") "Numeric")) (.isA (.var "x") "Symbol")) (.ret (.var "x")) .nil) (.send (.var "x") "dup" [])))

/-- `class Ticket` の `def __sr_iv_seat(v)` -/
def Ticket.«__sr_iv_seat» : MethodDef where
  name := "__sr_iv_seat"
  params := ["v"]
  body := (.ivarSet "@seat" (.var "v"))

/-- `class Ticket` の `def __sr_iv_copies(v)` -/
def Ticket.«__sr_iv_copies» : MethodDef where
  name := "__sr_iv_copies"
  params := ["v"]
  body := (.ivarSet "@copies" (.var "v"))

/-- `class Ticket` の `def __sr_copy_dup()` -/
def Ticket.«__sr_copy_dup» : MethodDef where
  name := "__sr_copy_dup"
  params := []
  body := (.seq (.assign "t" (.send (.send .nil "%conv" [(.str "%class"), .self]) "__sr_allocate" [])) (.seq (.send (.var "t") "__sr_iv_seat" [(.ivar "@seat")]) (.seq (.send (.var "t") "__sr_iv_copies" [(.ivar "@copies")]) (.seq (.send (.var "t") "__sr_init_copy" [.self]) (.var "t")))))

/-- `class Ticket` の `def initialize(seat)` -/
def Ticket.«initialize» : MethodDef where
  name := "initialize"
  params := ["seat"]
  body := (.ite (.send (.const "$__sr_bare") "[]" [(.int 0)]) .nil (.seq (.ivarSet "@seat" (.var "seat")) (.ivarSet "@copies" (.int 0))))

/-- `class Ticket` の `def __sr_init_copy(other)` -/
def Ticket.«__sr_init_copy» : MethodDef where
  name := "__sr_init_copy"
  params := ["other"]
  body := (.ivarSet "@copies" (.binop .add (.send (.var "other") "copies" []) (.int 1)))

/-- `class Ticket` の `def self.__sr_make()` -/
def Ticket.«self.__sr_make» : MethodDef where
  name := "__sr_make"
  params := []
  body := (.seq (.send (.const "$__sr_bare") "[]=" [(.int 0), (.bool true)]) (.seq (.assign "__sr_1" (.new "Ticket" [.nil])) (.seq (.send (.const "$__sr_bare") "[]=" [(.int 0), (.bool false)]) (.var "__sr_1"))))

/-- `class Ticket` の `def self.__sr_allocate()` -/
def Ticket.«self.__sr_allocate» : MethodDef where
  name := "__sr_allocate"
  params := []
  body := (.call "Ticket.__sr_make" [])

/-- `class Ticket` -/
def «Ticket» : ClassDef where
  name := "Ticket"
  members := [.defn Ticket.«__sr_iv_seat», .defn Ticket.«__sr_iv_copies», .defn Ticket.«__sr_copy_dup», .reader "seat", .writer "seat", .reader "copies", .defn Ticket.«initialize», .defn Ticket.«__sr_init_copy»]
  smethods := [Ticket.«self.__sr_make», Ticket.«self.__sr_allocate»]

/-- `def moved(ticket, seat)` -/
def «moved» : MethodDef where
  name := "moved"
  params := ["ticket", "seat"]
  body := (.seq (.assign "copy" (.call "__sr_dup_of" [(.var "ticket")])) (.seq (.send (.var "copy") "seat=" [(.var "seat")]) (.var "copy")))

/-- `def new_seat(from, to)` -/
def «new_seat» : MethodDef where
  name := "new_seat"
  params := ["from", "to"]
  body := (.send (.call "moved" [(.new "Ticket" [(.var "from")]), (.var "to")]) "seat" [])

/-- `def old_seat(from, to)` -/
def «old_seat» : MethodDef where
  name := "old_seat"
  params := ["from", "to"]
  body := (.seq (.assign "ticket" (.new "Ticket" [(.var "from")])) (.seq (.call "moved" [(.var "ticket"), (.var "to")]) (.send (.var "ticket") "seat" [])))

/-- `def copies_of(seat, to)` -/
def «copies_of» : MethodDef where
  name := "copies_of"
  params := ["seat", "to"]
  body := (.send (.call "moved" [(.new "Ticket" [(.var "seat")]), (.var "to")]) "copies" [])

/-- `tests/programs/ticket_copy.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__sr_dup_of»,
  .classDef «Ticket»,
  .defn «moved»,
  .defn «new_seat»,
  .defn «old_seat»,
  .defn «copies_of»,
  .expr (.seq (.constSet "$__sr_bare" (.arr [.nil])) (.pOut [(.call "new_seat" [(.int 12), (.int 30)]), (.call "old_seat" [(.int 12), (.int 30)]), (.call "copies_of" [(.int 12), (.int 30)])]))]

end SpinelSem.FromRuby.TicketCopy

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.TicketCopy.Code

open SpinelSem

/-- `def __sr_dup_of(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «__sr_dup_of» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "Ticket" (← var "x")).truthy then (do
      returnM (← dispatch call (← var "x") "__sr_copy_dup" [])
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do orM (do orM (do orM (do isAM "NilClass" (← var "x")) (do isAM "TrueClass" (← var "x"))) (do isAM "FalseClass" (← var "x"))) (do isAM "Numeric" (← var "x"))) (do isAM "Symbol" (← var "x"))).truthy then (do
      returnM (← var "x")
    ) else (do
      pure .nil
    )
  dispatch call (← var "x") "dup" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_dup_of_eq» (call : Callee) : denote call TicketCopy.«__sr_dup_of».body = «__sr_dup_of» call := by
  simp only [TicketCopy.«__sr_dup_of», «__sr_dup_of», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Ticket` の `def __sr_iv_seat(v)` を翻訳した Lean のコード。 -/
def Ticket.«__sr_iv_seat» (call : Callee) : RubyM Value := do
  ivarSet "@seat" (← var "v")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Ticket.«__sr_iv_seat_eq» (call : Callee) : denote call TicketCopy.Ticket.«__sr_iv_seat».body = Ticket.«__sr_iv_seat» call := by
  simp only [TicketCopy.Ticket.«__sr_iv_seat», Ticket.«__sr_iv_seat», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Ticket` の `def __sr_iv_copies(v)` を翻訳した Lean のコード。 -/
def Ticket.«__sr_iv_copies» (call : Callee) : RubyM Value := do
  ivarSet "@copies" (← var "v")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Ticket.«__sr_iv_copies_eq» (call : Callee) : denote call TicketCopy.Ticket.«__sr_iv_copies».body = Ticket.«__sr_iv_copies» call := by
  simp only [TicketCopy.Ticket.«__sr_iv_copies», Ticket.«__sr_iv_copies», denote_unfold] <;> rfl

/-- `class Ticket` の `def __sr_copy_dup()` を翻訳した Lean のコード。 -/
def Ticket.«__sr_copy_dup» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← dispatch call (← dispatch call .nil "%conv" [← strLit "%class", ← selfVal]) "__sr_allocate" [])
  let _ ← dispatch call (← var "t") "__sr_iv_seat" [← ivar "@seat"]
  let _ ← dispatch call (← var "t") "__sr_iv_copies" [← ivar "@copies"]
  let _ ← dispatch call (← var "t") "__sr_init_copy" [← selfVal]
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Ticket.«__sr_copy_dup_eq» (call : Callee) : denote call TicketCopy.Ticket.«__sr_copy_dup».body = Ticket.«__sr_copy_dup» call := by
  simp only [TicketCopy.Ticket.«__sr_copy_dup», Ticket.«__sr_copy_dup», denote_unfold] <;> rfl

/-- `class Ticket` の `def initialize(seat)` を翻訳した Lean のコード。 -/
def Ticket.«initialize» (call : Callee) : RubyM Value := do
  if (← dispatch call (← constM "$__sr_bare") "[]" [← lit 0]).truthy then
    pure .nil
  else
    let _ ← ivarSet "@seat" (← var "seat")
    ivarSet "@copies" (← lit 0)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Ticket.«initialize_eq» (call : Callee) : denote call TicketCopy.Ticket.«initialize».body = Ticket.«initialize» call := by
  simp only [TicketCopy.Ticket.«initialize», Ticket.«initialize», denote_unfold] <;> rfl

/-- `class Ticket` の `def __sr_init_copy(other)` を翻訳した Lean のコード。 -/
def Ticket.«__sr_init_copy» (call : Callee) : RubyM Value := do
  ivarSet "@copies" (← binop .add (← dispatch call (← var "other") "copies" []) (← lit 1))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Ticket.«__sr_init_copy_eq» (call : Callee) : denote call TicketCopy.Ticket.«__sr_init_copy».body = Ticket.«__sr_init_copy» call := by
  simp only [TicketCopy.Ticket.«__sr_init_copy», Ticket.«__sr_init_copy», denote_unfold] <;> rfl

/-- `class Ticket` の `def self.__sr_make()` を翻訳した Lean のコード。 -/
def Ticket.«self.__sr_make» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← constM "$__sr_bare") "[]=" [← lit 0, (.bool true)]
  let _ ← assign "__sr_1" (← newObj call "Ticket" [.nil])
  let _ ← dispatch call (← constM "$__sr_bare") "[]=" [← lit 0, (.bool false)]
  var "__sr_1"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Ticket.«self.__sr_make_eq» (call : Callee) : denote call TicketCopy.Ticket.«self.__sr_make».body = Ticket.«self.__sr_make» call := by
  simp only [TicketCopy.Ticket.«self.__sr_make», Ticket.«self.__sr_make», denote_unfold] <;> rfl

/-- `class Ticket` の `def self.__sr_allocate()` を翻訳した Lean のコード。 -/
def Ticket.«self.__sr_allocate» (call : Callee) : RubyM Value := do
  call "Ticket.__sr_make" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Ticket.«self.__sr_allocate_eq» (call : Callee) : denote call TicketCopy.Ticket.«self.__sr_allocate».body = Ticket.«self.__sr_allocate» call := by
  simp only [TicketCopy.Ticket.«self.__sr_allocate», Ticket.«self.__sr_allocate», denote_unfold] <;> rfl

/-- `def moved(ticket, seat)` を翻訳した Lean のコード（引数はローカル変数 `ticket`, `seat`）。 -/
def «moved» (call : Callee) : RubyM Value := do
  let _ ← assign "copy" (← call "__sr_dup_of" [← var "ticket"])
  let _ ← dispatch call (← var "copy") "seat=" [← var "seat"]
  var "copy"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «moved_eq» (call : Callee) : denote call TicketCopy.«moved».body = «moved» call := by
  simp only [TicketCopy.«moved», «moved», denote_unfold] <;> rfl

/-- `def new_seat(from, to)` を翻訳した Lean のコード（引数はローカル変数 `from`, `to`）。 -/
def «new_seat» (call : Callee) : RubyM Value := do
  dispatch call (← call "moved" [← newObj call "Ticket" [← var "from"], ← var "to"]) "seat" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «new_seat_eq» (call : Callee) : denote call TicketCopy.«new_seat».body = «new_seat» call := by
  simp only [TicketCopy.«new_seat», «new_seat», denote_unfold] <;> rfl

/-- `def old_seat(from, to)` を翻訳した Lean のコード（引数はローカル変数 `from`, `to`）。 -/
def «old_seat» (call : Callee) : RubyM Value := do
  let _ ← assign "ticket" (← newObj call "Ticket" [← var "from"])
  let _ ← call "moved" [← var "ticket", ← var "to"]
  dispatch call (← var "ticket") "seat" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «old_seat_eq» (call : Callee) : denote call TicketCopy.«old_seat».body = «old_seat» call := by
  simp only [TicketCopy.«old_seat», «old_seat», denote_unfold] <;> rfl

/-- `def copies_of(seat, to)` を翻訳した Lean のコード（引数はローカル変数 `seat`, `to`）。 -/
def «copies_of» (call : Callee) : RubyM Value := do
  dispatch call (← call "moved" [← newObj call "Ticket" [← var "seat"], ← var "to"]) "copies" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «copies_of_eq» (call : Callee) : denote call TicketCopy.«copies_of».body = «copies_of» call := by
  simp only [TicketCopy.«copies_of», «copies_of», denote_unfold] <;> rfl

end SpinelSem.FromRuby.TicketCopy.Code
