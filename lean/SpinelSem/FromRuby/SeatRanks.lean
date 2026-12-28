-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/seat_ranks.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.SeatRanks

open SpinelSem

/-- `module Priced` の `def yen()` -/
def Priced.«yen» : MethodDef where
  name := "yen"
  params := []
  body := (.ivar "@yen")

/-- `module Priced` -/
def «Priced» : ClassDef where
  name := "Priced"
  members := [.defn Priced.«yen»]
  isModule := true

/-- `module Seats` -/
def «Seats» : ClassDef where
  name := "Seats"
  members := []
  isModule := true

/-- `class Seats__sr_Rank` の `def initialize(yen)` -/
def Seats__sr_Rank.«initialize» : MethodDef where
  name := "initialize"
  params := ["yen"]
  body := (.ivarSet "@yen" (.var "yen"))

/-- `class Seats__sr_Rank` の `def total(base)` -/
def Seats__sr_Rank.«total» : MethodDef where
  name := "total"
  params := ["base"]
  body := (.binop .add (.var "base") (.send .self "yen" []))

/-- `class Seats__sr_Rank` -/
def «Seats__sr_Rank» : ClassDef where
  name := "Seats__sr_Rank"
  members := [.defn Seats__sr_Rank.«initialize», .defn Seats__sr_Rank.«total»]
  includes := ["Priced"]

/-- `module Meals` の `def self.menu()` -/
def Meals.«self.menu» : MethodDef where
  name := "menu"
  params := []
  body := (.raiseC "NameError" (.str "uninitialized constant Meals::Rank"))

/-- `module Meals` -/
def «Meals» : ClassDef where
  name := "Meals"
  members := []
  isModule := true
  smethods := [Meals.«self.menu»]

/-- `tests/programs/seat_ranks.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Priced»,
  .classDef «Seats»,
  .classDef «Seats__sr_Rank»,
  .expr (.constSet "Seats__sr_Rank__sr_NONE" (.new "Seats__sr_Rank" [(.int 0)])),
  .expr (.constSet "Seats__sr_Rank__sr_GREEN" (.new "Seats__sr_Rank" [(.int 1000)])),
  .classDef «Meals»,
  .expr (.puts [(.send (.send (.send (.const "Seats__sr_Rank__sr_NONE") "total" [(.int 500)]) "inspect" []) "gsub" [(.str "__sr_"), (.str "::")])]),
  .expr (.puts [(.send (.send (.send (.const "Seats__sr_Rank__sr_GREEN") "total" [(.int 500)]) "inspect" []) "gsub" [(.str "__sr_"), (.str "::")])]),
  .expr (.puts [(.send (.send (.send .nil "%conv" [(.str "%class_const"), (.str "Seats__sr_Rank")]) "to_s" []) "gsub" [(.str "__sr_"), (.str "::")])]),
  .expr (.rescue (.puts [(.send (.send (.call "Meals.menu" []) "inspect" []) "gsub" [(.str "__sr_"), (.str "::")])]) [{ classes := ["NameError"], var := some (.var "e") }] [(.puts [(.send (.send (.var "e") "message" []) "gsub" [(.str "__sr_"), (.str "::")])])])]

end SpinelSem.FromRuby.SeatRanks

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.SeatRanks.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `module Priced` の `def yen()` を翻訳した Lean のコード。 -/
def Priced.«yen» (call : Callee) : RubyM Value := do
  ivar "@yen"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Priced.«yen_eq» (call : Callee) : denote call SeatRanks.Priced.«yen».body = Priced.«yen» call := by
  simp only [SeatRanks.Priced.«yen», Priced.«yen», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Seats__sr_Rank` の `def initialize(yen)` を翻訳した Lean のコード。 -/
def Seats__sr_Rank.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@yen" (← var "yen")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Seats__sr_Rank.«initialize_eq» (call : Callee) : denote call SeatRanks.Seats__sr_Rank.«initialize».body = Seats__sr_Rank.«initialize» call := by
  simp only [SeatRanks.Seats__sr_Rank.«initialize», Seats__sr_Rank.«initialize», denote_unfold] <;> rfl

/-- `class Seats__sr_Rank` の `def total(base)` を翻訳した Lean のコード。 -/
def Seats__sr_Rank.«total» (call : Callee) : RubyM Value := do
  binop .add (← var "base") (← dispatch call (← selfVal) "yen" [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Seats__sr_Rank.«total_eq» (call : Callee) : denote call SeatRanks.Seats__sr_Rank.«total».body = Seats__sr_Rank.«total» call := by
  simp only [SeatRanks.Seats__sr_Rank.«total», Seats__sr_Rank.«total», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `module Meals` の `def self.menu()` を翻訳した Lean のコード。 -/
def Meals.«self.menu» (call : Callee) : RubyM Value := do
  raiseCM "NameError" (← strLit "uninitialized constant Meals::Rank")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Meals.«self.menu_eq» (call : Callee) : denote call SeatRanks.Meals.«self.menu».body = Meals.«self.menu» call := by
  simp only [SeatRanks.Meals.«self.menu», Meals.«self.menu», denote_unfold] <;> rfl

end SpinelSem.FromRuby.SeatRanks.Code
