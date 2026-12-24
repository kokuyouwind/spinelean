-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/user_cmp_sort.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.UserCmpSort

open SpinelSem

/-- `class Money` の `def initialize(cents)` -/
def Money.«initialize» : MethodDef where
  name := "initialize"
  params := ["cents"]
  body := (.ivarSet "@cents" (.var "cents"))

/-- `class Money` の `def <=>(other)` -/
def Money.«<=>» : MethodDef where
  name := "<=>"
  params := ["other"]
  body := (.send (.send .self "cents" []) "<=>" [(.send (.var "other") "cents" [])])

/-- `class Money` -/
def «Money» : ClassDef where
  name := "Money"
  members := [.reader "cents", .defn Money.«initialize», .defn Money.«<=>»]
  includes := ["Comparable"]

/-- `class Version` の `def initialize(major, minor)` -/
def Version.«initialize» : MethodDef where
  name := "initialize"
  params := ["major", "minor"]
  body := (.seq (.ivarSet "@major" (.var "major")) (.ivarSet "@minor" (.var "minor")))

/-- `class Version` の `def <=>(other)` -/
def Version.«<=>» : MethodDef where
  name := "<=>"
  params := ["other"]
  body := (.seq (.assign "c" (.send (.send .self "major" []) "<=>" [(.send (.var "other") "major" [])])) (.ite (.opCall .eq (.var "c") (.int 0)) (.send (.send .self "minor" []) "<=>" [(.send (.var "other") "minor" [])]) (.var "c")))

/-- `class Version` の `def label()` -/
def Version.«label» : MethodDef where
  name := "label"
  params := []
  body := (.interp [(.send .self "major" []), (.str "."), (.send .self "minor" [])])

/-- `class Version` -/
def «Version» : ClassDef where
  name := "Version"
  members := [.reader "major", .reader "minor", .defn Version.«initialize», .defn Version.«<=>», .defn Version.«label»]

/-- `def cents_of(ms)` -/
def «cents_of» : MethodDef where
  name := "cents_of"
  params := ["ms"]
  body := (.sendBlock (.var "ms") "map" [] ["m"] ["m"] (.send (.var "m") "cents" []))

/-- `def cheapest(ms)` -/
def «cheapest» : MethodDef where
  name := "cheapest"
  params := ["ms"]
  body := (.send (.var "ms") "min" [])

/-- `class Loud` の `def initialize(n)` -/
def Loud.«initialize» : MethodDef where
  name := "initialize"
  params := ["n"]
  body := (.ivarSet "@n" (.var "n"))

/-- `class Loud` の `def <=>(other)` -/
def Loud.«<=>» : MethodDef where
  name := "<=>"
  params := ["other"]
  body := (.seq (.puts [(.interp [(.send .self "n" []), (.str " <=> "), (.send (.var "other") "n" [])])]) (.send (.send .self "n" []) "<=>" [(.send (.var "other") "n" [])]))

/-- `class Loud` -/
def «Loud» : ClassDef where
  name := "Loud"
  members := [.reader "n", .defn Loud.«initialize», .defn Loud.«<=>»]

/-- `tests/programs/user_cmp_sort.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Money»,
  .classDef «Version»,
  .defn «cents_of»,
  .defn «cheapest»,
  .expr (.assign "wallet" (.arr [(.new "Money" [(.int 300)]), (.new "Money" [(.int 150)]), (.new "Money" [(.int 299)]), (.new "Money" [(.int 5)])])),
  .expr (.pOut [(.call "cents_of" [(.send (.var "wallet") "sort" [])])]),
  .expr (.pOut [(.send (.call "cheapest" [(.var "wallet")]) "cents" [])]),
  .expr (.pOut [(.send (.send (.var "wallet") "max" []) "cents" [])]),
  .expr (.pOut [(.call "cents_of" [(.var "wallet")])]),
  .expr (.pOut [(.opCall .lt (.new "Money" [(.int 150)]) (.new "Money" [(.int 299)]))]),
  .expr (.pOut [(.send (.new "Money" [(.int 5)]) "between?" [(.new "Money" [(.int 1)]), (.new "Money" [(.int 9)])])]),
  .expr (.assign "vs" (.arr [(.new "Version" [(.int 1), (.int 10)]), (.new "Version" [(.int 0), (.int 9)]), (.new "Version" [(.int 1), (.int 2)])])),
  .expr (.puts [(.send (.sendBlock (.send (.var "vs") "sort" []) "map" [] ["v"] ["v"] (.send (.var "v") "label" [])) "join" [(.str " ")])]),
  .expr (.puts [(.send (.send (.var "vs") "min" []) "label" [])]),
  .expr (.puts [(.send (.send (.var "vs") "max" []) "label" [])]),
  .expr (.pOut [(.send (.send (.arr [(.new "Money" [(.int 7)])]) "sort" []) "size" [])]),
  .expr (.pOut [(.send (.send (.arr [(.new "Money" [(.int 7)])]) "%lit_min" []) "cents" [])]),
  .classDef «Loud»,
  .expr (.pOut [(.send (.send (.arr [(.new "Loud" [(.int 2)]), (.new "Loud" [(.int 3)]), (.new "Loud" [(.int 1)])]) "%lit_min" []) "n" [])]),
  .expr (.pOut [(.send (.send (.arr [(.new "Loud" [(.int 2)]), (.new "Loud" [(.int 3)]), (.new "Loud" [(.int 1)])]) "%lit_max" []) "n" [])])]

end SpinelSem.FromRuby.UserCmpSort

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.UserCmpSort.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Money` の `def initialize(cents)` を翻訳した Lean のコード。 -/
def Money.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@cents" (← var "cents")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Money.«initialize_eq» (call : Callee) : denote call UserCmpSort.Money.«initialize».body = Money.«initialize» call := by
  simp only [UserCmpSort.Money.«initialize», Money.«initialize», denote_unfold] <;> rfl

/-- `class Money` の `def <=>(other)` を翻訳した Lean のコード。 -/
def Money.«<=>» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← selfVal) "cents" []) "<=>" [← dispatch call (← var "other") "cents" []]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Money.«<=>_eq» (call : Callee) : denote call UserCmpSort.Money.«<=>».body = Money.«<=>» call := by
  simp only [UserCmpSort.Money.«<=>», Money.«<=>», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Version` の `def initialize(major, minor)` を翻訳した Lean のコード。 -/
def Version.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@major" (← var "major")
  ivarSet "@minor" (← var "minor")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Version.«initialize_eq» (call : Callee) : denote call UserCmpSort.Version.«initialize».body = Version.«initialize» call := by
  simp only [UserCmpSort.Version.«initialize», Version.«initialize», denote_unfold] <;> rfl

/-- `class Version` の `def <=>(other)` を翻訳した Lean のコード。 -/
def Version.«<=>» (call : Callee) : RubyM Value := do
  let _ ← assign "c" (← dispatch call (← dispatch call (← selfVal) "major" []) "<=>" [← dispatch call (← var "other") "major" []])
  if (← binopM call .eq (← var "c") (← lit 0)).truthy then
    dispatch call (← dispatch call (← selfVal) "minor" []) "<=>" [← dispatch call (← var "other") "minor" []]
  else
    var "c"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Version.«<=>_eq» (call : Callee) : denote call UserCmpSort.Version.«<=>».body = Version.«<=>» call := by
  simp only [UserCmpSort.Version.«<=>», Version.«<=>», denote_unfold] <;> rfl

/-- `class Version` の `def label()` を翻訳した Lean のコード。 -/
def Version.«label» (call : Callee) : RubyM Value := do
  interp [← dispatch call (← selfVal) "major" [], ← strLit ".", ← dispatch call (← selfVal) "minor" []]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Version.«label_eq» (call : Callee) : denote call UserCmpSort.Version.«label».body = Version.«label» call := by
  simp only [UserCmpSort.Version.«label», Version.«label», denote_unfold] <;> rfl

/-- `def cents_of(ms)` を翻訳した Lean のコード（引数はローカル変数 `ms`）。 -/
def «cents_of» (call : Callee) : RubyM Value := do
  sendBlock call (← var "ms") "map" [] (blockM ["m"] ["m"] (do
    dispatch call (← var "m") "cents" []
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «cents_of_eq» (call : Callee) : denote call UserCmpSort.«cents_of».body = «cents_of» call := by
  simp only [UserCmpSort.«cents_of», «cents_of», denote_unfold] <;> rfl

/-- `def cheapest(ms)` を翻訳した Lean のコード（引数はローカル変数 `ms`）。 -/
def «cheapest» (call : Callee) : RubyM Value := do
  dispatch call (← var "ms") "min" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «cheapest_eq» (call : Callee) : denote call UserCmpSort.«cheapest».body = «cheapest» call := by
  simp only [UserCmpSort.«cheapest», «cheapest», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Loud` の `def initialize(n)` を翻訳した Lean のコード。 -/
def Loud.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@n" (← var "n")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Loud.«initialize_eq» (call : Callee) : denote call UserCmpSort.Loud.«initialize».body = Loud.«initialize» call := by
  simp only [UserCmpSort.Loud.«initialize», Loud.«initialize», denote_unfold] <;> rfl

/-- `class Loud` の `def <=>(other)` を翻訳した Lean のコード。 -/
def Loud.«<=>» (call : Callee) : RubyM Value := do
  let _ ← puts [← interp [← dispatch call (← selfVal) "n" [], ← strLit " <=> ", ← dispatch call (← var "other") "n" []]]
  dispatch call (← dispatch call (← selfVal) "n" []) "<=>" [← dispatch call (← var "other") "n" []]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Loud.«<=>_eq» (call : Callee) : denote call UserCmpSort.Loud.«<=>».body = Loud.«<=>» call := by
  simp only [UserCmpSort.Loud.«<=>», Loud.«<=>», denote_unfold] <;> rfl

end SpinelSem.FromRuby.UserCmpSort.Code
