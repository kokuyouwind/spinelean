-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/fixed_code.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.FixedCode

open SpinelSem

/-- `class Meter` の `def initialize(v)` -/
def Meter.«initialize» : MethodDef where
  name := "initialize"
  params := ["v"]
  body := (.ivarSet "@v" (.var "v"))

/-- `class Meter` の `def add(k = 1)` -/
def Meter.«add» : MethodDef where
  name := "add"
  params := ["k"]
  body := (.new "Meter" [(.binop .add (.ivar "@v") (.var "k"))])
  defaults := [(.int 1)]

/-- `class Meter` の `def parts()` -/
def Meter.«parts» : MethodDef where
  name := "parts"
  params := []
  body := (.arr [(.send .self "%ivar_defined" [(.str "@v")]), (.send .self "%ivar_defined" [(.str "@w")]), (.str "method"), .nil])

/-- `class Meter` -/
def «Meter» : ClassDef where
  name := "Meter"
  members := [.defn Meter.«initialize», .defn Meter.«add», .defn Meter.«parts», .writer "%frozen"]

/-- `def limit()` -/
def «limit» : MethodDef where
  name := "limit"
  params := []
  body := (.ite (.ite (.send (.const "$__sr_2") "[]" [(.int 0)]) (.str "constant") .nil) (.const "LIMIT") (.int 10))

/-- `def given()` -/
def «given» : MethodDef where
  name := "given"
  params := []
  body := (.ite .blockGiven (.str "yield") .nil)

/-- `def keep(&b)` -/
def «keep» : MethodDef where
  name := "keep"
  params := []
  body := (.orOp (.var "b") (.raiseC "ArgumentError" (.str "tried to create Proc object without a block")))
  blockParam := some "b"

/-- `class Meter` の `def self.zero()` -/
def Meter.«self.zero» : MethodDef where
  name := "zero"
  params := []
  body := (.new "Meter" [(.int 0)])

/-- `class Meter`（本体の続き） -/
def «Meter%2» : ClassDef where
  name := "Meter"
  members := [.defn Meter.«initialize», .defn Meter.«add», .defn Meter.«parts», .writer "%frozen"]
  smethods := [Meter.«self.zero»]
  again := true

/-- `tests/programs/fixed_code.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Meter»,
  .defn «limit»,
  .expr (.seq (.constSet "$__sr_2" (.arr [.nil])) (.seq (.constSet "$__sr_1" (.arr [.nil])) (.pOut [(.call "limit" [])]))),
  .expr (.seq (.send (.const "$__sr_2") "[]=" [(.int 0), (.bool true)]) (.constSet "LIMIT" (.int 3))),
  .expr (.pOut [(.call "limit" [])]),
  .expr (.pOut [(.str "constant"), .nil, (.str "method"), (.str "nil"), (.str "assignment"), (.ite (.send (.int 1) "respond_to?" [(.sym "+")]) (.str "method") .nil)]),
  .expr (.pOut [(.send (.new "Meter" [(.int 2)]) "parts" [])]),
  .expr (.pOut [(.ite (.rescue (.andOp (.send (.assign "__sr_3" (.new "Meter" [(.int 1)])) "respond_to?" [(.sym "add")]) (.send (.send (.var "__sr_3") "add" []) "respond_to?" [(.sym "add")])) [{ classes := ["Exception"], var := none }] [(.bool false)]) (.str "method") .nil), (.ite (.rescue (.andOp (.send (.assign "__sr_4" (.new "Meter" [(.int 1)])) "respond_to?" [(.sym "add")]) (.send (.send (.var "__sr_4") "add" []) "respond_to?" [(.sym "zork")])) [{ classes := ["Exception"], var := none }] [(.bool false)]) (.str "method") .nil)]),
  .defn «given»,
  .expr (.pOut [(.call "given" []), (.callBlock "given" [] [] [] .nil)]),
  .defn «keep»,
  .expr (.assign "twice" (.callProc "keep" [] (.procLit false ["x"] [] (.binop .mul (.orOp (.var "x") (.int 0)) (.int 2))))),
  .expr (.pOut [(.send (.var "twice") "call" [(.int 5)]), (.send (.var "twice") "call" [])]),
  .classDef «Meter%2»,
  .expr (.pOut [(.send (.send (.call "Meter.zero" []) "parts" []) "[]" [(.int 0)])]),
  .expr (.sendBlock (.arr [(.int 1), (.int 2)]) "each" [] ["k"] ["k"] (.pOut [(.send (.str "a1b2") "sub" [(.orOp (.send (.const "$__sr_1") "[]" [(.int 0)]) (.send (.const "$__sr_1") "[]=" [(.int 0), (.send (.interp [(.var "k")]) "%regexp" [(.int 0)])])), (.str "-")])]))]

end SpinelSem.FromRuby.FixedCode

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.FixedCode.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Meter` の `def initialize(v)` を翻訳した Lean のコード。 -/
def Meter.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@v" (← var "v")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Meter.«initialize_eq» (call : Callee) : denote call FixedCode.Meter.«initialize».body = Meter.«initialize» call := by
  simp only [FixedCode.Meter.«initialize», Meter.«initialize», denote_unfold] <;> rfl

/-- `class Meter` の `def add(k = 1)` を翻訳した Lean のコード。 -/
def Meter.«add» (call : Callee) : RubyM Value := do
  newObj call "Meter" [← binop .add (← ivar "@v") (← var "k")]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Meter.«add_eq» (call : Callee) : denote call FixedCode.Meter.«add».body = Meter.«add» call := by
  simp only [FixedCode.Meter.«add», Meter.«add», denote_unfold] <;> rfl

/-- `class Meter` の `def parts()` を翻訳した Lean のコード。 -/
def Meter.«parts» (call : Callee) : RubyM Value := do
  arrLit [← dispatch call (← selfVal) "%ivar_defined" [← strLit "@v"], ← dispatch call (← selfVal) "%ivar_defined" [← strLit "@w"], ← strLit "method", .nil]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Meter.«parts_eq» (call : Callee) : denote call FixedCode.Meter.«parts».body = Meter.«parts» call := by
  simp only [FixedCode.Meter.«parts», Meter.«parts», denote_unfold] <;> rfl

/-- `def limit()` を翻訳した Lean のコード（引数はローカル変数 ）。 -/
def «limit» (call : Callee) : RubyM Value := do
  if (← (if (← dispatch call (← constM "$__sr_2") "[]" [← lit 0]).truthy then (do strLit "constant") else (do pure .nil))).truthy then
    constM "LIMIT"
  else
    lit 10

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «limit_eq» (call : Callee) : denote call FixedCode.«limit».body = «limit» call := by
  simp only [FixedCode.«limit», «limit», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `def given()` を翻訳した Lean のコード（引数はローカル変数 ）。 -/
def «given» (call : Callee) : RubyM Value := do
  if (← blockGivenM).truthy then
    strLit "yield"
  else
    pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «given_eq» (call : Callee) : denote call FixedCode.«given».body = «given» call := by
  simp only [FixedCode.«given», «given», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `def keep(&b)` を翻訳した Lean のコード（引数はローカル変数 `b`）。 -/
def «keep» (call : Callee) : RubyM Value := do
  orM (do var "b") (do raiseCM "ArgumentError" (← strLit "tried to create Proc object without a block"))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «keep_eq» (call : Callee) : denote call FixedCode.«keep».body = «keep» call := by
  simp only [FixedCode.«keep», «keep», denote_unfold] <;> rfl

/-- `class Meter` の `def self.zero()` を翻訳した Lean のコード。 -/
def Meter.«self.zero» (call : Callee) : RubyM Value := do
  newObj call "Meter" [← lit 0]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Meter.«self.zero_eq» (call : Callee) : denote call FixedCode.Meter.«self.zero».body = Meter.«self.zero» call := by
  simp only [FixedCode.Meter.«self.zero», Meter.«self.zero», denote_unfold] <;> rfl

end SpinelSem.FromRuby.FixedCode.Code
