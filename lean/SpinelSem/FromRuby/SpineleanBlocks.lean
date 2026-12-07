-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/spinelean_add/blocks.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.SpineleanBlocks

open SpinelSem

/-- `class Box` の `def initialize(v)` -/
def Box.«initialize» : MethodDef where
  name := "initialize"
  params := ["v"]
  body := (.ivarSet "@v" (.var "v"))

/-- `class Box` の `def apply(&f)` -/
def Box.«apply» : MethodDef where
  name := "apply"
  params := []
  body := (.send (.var "f") "call" [(.ivar "@v")])
  blockParam := some "f"

/-- `class Box` -/
def «Box» : ClassDef where
  name := "Box"
  members := [.defn Box.«initialize», .defn Box.«apply»]

/-- `def pair(x)` -/
def «pair» : MethodDef where
  name := "pair"
  params := ["x"]
  body := (.arr [(.var "x"), (.binop .add (.var "x") (.int 1))])

/-- `def twice(x, &f)` -/
def «twice» : MethodDef where
  name := "twice"
  params := ["x"]
  body := (.seq (.send (.var "f") "call" [(.var "x")]) (.send (.var "f") "call" [(.binop .add (.var "x") (.int 1))]))
  blockParam := some "f"

/-- `tests/spinelean_add/blocks.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Box»,
  .defn «pair»,
  .defn «twice»,
  .expr (.sendBlock (.call "pair" [(.int 3)]) "each" [] ["v"] ["v"] (.puts [(.binop .mul (.var "v") (.int 10))])),
  .expr (.cassign "total" (.int 0)),
  .expr (.assign "add" (.procLit false ["v"] ["total"] (.cassign "total" (.binop .add (.cvar "total") (.var "v"))))),
  .expr (.callProc "twice" [(.int 10)] (.var "add")),
  .expr (.callProc "twice" [(.int 20)] (.procLit false ["v"] ["total"] (.cassign "total" (.binop .add (.cvar "total") (.binop .mul (.var "v") (.int 2)))))),
  .expr (.sendProc (.new "Box" [(.int 5)]) "apply" [] (.var "add")),
  .expr (.puts [(.cvar "total")])]

end SpinelSem.FromRuby.SpineleanBlocks

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.SpineleanBlocks.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Box` の `def initialize(v)` を翻訳した Lean のコード。 -/
def Box.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@v" (← var "v")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Box.«initialize_eq» (call : Callee) : denote call SpineleanBlocks.Box.«initialize».body = Box.«initialize» call := by
  simp only [SpineleanBlocks.Box.«initialize», Box.«initialize», denote_unfold] <;> rfl

/-- `class Box` の `def apply(&f)` を翻訳した Lean のコード。 -/
def Box.«apply» (call : Callee) : RubyM Value := do
  dispatch call (← var "f") "call" [← ivar "@v"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Box.«apply_eq» (call : Callee) : denote call SpineleanBlocks.Box.«apply».body = Box.«apply» call := by
  simp only [SpineleanBlocks.Box.«apply», Box.«apply», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `def pair(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «pair» (call : Callee) : RubyM Value := do
  arrLit [← var "x", ← binop .add (← var "x") (← lit 1)]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «pair_eq» (call : Callee) : denote call SpineleanBlocks.«pair».body = «pair» call := by
  simp only [SpineleanBlocks.«pair», «pair», denote_unfold] <;> rfl

/-- `def twice(x, &f)` を翻訳した Lean のコード（引数はローカル変数 `x`, `f`）。 -/
def «twice» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← var "f") "call" [← var "x"]
  dispatch call (← var "f") "call" [← binop .add (← var "x") (← lit 1)]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «twice_eq» (call : Callee) : denote call SpineleanBlocks.«twice».body = «twice» call := by
  simp only [SpineleanBlocks.«twice», «twice», denote_unfold] <;> rfl

end SpinelSem.FromRuby.SpineleanBlocks.Code
