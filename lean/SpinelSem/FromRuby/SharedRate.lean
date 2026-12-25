-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/shared_rate.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.SharedRate

open SpinelSem

/-- `class Object__sr_main` の `def __sr_op_to_s()` -/
def Object__sr_main.«__sr_op_to_s» : MethodDef where
  name := "__sr_op_to_s"
  params := []
  body := (.str "main")

/-- `class Object__sr_main` の `def inspect()` -/
def Object__sr_main.«inspect» : MethodDef where
  name := "inspect"
  params := []
  body := (.str "main")

/-- `class Object__sr_main` -/
def «Object__sr_main» : ClassDef where
  name := "Object__sr_main"
  members := [.defn Object__sr_main.«__sr_op_to_s», .defn Object__sr_main.«inspect»]

/-- `def __sr_Object_discounted(__sr_self, yen)` -/
def «__sr_Object_discounted» : MethodDef where
  name := "__sr_Object_discounted"
  params := ["__sr_self", "yen"]
  body := (.binop .sub (.var "yen") (.binop .div (.binop .mul (.var "yen") (.send (.const "$__sr_1_rate") "[]" [(.int 0)])) (.int 100)))

/-- `def __sr_on_discounted_1(r, a)` -/
def «__sr_on_discounted_1» : MethodDef where
  name := "__sr_on_discounted_1"
  params := ["r", "a"]
  body := (.call "__sr_Object_discounted" [(.var "r"), (.var "a")])

/-- `def __sr_Object_raise_rate(__sr_self, n)` -/
def «__sr_Object_raise_rate» : MethodDef where
  name := "__sr_Object_raise_rate"
  params := ["__sr_self", "n"]
  body := (.send (.const "$__sr_1_rate") "[]=" [(.int 0), (.binop .add (.send (.const "$__sr_1_rate") "[]" [(.int 0)]) (.var "n"))])

/-- `def __sr_on_raise_rate_1(r, a)` -/
def «__sr_on_raise_rate_1» : MethodDef where
  name := "__sr_on_raise_rate_1"
  params := ["r", "a"]
  body := (.call "__sr_Object_raise_rate" [(.var "r"), (.var "a")])

/-- `tests/programs/shared_rate.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Object__sr_main»,
  .expr (.seq (.constSet "$__sr_1_rate" (.arr [.nil])) (.seq (.constSet "$__sr_main" (.arr [.nil])) (.send (.const "$__sr_1_rate") "[]=" [(.int 0), (.int 10)]))),
  .defn «__sr_Object_discounted»,
  .defn «__sr_on_discounted_1»,
  .defn «__sr_Object_raise_rate»,
  .defn «__sr_on_raise_rate_1»,
  .expr (.send (.const "$__sr_main") "[]=" [(.int 0), (.new "Object__sr_main" [])]),
  .expr (.pOut [(.call "__sr_on_discounted_1" [(.send (.const "$__sr_main") "[]" [(.int 0)]), (.int 1000)])]),
  .expr (.pOut [(.call "__sr_on_raise_rate_1" [(.send (.const "$__sr_main") "[]" [(.int 0)]), (.int 15)])]),
  .expr (.pOut [(.call "__sr_on_discounted_1" [(.send (.const "$__sr_main") "[]" [(.int 0)]), (.int 1000)])]),
  .expr (.pOut [(.call "__sr_Object_discounted" [(.str "stand"), (.int 480)])]),
  .expr (.send (.const "$__sr_1_rate") "[]=" [(.int 0), (.int 0)]),
  .expr (.pOut [(.sendBlock (.arr [(.int 100), (.int 250)]) "map" [] ["yen"] ["yen"] (.call "__sr_on_discounted_1" [(.send (.const "$__sr_main") "[]" [(.int 0)]), (.var "yen")]))])]

end SpinelSem.FromRuby.SharedRate

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.SharedRate.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Object__sr_main` の `def __sr_op_to_s()` を翻訳した Lean のコード。 -/
def Object__sr_main.«__sr_op_to_s» (call : Callee) : RubyM Value := do
  strLit "main"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Object__sr_main.«__sr_op_to_s_eq» (call : Callee) : denote call SharedRate.Object__sr_main.«__sr_op_to_s».body = Object__sr_main.«__sr_op_to_s» call := by
  simp only [SharedRate.Object__sr_main.«__sr_op_to_s», Object__sr_main.«__sr_op_to_s», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Object__sr_main` の `def inspect()` を翻訳した Lean のコード。 -/
def Object__sr_main.«inspect» (call : Callee) : RubyM Value := do
  strLit "main"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Object__sr_main.«inspect_eq» (call : Callee) : denote call SharedRate.Object__sr_main.«inspect».body = Object__sr_main.«inspect» call := by
  simp only [SharedRate.Object__sr_main.«inspect», Object__sr_main.«inspect», denote_unfold] <;> rfl

/-- `def __sr_Object_discounted(__sr_self, yen)` を翻訳した Lean のコード（引数はローカル変数 `__sr_self`, `yen`）。 -/
def «__sr_Object_discounted» (call : Callee) : RubyM Value := do
  binop .sub (← var "yen") (← binop .div (← binop .mul (← var "yen") (← dispatch call (← constM "$__sr_1_rate") "[]" [← lit 0])) (← lit 100))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_Object_discounted_eq» (call : Callee) : denote call SharedRate.«__sr_Object_discounted».body = «__sr_Object_discounted» call := by
  simp only [SharedRate.«__sr_Object_discounted», «__sr_Object_discounted», denote_unfold] <;> rfl

/-- `def __sr_on_discounted_1(r, a)` を翻訳した Lean のコード（引数はローカル変数 `r`, `a`）。 -/
def «__sr_on_discounted_1» (call : Callee) : RubyM Value := do
  call "__sr_Object_discounted" [← var "r", ← var "a"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_on_discounted_1_eq» (call : Callee) : denote call SharedRate.«__sr_on_discounted_1».body = «__sr_on_discounted_1» call := by
  simp only [SharedRate.«__sr_on_discounted_1», «__sr_on_discounted_1», denote_unfold] <;> rfl

/-- `def __sr_Object_raise_rate(__sr_self, n)` を翻訳した Lean のコード（引数はローカル変数 `__sr_self`, `n`）。 -/
def «__sr_Object_raise_rate» (call : Callee) : RubyM Value := do
  dispatch call (← constM "$__sr_1_rate") "[]=" [← lit 0, ← binop .add (← dispatch call (← constM "$__sr_1_rate") "[]" [← lit 0]) (← var "n")]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_Object_raise_rate_eq» (call : Callee) : denote call SharedRate.«__sr_Object_raise_rate».body = «__sr_Object_raise_rate» call := by
  simp only [SharedRate.«__sr_Object_raise_rate», «__sr_Object_raise_rate», denote_unfold] <;> rfl

/-- `def __sr_on_raise_rate_1(r, a)` を翻訳した Lean のコード（引数はローカル変数 `r`, `a`）。 -/
def «__sr_on_raise_rate_1» (call : Callee) : RubyM Value := do
  call "__sr_Object_raise_rate" [← var "r", ← var "a"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_on_raise_rate_1_eq» (call : Callee) : denote call SharedRate.«__sr_on_raise_rate_1».body = «__sr_on_raise_rate_1» call := by
  simp only [SharedRate.«__sr_on_raise_rate_1», «__sr_on_raise_rate_1», denote_unfold] <;> rfl

end SpinelSem.FromRuby.SharedRate.Code
