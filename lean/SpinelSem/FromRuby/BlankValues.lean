-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/blank_values.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.BlankValues

open SpinelSem

/-- `def __sr_Object_blank_p(__sr_self)` -/
def «__sr_Object_blank_p» : MethodDef where
  name := "__sr_Object_blank_p"
  params := ["__sr_self"]
  body := (.bool false)

/-- `def __sr_NilClass_blank_p(__sr_self)` -/
def «__sr_NilClass_blank_p» : MethodDef where
  name := "__sr_NilClass_blank_p"
  params := ["__sr_self"]
  body := (.bool true)

/-- `def __sr_Array_blank_p(__sr_self)` -/
def «__sr_Array_blank_p» : MethodDef where
  name := "__sr_Array_blank_p"
  params := ["__sr_self"]
  body := (.send (.var "__sr_self") "empty?" [])

/-- `def __sr_on_blank_p(r)` -/
def «__sr_on_blank_p» : MethodDef where
  name := "__sr_on_blank_p"
  params := ["r"]
  body := (.ite (.isA (.var "r") "Array") (.call "__sr_Array_blank_p" [(.var "r")]) (.ite (.isA (.var "r") "NilClass") (.call "__sr_NilClass_blank_p" [(.var "r")]) (.call "__sr_Object_blank_p" [(.var "r")])))

/-- `def or_default(x, d)` -/
def «or_default» : MethodDef where
  name := "or_default"
  params := ["x", "d"]
  body := (.ite (.call "__sr_on_blank_p" [(.var "x")]) (.var "d") (.var "x"))

/-- `tests/programs/blank_values.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__sr_Object_blank_p»,
  .defn «__sr_NilClass_blank_p»,
  .defn «__sr_Array_blank_p»,
  .defn «__sr_on_blank_p»,
  .defn «or_default»,
  .expr (.pOut [(.call "or_default" [.nil, (.int 1)])]),
  .expr (.pOut [(.call "or_default" [(.arr []), (.arr [(.int 0)])])]),
  .expr (.pOut [(.call "or_default" [(.arr [(.int 3)]), (.arr [(.int 0)])])]),
  .expr (.pOut [(.call "or_default" [(.int 7), (.int 1)])])]

end SpinelSem.FromRuby.BlankValues

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.BlankValues.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `def __sr_Object_blank_p(__sr_self)` を翻訳した Lean のコード（引数はローカル変数 `__sr_self`）。 -/
def «__sr_Object_blank_p» (call : Callee) : RubyM Value := do
  pure (.bool false)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_Object_blank_p_eq» (call : Callee) : denote call BlankValues.«__sr_Object_blank_p».body = «__sr_Object_blank_p» call := by
  simp only [BlankValues.«__sr_Object_blank_p», «__sr_Object_blank_p», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `def __sr_NilClass_blank_p(__sr_self)` を翻訳した Lean のコード（引数はローカル変数 `__sr_self`）。 -/
def «__sr_NilClass_blank_p» (call : Callee) : RubyM Value := do
  pure (.bool true)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_NilClass_blank_p_eq» (call : Callee) : denote call BlankValues.«__sr_NilClass_blank_p».body = «__sr_NilClass_blank_p» call := by
  simp only [BlankValues.«__sr_NilClass_blank_p», «__sr_NilClass_blank_p», denote_unfold] <;> rfl

/-- `def __sr_Array_blank_p(__sr_self)` を翻訳した Lean のコード（引数はローカル変数 `__sr_self`）。 -/
def «__sr_Array_blank_p» (call : Callee) : RubyM Value := do
  dispatch call (← var "__sr_self") "empty?" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_Array_blank_p_eq» (call : Callee) : denote call BlankValues.«__sr_Array_blank_p».body = «__sr_Array_blank_p» call := by
  simp only [BlankValues.«__sr_Array_blank_p», «__sr_Array_blank_p», denote_unfold] <;> rfl

/-- `def __sr_on_blank_p(r)` を翻訳した Lean のコード（引数はローカル変数 `r`）。 -/
def «__sr_on_blank_p» (call : Callee) : RubyM Value := do
  if (← isAM "Array" (← var "r")).truthy then
    call "__sr_Array_blank_p" [← var "r"]
  else
    if (← isAM "NilClass" (← var "r")).truthy then
      call "__sr_NilClass_blank_p" [← var "r"]
    else
      call "__sr_Object_blank_p" [← var "r"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_on_blank_p_eq» (call : Callee) : denote call BlankValues.«__sr_on_blank_p».body = «__sr_on_blank_p» call := by
  simp only [BlankValues.«__sr_on_blank_p», «__sr_on_blank_p», denote_unfold] <;> rfl

/-- `def or_default(x, d)` を翻訳した Lean のコード（引数はローカル変数 `x`, `d`）。 -/
def «or_default» (call : Callee) : RubyM Value := do
  if (← call "__sr_on_blank_p" [← var "x"]).truthy then
    var "d"
  else
    var "x"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «or_default_eq» (call : Callee) : denote call BlankValues.«or_default».body = «or_default» call := by
  simp only [BlankValues.«or_default», «or_default», denote_unfold] <;> rfl

end SpinelSem.FromRuby.BlankValues.Code
