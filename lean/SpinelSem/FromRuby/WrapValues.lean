-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/wrap_values.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.WrapValues

open SpinelSem

/-- `def __sr_Array_c_wrap(x)` -/
def «__sr_Array_c_wrap» : MethodDef where
  name := "__sr_Array_c_wrap"
  params := ["x"]
  body := (.ite (.isA (.var "x") "NilClass") (.arr []) (.ite (.isA (.var "x") "Array") (.var "x") (.arr [(.var "x")])))

/-- `def __sr_Object_label(__sr_self)` -/
def «__sr_Object_label» : MethodDef where
  name := "__sr_Object_label"
  params := ["__sr_self"]
  body := (.str "value")

/-- `def __sr_on_label_v1_0(r)` -/
def «__sr_on_label_v1_0» : MethodDef where
  name := "__sr_on_label_v1_0"
  params := ["r"]
  body := (.call "__sr_Object_label" [(.var "r")])

/-- `def __sr_Array_label(__sr_self)` -/
def «__sr_Array_label» : MethodDef where
  name := "__sr_Array_label"
  params := ["__sr_self"]
  body := (.str "list")

/-- `def __sr_on_label(r)` -/
def «__sr_on_label» : MethodDef where
  name := "__sr_on_label"
  params := ["r"]
  body := (.ite (.isA (.var "r") "Array") (.call "__sr_Array_label" [(.var "r")]) (.call "__sr_Object_label" [(.var "r")]))

/-- `tests/programs/wrap_values.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__sr_Array_c_wrap»,
  .defn «__sr_Object_label»,
  .defn «__sr_on_label_v1_0»,
  .expr (.assign "n" (.int 5)),
  .expr (.assign "xs" (.call "__sr_Array_c_wrap" [(.var "n")])),
  .expr (.puts [(.call "__sr_on_label_v1_0" [(.var "n")])]),
  .defn «__sr_Array_label»,
  .defn «__sr_on_label»,
  .expr (.puts [(.call "__sr_on_label" [(.var "n")]), (.call "__sr_on_label" [(.var "xs")])]),
  .expr (.pOut [(.call "__sr_Array_c_wrap" [.nil])]),
  .expr (.pOut [(.call "__sr_Array_c_wrap" [(.var "xs")])])]

end SpinelSem.FromRuby.WrapValues

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.WrapValues.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `def __sr_Array_c_wrap(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «__sr_Array_c_wrap» (call : Callee) : RubyM Value := do
  if (← isAM "NilClass" (← var "x")).truthy then
    arrLit []
  else
    if (← isAM "Array" (← var "x")).truthy then
      var "x"
    else
      arrLit [← var "x"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_Array_c_wrap_eq» (call : Callee) : denote call WrapValues.«__sr_Array_c_wrap».body = «__sr_Array_c_wrap» call := by
  simp only [WrapValues.«__sr_Array_c_wrap», «__sr_Array_c_wrap», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `def __sr_Object_label(__sr_self)` を翻訳した Lean のコード（引数はローカル変数 `__sr_self`）。 -/
def «__sr_Object_label» (call : Callee) : RubyM Value := do
  strLit "value"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_Object_label_eq» (call : Callee) : denote call WrapValues.«__sr_Object_label».body = «__sr_Object_label» call := by
  simp only [WrapValues.«__sr_Object_label», «__sr_Object_label», denote_unfold] <;> rfl

/-- `def __sr_on_label_v1_0(r)` を翻訳した Lean のコード（引数はローカル変数 `r`）。 -/
def «__sr_on_label_v1_0» (call : Callee) : RubyM Value := do
  call "__sr_Object_label" [← var "r"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_on_label_v1_0_eq» (call : Callee) : denote call WrapValues.«__sr_on_label_v1_0».body = «__sr_on_label_v1_0» call := by
  simp only [WrapValues.«__sr_on_label_v1_0», «__sr_on_label_v1_0», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `def __sr_Array_label(__sr_self)` を翻訳した Lean のコード（引数はローカル変数 `__sr_self`）。 -/
def «__sr_Array_label» (call : Callee) : RubyM Value := do
  strLit "list"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_Array_label_eq» (call : Callee) : denote call WrapValues.«__sr_Array_label».body = «__sr_Array_label» call := by
  simp only [WrapValues.«__sr_Array_label», «__sr_Array_label», denote_unfold] <;> rfl

/-- `def __sr_on_label(r)` を翻訳した Lean のコード（引数はローカル変数 `r`）。 -/
def «__sr_on_label» (call : Callee) : RubyM Value := do
  if (← isAM "Array" (← var "r")).truthy then
    call "__sr_Array_label" [← var "r"]
  else
    call "__sr_Object_label" [← var "r"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_on_label_eq» (call : Callee) : denote call WrapValues.«__sr_on_label».body = «__sr_on_label» call := by
  simp only [WrapValues.«__sr_on_label», «__sr_on_label», denote_unfold] <;> rfl

end SpinelSem.FromRuby.WrapValues.Code
