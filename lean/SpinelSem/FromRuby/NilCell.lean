-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/nil_cell.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.NilCell

open SpinelSem

/-- `def __sr_NilClass_to_s(__sr_self)` -/
def «__sr_NilClass_to_s» : MethodDef where
  name := "__sr_NilClass_to_s"
  params := ["__sr_self"]
  body := (.str "-")

/-- `def __sr_on_to_s(r)` -/
def «__sr_on_to_s» : MethodDef where
  name := "__sr_on_to_s"
  params := ["r"]
  body := (.ite (.isA (.var "r") "NilClass") (.call "__sr_NilClass_to_s" [(.var "r")]) (.send (.var "r") "to_s" []))

/-- `def __sr_core_str(t)` -/
def «__sr_core_str» : MethodDef where
  name := "__sr_core_str"
  params := ["t"]
  body := (.ite (.isA (.var "t") "String") (.var "t") (.send .nil "%oom:to_s that does not return a String" []))

/-- `def __sr_core_text(r)` -/
def «__sr_core_text» : MethodDef where
  name := "__sr_core_text"
  params := ["r"]
  body := (.ite (.isA (.var "r") "String") (.var "r") (.call "__sr_core_str" [(.call "__sr_on_to_s" [(.var "r")])]))

/-- `def __sr_core_show(r)` -/
def «__sr_core_show» : MethodDef where
  name := "__sr_core_show"
  params := ["r"]
  body := (.ite (.isA (.var "r") "Array") (.sendBlock (.var "r") "map" [] ["v"] ["v"] (.call "__sr_core_show" [(.var "v")])) (.call "__sr_core_text" [(.var "r")]))

/-- `def cell(x)` -/
def «cell» : MethodDef where
  name := "cell"
  params := ["x"]
  body := (.interp [(.str "["), (.call "__sr_core_text" [(.var "x")]), (.str "]")])

/-- `def row(x, y)` -/
def «row» : MethodDef where
  name := "row"
  params := ["x", "y"]
  body := (.binop .add (.call "cell" [(.var "x")]) (.call "cell" [(.var "y")]))

/-- `tests/programs/nil_cell.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__sr_NilClass_to_s»,
  .defn «__sr_on_to_s»,
  .defn «__sr_core_str»,
  .defn «__sr_core_text»,
  .defn «__sr_core_show»,
  .defn «cell»,
  .defn «row»,
  .expr (.puts [(.call "__sr_core_show" [(.call "row" [(.str "ab"), .nil])])]),
  .expr (.puts [(.call "__sr_core_show" [(.call "row" [(.int 12), (.str "")])])]),
  .expr (.puts [(.call "__sr_core_show" [.nil])]),
  .expr (.puts [(.call "__sr_core_show" [(.send (.call "__sr_core_show" [(.arr [(.str "a"), .nil, (.int 3)])]) "join" [(.str ",")])])])]

end SpinelSem.FromRuby.NilCell

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.NilCell.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `def __sr_NilClass_to_s(__sr_self)` を翻訳した Lean のコード（引数はローカル変数 `__sr_self`）。 -/
def «__sr_NilClass_to_s» (call : Callee) : RubyM Value := do
  strLit "-"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_NilClass_to_s_eq» (call : Callee) : denote call NilCell.«__sr_NilClass_to_s».body = «__sr_NilClass_to_s» call := by
  simp only [NilCell.«__sr_NilClass_to_s», «__sr_NilClass_to_s», denote_unfold] <;> rfl

/-- `def __sr_on_to_s(r)` を翻訳した Lean のコード（引数はローカル変数 `r`）。 -/
def «__sr_on_to_s» (call : Callee) : RubyM Value := do
  if (← isAM "NilClass" (← var "r")).truthy then
    call "__sr_NilClass_to_s" [← var "r"]
  else
    dispatch call (← var "r") "to_s" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_on_to_s_eq» (call : Callee) : denote call NilCell.«__sr_on_to_s».body = «__sr_on_to_s» call := by
  simp only [NilCell.«__sr_on_to_s», «__sr_on_to_s», denote_unfold] <;> rfl

/-- `def __sr_core_str(t)` を翻訳した Lean のコード（引数はローカル変数 `t`）。 -/
def «__sr_core_str» (call : Callee) : RubyM Value := do
  if (← isAM "String" (← var "t")).truthy then
    var "t"
  else
    dispatch call .nil "%oom:to_s that does not return a String" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_core_str_eq» (call : Callee) : denote call NilCell.«__sr_core_str».body = «__sr_core_str» call := by
  simp only [NilCell.«__sr_core_str», «__sr_core_str», denote_unfold] <;> rfl

/-- `def __sr_core_text(r)` を翻訳した Lean のコード（引数はローカル変数 `r`）。 -/
def «__sr_core_text» (call : Callee) : RubyM Value := do
  if (← isAM "String" (← var "r")).truthy then
    var "r"
  else
    call "__sr_core_str" [← call "__sr_on_to_s" [← var "r"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_core_text_eq» (call : Callee) : denote call NilCell.«__sr_core_text».body = «__sr_core_text» call := by
  simp only [NilCell.«__sr_core_text», «__sr_core_text», denote_unfold] <;> rfl

/-- `def __sr_core_show(r)` を翻訳した Lean のコード（引数はローカル変数 `r`）。 -/
def «__sr_core_show» (call : Callee) : RubyM Value := do
  if (← isAM "Array" (← var "r")).truthy then
    sendBlock call (← var "r") "map" [] (blockM ["v"] ["v"] (do
      call "__sr_core_show" [← var "v"]
    ))
  else
    call "__sr_core_text" [← var "r"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_core_show_eq» (call : Callee) : denote call NilCell.«__sr_core_show».body = «__sr_core_show» call := by
  simp only [NilCell.«__sr_core_show», «__sr_core_show», denote_unfold] <;> rfl

/-- `def cell(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «cell» (call : Callee) : RubyM Value := do
  interp [← strLit "[", ← call "__sr_core_text" [← var "x"], ← strLit "]"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «cell_eq» (call : Callee) : denote call NilCell.«cell».body = «cell» call := by
  simp only [NilCell.«cell», «cell», denote_unfold] <;> rfl

/-- `def row(x, y)` を翻訳した Lean のコード（引数はローカル変数 `x`, `y`）。 -/
def «row» (call : Callee) : RubyM Value := do
  binop .add (← call "cell" [← var "x"]) (← call "cell" [← var "y"])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «row_eq» (call : Callee) : denote call NilCell.«row».body = «row» call := by
  simp only [NilCell.«row», «row», denote_unfold] <;> rfl

end SpinelSem.FromRuby.NilCell.Code
