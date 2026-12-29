-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/zero_filled_rows.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ZeroFilledRows

open SpinelSem

/-- `def blank_row(width)` -/
def «blank_row» : MethodDef where
  name := "blank_row"
  params := ["width"]
  body := (.seq (.assign "__sr_1" (.arr [])) (.seq (.ite (.binop .eq (.send (.const "$__sr_init_Array") "[]" [(.int 0)]) (.int 1)) (.call "__sr_init_Array_1" [(.var "__sr_1"), (.var "width")]) (.send (.var "__sr_1") "replace" [(.send .nil "%conv" [(.str "%array_new"), (.var "width")])])) (.var "__sr_1")))

/-- `module ZeroFilled` -/
def «ZeroFilled» : ClassDef where
  name := "ZeroFilled"
  members := []
  isModule := true

/-- `def __sr_init_Array_1(__sr_o, size = 0, value = 0)` -/
def «__sr_init_Array_1» : MethodDef where
  name := "__sr_init_Array_1"
  params := ["__sr_o", "size", "value"]
  body := (.send (.var "__sr_o") "replace" [(.binop .mul (.arr [(.var "value")]) (.send .nil "%conv" [(.str "%array_size"), (.var "size")]))])
  defaults := [(.int 0), (.int 0)]

/-- `tests/programs/zero_filled_rows.rb` のプログラム全体。 -/
def program : Program := [
  .expr (.seq (.constSet "$__sr_init_Array" (.arr [.nil])) (.send (.const "$__sr_init_Array") "[]=" [(.int 0), (.int 0)])),
  .defn «blank_row»,
  .classDef «ZeroFilled»,
  .defn «__sr_init_Array_1»,
  .expr (.send (.const "$__sr_init_Array") "[]=" [(.int 0), (.int 1)]),
  .expr (.pOut [(.call "blank_row" [(.int 3)])]),
  .expr (.pOut [(.call "blank_row" [(.int 0)])]),
  .expr (.pOut [(.seq (.assign "__sr_2" (.arr [])) (.seq (.call "__sr_init_Array_1" [(.var "__sr_2")]) (.var "__sr_2"))), (.seq (.assign "__sr_3" (.arr [])) (.seq (.call "__sr_init_Array_1" [(.var "__sr_3"), (.int 2), (.int 7)]) (.var "__sr_3")))]),
  .expr (.pOut [(.send (.call "blank_row" [(.int 4)]) "sum" [])])]

end SpinelSem.FromRuby.ZeroFilledRows

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ZeroFilledRows.Code

open SpinelSem

/-- `def blank_row(width)` を翻訳した Lean のコード（引数はローカル変数 `width`）。 -/
def «blank_row» (call : Callee) : RubyM Value := do
  let _ ← assign "__sr_1" (← arrLit [])
  let _ ← if (← binop .eq (← dispatch call (← constM "$__sr_init_Array") "[]" [← lit 0]) (← lit 1)).truthy then (do
      call "__sr_init_Array_1" [← var "__sr_1", ← var "width"]
    ) else (do
      dispatch call (← var "__sr_1") "replace" [← dispatch call .nil "%conv" [← strLit "%array_new", ← var "width"]]
    )
  var "__sr_1"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «blank_row_eq» (call : Callee) : denote call ZeroFilledRows.«blank_row».body = «blank_row» call := by
  simp only [ZeroFilledRows.«blank_row», «blank_row», denote_unfold] <;> rfl

/-- `def __sr_init_Array_1(__sr_o, size = 0, value = 0)` を翻訳した Lean のコード（引数はローカル変数 `__sr_o`, `size`, `value`）。 -/
def «__sr_init_Array_1» (call : Callee) : RubyM Value := do
  dispatch call (← var "__sr_o") "replace" [← binop .mul (← arrLit [← var "value"]) (← dispatch call .nil "%conv" [← strLit "%array_size", ← var "size"])]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_init_Array_1_eq» (call : Callee) : denote call ZeroFilledRows.«__sr_init_Array_1».body = «__sr_init_Array_1» call := by
  simp only [ZeroFilledRows.«__sr_init_Array_1», «__sr_init_Array_1», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ZeroFilledRows.Code
