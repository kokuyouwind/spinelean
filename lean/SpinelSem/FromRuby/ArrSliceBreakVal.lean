-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/arr_slice_break_val.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArrSliceBreakVal

open SpinelSem

/-- `def arr_slice_break_neg(a, k)` -/
def «arr_slice_break_neg» : MethodDef where
  name := "arr_slice_break_neg"
  params := ["a", "k"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.sendBlock (.var "a") "each_slice" [(.var "k")] ["s"] ["s", "x"] (.seq (.assign "x" (.sendBlock (.var "s") "each" [] ["y"] ["y"] (.seq (.ite (.binop .lt (.var "y") (.int 0)) (.brk (.binop .mul (.var "y") (.int 2))) .nil) (.assign "t" (.binop .add (.var "t") (.var "y")))))) (.ite (.isA (.var "x") "Integer") (.assign "t" (.binop .add (.var "t") (.var "x"))) .nil))) (.var "t")))

/-- `tests/programs/arr_slice_break_val.rb` のプログラム全体。 -/
def program : Program := [
  .defn «arr_slice_break_neg»,
  .expr (.pOut [(.call "arr_slice_break_neg" [(.arr [(.int 1), (.int 2), (.int (-3)), (.int 4), (.int 5), (.int (-6)), (.int 7)]), (.int 3)]), (.call "arr_slice_break_neg" [(.arr [(.int 1), (.int 2), (.int 3)]), (.int 2)])]),
  .expr (.pOut [(.call "arr_slice_break_neg" [(.arr []), (.int 2)]), (.call "arr_slice_break_neg" [(.arr [(.int (-1)), (.int 10), (.int 20), (.int (-30)), (.int 40)]), (.int 5)])])]

end SpinelSem.FromRuby.ArrSliceBreakVal

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArrSliceBreakVal.Code

open SpinelSem

/-- `def arr_slice_break_neg(a, k)` を翻訳した Lean のコード（引数はローカル変数 `a`, `k`）。 -/
def «arr_slice_break_neg» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← sendBlock call (← var "a") "each_slice" [← var "k"] (blockM ["s"] ["s", "x"] (do
    let _ ← assign "x" (← sendBlock call (← var "s") "each" [] (blockM ["y"] ["y"] (do
      let _ ← if (← binop .lt (← var "y") (← lit 0)).truthy then (do
          breakM (← binop .mul (← var "y") (← lit 2))
        ) else (do
          pure .nil
        )
      assign "t" (← binop .add (← var "t") (← var "y"))
    )))
    if (← isAM "Integer" (← var "x")).truthy then
      assign "t" (← binop .add (← var "t") (← var "x"))
    else
      pure .nil
  ))
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_slice_break_neg_eq» (call : Callee) : denote call ArrSliceBreakVal.«arr_slice_break_neg».body = «arr_slice_break_neg» call := by
  simp only [ArrSliceBreakVal.«arr_slice_break_neg», «arr_slice_break_neg», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ArrSliceBreakVal.Code
