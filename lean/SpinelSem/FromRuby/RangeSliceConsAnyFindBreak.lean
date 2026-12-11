-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/range_slice_cons_any_find_break.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RangeSliceConsAnyFindBreak

open SpinelSem

/-- `def range_cons_any_eq(lo, hi, n, t, u)` -/
def «range_cons_any_eq» : MethodDef where
  name := "range_cons_any_eq"
  params := ["lo", "hi", "n", "t", "u"]
  body := (.sendBlock (.send (.range (.var "lo") (.var "hi") false) "each_cons" [(.var "n")]) "any?" [] ["w"] ["w"] (.seq (.ite (.binop .gt (.send (.var "w") "[]" [(.int 0)]) (.var "t")) (.brk (.send (.var "w") "[]" [(.int 0)])) .nil) (.binop .eq (.send (.var "w") "[]" [(.int 0)]) (.var "u"))))

/-- `def range_slice_find_eq(lo, hi, n, t, u)` -/
def «range_slice_find_eq» : MethodDef where
  name := "range_slice_find_eq"
  params := ["lo", "hi", "n", "t", "u"]
  body := (.sendBlock (.send (.range (.var "lo") (.var "hi") false) "each_slice" [(.var "n")]) "find" [] ["s"] ["s"] (.seq (.ite (.binop .gt (.send (.var "s") "[]" [(.int 0)]) (.var "t")) (.brk .nil) .nil) (.binop .eq (.send (.var "s") "[]" [(.int 0)]) (.var "u"))))

/-- `tests/programs/range_slice_cons_any_find_break.rb` のプログラム全体。 -/
def program : Program := [
  .defn «range_cons_any_eq»,
  .defn «range_slice_find_eq»,
  .expr (.pOut [(.call "range_cons_any_eq" [(.int 1), (.int 6), (.int 2), (.int 20), (.int 3)])]),
  .expr (.pOut [(.call "range_cons_any_eq" [(.int 1), (.int 6), (.int 2), (.int 20), (.int 9)])]),
  .expr (.pOut [(.call "range_cons_any_eq" [(.int 1), (.int 6), (.int 3), (.int 2), (.int 5)])]),
  .expr (.pOut [(.call "range_cons_any_eq" [(.int 1), (.int 6), (.int 3), (.int 2), (.int 2)])]),
  .expr (.pOut [(.call "range_cons_any_eq" [(.int 1), (.int 2), (.int 3), (.int 0), (.int 0)])]),
  .expr (.pOut [(.call "range_cons_any_eq" [(.int (-3)), (.int 3), (.int 4), (.int 10), (.int (-2))])]),
  .expr (.pOut [(.call "range_slice_find_eq" [(.int 1), (.int 10), (.int 3), (.int 20), (.int 7)])]),
  .expr (.pOut [(.call "range_slice_find_eq" [(.int 1), (.int 10), (.int 3), (.int 20), (.int 5)])]),
  .expr (.pOut [(.call "range_slice_find_eq" [(.int 1), (.int 10), (.int 3), (.int 5), (.int 10)])]),
  .expr (.pOut [(.call "range_slice_find_eq" [(.int 1), (.int 10), (.int 3), (.int 5), (.int 4)])]),
  .expr (.pOut [(.call "range_slice_find_eq" [(.int 5), (.int 1), (.int 2), (.int 0), (.int 0)])]),
  .expr (.pOut [(.call "range_slice_find_eq" [(.int (-4)), (.int 4), (.int 4), (.int 10), (.int 0)])])]

end SpinelSem.FromRuby.RangeSliceConsAnyFindBreak

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RangeSliceConsAnyFindBreak.Code

open SpinelSem

/-- `def range_cons_any_eq(lo, hi, n, t, u)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `n`, `t`, `u`）。 -/
def «range_cons_any_eq» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each_cons" [← var "n"]) "any?" [] (blockM ["w"] ["w"] (do
    let _ ← if (← binop .gt (← dispatch call (← var "w") "[]" [← lit 0]) (← var "t")).truthy then (do
        breakM (← dispatch call (← var "w") "[]" [← lit 0])
      ) else (do
        pure .nil
      )
    binop .eq (← dispatch call (← var "w") "[]" [← lit 0]) (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_cons_any_eq_eq» (call : Callee) : denote call RangeSliceConsAnyFindBreak.«range_cons_any_eq».body = «range_cons_any_eq» call := by
  simp only [RangeSliceConsAnyFindBreak.«range_cons_any_eq», «range_cons_any_eq», denote_unfold] <;> rfl

/-- `def range_slice_find_eq(lo, hi, n, t, u)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `n`, `t`, `u`）。 -/
def «range_slice_find_eq» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each_slice" [← var "n"]) "find" [] (blockM ["s"] ["s"] (do
    let _ ← if (← binop .gt (← dispatch call (← var "s") "[]" [← lit 0]) (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .eq (← dispatch call (← var "s") "[]" [← lit 0]) (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_slice_find_eq_eq» (call : Callee) : denote call RangeSliceConsAnyFindBreak.«range_slice_find_eq».body = «range_slice_find_eq» call := by
  simp only [RangeSliceConsAnyFindBreak.«range_slice_find_eq», «range_slice_find_eq», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RangeSliceConsAnyFindBreak.Code
