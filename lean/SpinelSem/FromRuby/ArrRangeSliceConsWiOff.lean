-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/arr_range_slice_cons_wi_off.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArrRangeSliceConsWiOff

open SpinelSem

/-- `def arr_cons_wio_any(a, n, o, t)` -/
def «arr_cons_wio_any» : MethodDef where
  name := "arr_cons_wio_any"
  params := ["a", "n", "o", "t"]
  body := (.sendBlock (.send (.send (.var "a") "each_cons" [(.var "n")]) "with_index" [(.var "o")]) "any?" [] ["w", "i"] ["w", "i"] (.seq (.ite (.binop .gt (.send (.var "w") "[]" [(.int 0)]) (.var "t")) (.brk (.send (.var "w") "[]" [(.int 0)])) .nil) (.binop .eq (.send (.var "w") "[]" [(.int 0)]) (.var "i"))))

/-- `def arr_slice_ewi_find(a, n, t)` -/
def «arr_slice_ewi_find» : MethodDef where
  name := "arr_slice_ewi_find"
  params := ["a", "n", "t"]
  body := (.sendBlock (.send (.send (.var "a") "each_slice" [(.var "n")]) "each_with_index" []) "find" [] ["s", "i"] ["s", "i"] (.seq (.ite (.binop .gt (.var "i") (.var "t")) (.brk .nil) .nil) (.binop .eq (.send (.var "s") "[]" [(.int 0)]) (.var "i"))))

/-- `def range_cons_ewi_all(lo, hi, n, t, u)` -/
def «range_cons_ewi_all» : MethodDef where
  name := "range_cons_ewi_all"
  params := ["lo", "hi", "n", "t", "u"]
  body := (.sendBlock (.send (.send (.range (.var "lo") (.var "hi") false) "each_cons" [(.var "n")]) "each_with_index" []) "all?" [] ["w", "i"] ["w", "i"] (.seq (.ite (.binop .gt (.send (.var "w") "[]" [(.int 0)]) (.var "t")) (.brk (.var "i")) .nil) (.binop .ne (.var "i") (.var "u"))))

/-- `def range_slice_wio_count(lo, hi, n, o, t, u)` -/
def «range_slice_wio_count» : MethodDef where
  name := "range_slice_wio_count"
  params := ["lo", "hi", "n", "o", "t", "u"]
  body := (.sendBlock (.send (.send (.range (.var "lo") (.var "hi") false) "each_slice" [(.var "n")]) "with_index" [(.var "o")]) "count" [] ["s", "i"] ["s", "i"] (.seq (.ite (.binop .gt (.send (.var "s") "[]" [(.int 0)]) (.var "t")) (.brk (.send (.var "s") "[]" [(.int 0)])) .nil) (.binop .lt (.var "i") (.var "u"))))

/-- `tests/programs/arr_range_slice_cons_wi_off.rb` のプログラム全体。 -/
def program : Program := [
  .defn «arr_cons_wio_any»,
  .defn «arr_slice_ewi_find»,
  .defn «range_cons_ewi_all»,
  .defn «range_slice_wio_count»,
  .expr (.pOut [(.call "arr_cons_wio_any" [(.arr [(.int 2), (.int 4), (.int 7)]), (.int 2), (.int 2), (.int 9)])]),
  .expr (.pOut [(.call "arr_cons_wio_any" [(.arr [(.int 5), (.int 3), (.int 2), (.int 7)]), (.int 2), (.int 3), (.int 9)])]),
  .expr (.pOut [(.call "arr_cons_wio_any" [(.arr [(.int 5), (.int 3), (.int 12), (.int 2)]), (.int 2), (.int (-1)), (.int 9)])]),
  .expr (.pOut [(.call "arr_slice_ewi_find" [(.arr [(.int 4), (.int 0), (.int 1), (.int 9), (.int 2), (.int 2)]), (.int 2), (.int 5)])]),
  .expr (.pOut [(.call "arr_slice_ewi_find" [(.arr [(.int 4), (.int 0), (.int 3), (.int 9), (.int 7), (.int 2)]), (.int 2), (.int 5)])]),
  .expr (.pOut [(.call "arr_slice_ewi_find" [(.arr [(.int 4), (.int 0), (.int 3), (.int 9), (.int 7), (.int 2)]), (.int 2), (.int 1)])]),
  .expr (.pOut [(.call "range_cons_ewi_all" [(.int 1), (.int 6), (.int 2), (.int 20), (.int 3)])]),
  .expr (.pOut [(.call "range_cons_ewi_all" [(.int 1), (.int 6), (.int 2), (.int 20), (.int 9)])]),
  .expr (.pOut [(.call "range_cons_ewi_all" [(.int 1), (.int 6), (.int 3), (.int 2), (.int 3)])]),
  .expr (.pOut [(.call "range_slice_wio_count" [(.int 1), (.int 10), (.int 3), (.int 5), (.int 20), (.int 7)])]),
  .expr (.pOut [(.call "range_slice_wio_count" [(.int 1), (.int 10), (.int 3), (.int (-2)), (.int 5), (.int 9)])]),
  .expr (.pOut [(.call "range_slice_wio_count" [(.int 5), (.int 1), (.int 2), (.int 4), (.int 0), (.int 0)])])]

end SpinelSem.FromRuby.ArrRangeSliceConsWiOff

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArrRangeSliceConsWiOff.Code

open SpinelSem

/-- `def arr_cons_wio_any(a, n, o, t)` を翻訳した Lean のコード（引数はローカル変数 `a`, `n`, `o`, `t`）。 -/
def «arr_cons_wio_any» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "a") "each_cons" [← var "n"]) "with_index" [← var "o"]) "any?" [] (blockM ["w", "i"] ["w", "i"] (do
    let _ ← if (← binop .gt (← dispatch call (← var "w") "[]" [← lit 0]) (← var "t")).truthy then (do
        breakM (← dispatch call (← var "w") "[]" [← lit 0])
      ) else (do
        pure .nil
      )
    binop .eq (← dispatch call (← var "w") "[]" [← lit 0]) (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_cons_wio_any_eq» (call : Callee) : denote call ArrRangeSliceConsWiOff.«arr_cons_wio_any».body = «arr_cons_wio_any» call := by
  simp only [ArrRangeSliceConsWiOff.«arr_cons_wio_any», «arr_cons_wio_any», denote_unfold] <;> rfl

/-- `def arr_slice_ewi_find(a, n, t)` を翻訳した Lean のコード（引数はローカル変数 `a`, `n`, `t`）。 -/
def «arr_slice_ewi_find» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "a") "each_slice" [← var "n"]) "each_with_index" []) "find" [] (blockM ["s", "i"] ["s", "i"] (do
    let _ ← if (← binop .gt (← var "i") (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .eq (← dispatch call (← var "s") "[]" [← lit 0]) (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_slice_ewi_find_eq» (call : Callee) : denote call ArrRangeSliceConsWiOff.«arr_slice_ewi_find».body = «arr_slice_ewi_find» call := by
  simp only [ArrRangeSliceConsWiOff.«arr_slice_ewi_find», «arr_slice_ewi_find», denote_unfold] <;> rfl

/-- `def range_cons_ewi_all(lo, hi, n, t, u)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `n`, `t`, `u`）。 -/
def «range_cons_ewi_all» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each_cons" [← var "n"]) "each_with_index" []) "all?" [] (blockM ["w", "i"] ["w", "i"] (do
    let _ ← if (← binop .gt (← dispatch call (← var "w") "[]" [← lit 0]) (← var "t")).truthy then (do
        breakM (← var "i")
      ) else (do
        pure .nil
      )
    binop .ne (← var "i") (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_cons_ewi_all_eq» (call : Callee) : denote call ArrRangeSliceConsWiOff.«range_cons_ewi_all».body = «range_cons_ewi_all» call := by
  simp only [ArrRangeSliceConsWiOff.«range_cons_ewi_all», «range_cons_ewi_all», denote_unfold] <;> rfl

/-- `def range_slice_wio_count(lo, hi, n, o, t, u)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `n`, `o`, `t`, `u`）。 -/
def «range_slice_wio_count» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each_slice" [← var "n"]) "with_index" [← var "o"]) "count" [] (blockM ["s", "i"] ["s", "i"] (do
    let _ ← if (← binop .gt (← dispatch call (← var "s") "[]" [← lit 0]) (← var "t")).truthy then (do
        breakM (← dispatch call (← var "s") "[]" [← lit 0])
      ) else (do
        pure .nil
      )
    binop .lt (← var "i") (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_slice_wio_count_eq» (call : Callee) : denote call ArrRangeSliceConsWiOff.«range_slice_wio_count».body = «range_slice_wio_count» call := by
  simp only [ArrRangeSliceConsWiOff.«range_slice_wio_count», «range_slice_wio_count», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ArrRangeSliceConsWiOff.Code
