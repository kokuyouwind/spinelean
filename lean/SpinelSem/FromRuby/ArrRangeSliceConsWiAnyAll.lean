-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/arr_range_slice_cons_wi_any_all.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArrRangeSliceConsWiAnyAll

open SpinelSem

/-- `def arr_slice_wio_any(a, n, o, t, u)` -/
def «arr_slice_wio_any» : MethodDef where
  name := "arr_slice_wio_any"
  params := ["a", "n", "o", "t", "u"]
  body := (.sendBlock (.send (.send (.var "a") "each_slice" [(.var "n")]) "with_index" [(.var "o")]) "any?" [] ["s", "i"] ["s", "i"] (.seq (.ite (.binop .gt (.send (.var "s") "[]" [(.int 0)]) (.var "t")) (.brk (.var "i")) .nil) (.binop .eq (.var "i") (.var "u"))))

/-- `def range_cons_wio_any(lo, hi, n, o, t, u)` -/
def «range_cons_wio_any» : MethodDef where
  name := "range_cons_wio_any"
  params := ["lo", "hi", "n", "o", "t", "u"]
  body := (.sendBlock (.send (.send (.range (.var "lo") (.var "hi") false) "each_cons" [(.var "n")]) "with_index" [(.var "o")]) "any?" [] ["w", "i"] ["w", "i"] (.seq (.ite (.binop .gt (.send (.var "w") "[]" [(.int 0)]) (.var "t")) (.brk (.send (.var "w") "[]" [(.int 0)])) .nil) (.binop .eq (.var "i") (.var "u"))))

/-- `def arr_slice_ewi_count(a, n, t, u)` -/
def «arr_slice_ewi_count» : MethodDef where
  name := "arr_slice_ewi_count"
  params := ["a", "n", "t", "u"]
  body := (.sendBlock (.send (.send (.var "a") "each_slice" [(.var "n")]) "each_with_index" []) "count" [] ["s", "i"] ["s", "i"] (.seq (.ite (.binop .gt (.send (.var "s") "[]" [(.int 0)]) (.var "t")) (.brk (.var "i")) .nil) (.binop .lt (.send (.var "s") "[]" [(.int 0)]) (.var "u"))))

/-- `def range_slice_ewi_all(lo, hi, n, t, u)` -/
def «range_slice_ewi_all» : MethodDef where
  name := "range_slice_ewi_all"
  params := ["lo", "hi", "n", "t", "u"]
  body := (.sendBlock (.send (.send (.range (.var "lo") (.var "hi") false) "each_slice" [(.var "n")]) "each_with_index" []) "all?" [] ["s", "i"] ["s", "i"] (.seq (.ite (.binop .gt (.send (.var "s") "[]" [(.int 0)]) (.var "t")) (.brk (.send (.var "s") "[]" [(.int 0)])) .nil) (.binop .ne (.var "i") (.var "u"))))

/-- `tests/programs/arr_range_slice_cons_wi_any_all.rb` のプログラム全体。 -/
def program : Program := [
  .defn «arr_slice_wio_any»,
  .defn «range_cons_wio_any»,
  .defn «arr_slice_ewi_count»,
  .defn «range_slice_ewi_all»,
  .expr (.pOut [(.call "arr_slice_wio_any" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4), (.int 5), (.int 6), (.int 7)]), (.int 3), (.int 10), (.int 20), (.int 12)])]),
  .expr (.pOut [(.call "arr_slice_wio_any" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4), (.int 5), (.int 6), (.int 7)]), (.int 3), (.int 10), (.int 20), (.int 15)])]),
  .expr (.pOut [(.call "arr_slice_wio_any" [(.arr [(.int 1), (.int 2), (.int 30), (.int 4), (.int 5), (.int 6), (.int 7)]), (.int 2), (.int 10), (.int 20), (.int 13)])]),
  .expr (.pOut [(.call "range_cons_wio_any" [(.int 1), (.int 7), (.int 3), (.int 10), (.int 20), (.int 12)])]),
  .expr (.pOut [(.call "range_cons_wio_any" [(.int 1), (.int 7), (.int 3), (.int 10), (.int 20), (.int 30)])]),
  .expr (.pOut [(.call "range_cons_wio_any" [(.int 1), (.int 30), (.int 4), (.int (-2)), (.int 6), (.int 20)])]),
  .expr (.pOut [(.call "arr_slice_ewi_count" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5), (.int 9), (.int 2)]), (.int 2), (.int 20), (.int 5)])]),
  .expr (.pOut [(.call "arr_slice_ewi_count" [(.arr [(.int 3), (.int 1), (.int 40), (.int 1), (.int 5), (.int 9)]), (.int 2), (.int 20), (.int 4)])]),
  .expr (.pOut [(.call "range_slice_ewi_all" [(.int 1), (.int 7), (.int 3), (.int 20), (.int 5)])]),
  .expr (.pOut [(.call "range_slice_ewi_all" [(.int 1), (.int 7), (.int 3), (.int 20), (.int 1)])]),
  .expr (.pOut [(.call "range_slice_ewi_all" [(.int 1), (.int 30), (.int 4), (.int 6), (.int 5)])])]

end SpinelSem.FromRuby.ArrRangeSliceConsWiAnyAll

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArrRangeSliceConsWiAnyAll.Code

open SpinelSem

/-- `def arr_slice_wio_any(a, n, o, t, u)` を翻訳した Lean のコード（引数はローカル変数 `a`, `n`, `o`, `t`, `u`）。 -/
def «arr_slice_wio_any» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "a") "each_slice" [← var "n"]) "with_index" [← var "o"]) "any?" [] (blockM ["s", "i"] ["s", "i"] (do
    let _ ← if (← binop .gt (← dispatch call (← var "s") "[]" [← lit 0]) (← var "t")).truthy then (do
        breakM (← var "i")
      ) else (do
        pure .nil
      )
    binop .eq (← var "i") (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_slice_wio_any_eq» (call : Callee) : denote call ArrRangeSliceConsWiAnyAll.«arr_slice_wio_any».body = «arr_slice_wio_any» call := by
  simp only [ArrRangeSliceConsWiAnyAll.«arr_slice_wio_any», «arr_slice_wio_any», denote_unfold] <;> rfl

/-- `def range_cons_wio_any(lo, hi, n, o, t, u)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `n`, `o`, `t`, `u`）。 -/
def «range_cons_wio_any» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each_cons" [← var "n"]) "with_index" [← var "o"]) "any?" [] (blockM ["w", "i"] ["w", "i"] (do
    let _ ← if (← binop .gt (← dispatch call (← var "w") "[]" [← lit 0]) (← var "t")).truthy then (do
        breakM (← dispatch call (← var "w") "[]" [← lit 0])
      ) else (do
        pure .nil
      )
    binop .eq (← var "i") (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_cons_wio_any_eq» (call : Callee) : denote call ArrRangeSliceConsWiAnyAll.«range_cons_wio_any».body = «range_cons_wio_any» call := by
  simp only [ArrRangeSliceConsWiAnyAll.«range_cons_wio_any», «range_cons_wio_any», denote_unfold] <;> rfl

/-- `def arr_slice_ewi_count(a, n, t, u)` を翻訳した Lean のコード（引数はローカル変数 `a`, `n`, `t`, `u`）。 -/
def «arr_slice_ewi_count» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "a") "each_slice" [← var "n"]) "each_with_index" []) "count" [] (blockM ["s", "i"] ["s", "i"] (do
    let _ ← if (← binop .gt (← dispatch call (← var "s") "[]" [← lit 0]) (← var "t")).truthy then (do
        breakM (← var "i")
      ) else (do
        pure .nil
      )
    binop .lt (← dispatch call (← var "s") "[]" [← lit 0]) (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_slice_ewi_count_eq» (call : Callee) : denote call ArrRangeSliceConsWiAnyAll.«arr_slice_ewi_count».body = «arr_slice_ewi_count» call := by
  simp only [ArrRangeSliceConsWiAnyAll.«arr_slice_ewi_count», «arr_slice_ewi_count», denote_unfold] <;> rfl

/-- `def range_slice_ewi_all(lo, hi, n, t, u)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `n`, `t`, `u`）。 -/
def «range_slice_ewi_all» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each_slice" [← var "n"]) "each_with_index" []) "all?" [] (blockM ["s", "i"] ["s", "i"] (do
    let _ ← if (← binop .gt (← dispatch call (← var "s") "[]" [← lit 0]) (← var "t")).truthy then (do
        breakM (← dispatch call (← var "s") "[]" [← lit 0])
      ) else (do
        pure .nil
      )
    binop .ne (← var "i") (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_slice_ewi_all_eq» (call : Callee) : denote call ArrRangeSliceConsWiAnyAll.«range_slice_ewi_all».body = «range_slice_ewi_all» call := by
  simp only [ArrRangeSliceConsWiAnyAll.«range_slice_ewi_all», «range_slice_ewi_all», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ArrRangeSliceConsWiAnyAll.Code
