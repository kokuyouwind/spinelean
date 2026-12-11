-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/arr_range_slice_cons_wi_count_none.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArrRangeSliceConsWiCountNone

open SpinelSem

/-- `def arr_cons_wio_count(a, n, o, t, u)` -/
def «arr_cons_wio_count» : MethodDef where
  name := "arr_cons_wio_count"
  params := ["a", "n", "o", "t", "u"]
  body := (.sendBlock (.send (.send (.var "a") "each_cons" [(.var "n")]) "with_index" [(.var "o")]) "count" [] ["w", "i"] ["w", "i"] (.seq (.ite (.binop .gt (.send (.var "w") "[]" [(.int 0)]) (.var "t")) (.brk (.send (.var "w") "[]" [(.int 0)])) .nil) (.binop .lt (.var "i") (.var "u"))))

/-- `def arr_slice_ewi_none(a, n, t, u)` -/
def «arr_slice_ewi_none» : MethodDef where
  name := "arr_slice_ewi_none"
  params := ["a", "n", "t", "u"]
  body := (.sendBlock (.send (.send (.var "a") "each_slice" [(.var "n")]) "each_with_index" []) "none?" [] ["s", "i"] ["s", "i"] (.seq (.ite (.binop .gt (.send (.var "s") "[]" [(.int 0)]) (.var "t")) (.brk (.var "i")) .nil) (.binop .eq (.var "i") (.var "u"))))

/-- `def range_cons_wio_none(lo, hi, n, o, t, u)` -/
def «range_cons_wio_none» : MethodDef where
  name := "range_cons_wio_none"
  params := ["lo", "hi", "n", "o", "t", "u"]
  body := (.sendBlock (.send (.send (.range (.var "lo") (.var "hi") false) "each_cons" [(.var "n")]) "with_index" [(.var "o")]) "none?" [] ["w", "i"] ["w", "i"] (.seq (.ite (.binop .gt (.send (.var "w") "[]" [(.int 0)]) (.var "t")) (.brk (.send (.var "w") "[]" [(.int 0)])) .nil) (.binop .eq (.var "i") (.var "u"))))

/-- `def range_cons_ewi_count(lo, hi, n, t, u)` -/
def «range_cons_ewi_count» : MethodDef where
  name := "range_cons_ewi_count"
  params := ["lo", "hi", "n", "t", "u"]
  body := (.sendBlock (.send (.send (.range (.var "lo") (.var "hi") false) "each_cons" [(.var "n")]) "each_with_index" []) "count" [] ["w", "i"] ["w", "i"] (.seq (.ite (.binop .gt (.send (.var "w") "[]" [(.int 0)]) (.var "t")) (.brk (.var "i")) .nil) (.binop .lt (.send (.var "w") "[]" [(.int 0)]) (.var "u"))))

/-- `tests/programs/arr_range_slice_cons_wi_count_none.rb` のプログラム全体。 -/
def program : Program := [
  .defn «arr_cons_wio_count»,
  .defn «arr_slice_ewi_none»,
  .defn «range_cons_wio_none»,
  .defn «range_cons_ewi_count»,
  .expr (.pOut [(.call "arr_cons_wio_count" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5), (.int 9)]), (.int 2), (.int 10), (.int 20), (.int 13)])]),
  .expr (.pOut [(.call "arr_cons_wio_count" [(.arr [(.int 3), (.int 1), (.int 40), (.int 1), (.int 5), (.int 9)]), (.int 2), (.int 10), (.int 20), (.int 13)])]),
  .expr (.pOut [(.call "arr_slice_ewi_none" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4), (.int 5), (.int 6), (.int 7)]), (.int 3), (.int 20), (.int 2)])]),
  .expr (.pOut [(.call "arr_slice_ewi_none" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4), (.int 5), (.int 6), (.int 7)]), (.int 3), (.int 20), (.int 5)])]),
  .expr (.pOut [(.call "arr_slice_ewi_none" [(.arr [(.int 1), (.int 2), (.int 30), (.int 4), (.int 5), (.int 6), (.int 7)]), (.int 2), (.int 20), (.int 3)])]),
  .expr (.pOut [(.call "range_cons_wio_none" [(.int 1), (.int 6), (.int 2), (.int 10), (.int 20), (.int 12)])]),
  .expr (.pOut [(.call "range_cons_wio_none" [(.int 1), (.int 6), (.int 2), (.int 10), (.int 20), (.int 30)])]),
  .expr (.pOut [(.call "range_cons_wio_none" [(.int 1), (.int 30), (.int 3), (.int (-3)), (.int 5), (.int 30)])]),
  .expr (.pOut [(.call "range_cons_ewi_count" [(.int 1), (.int 8), (.int 3), (.int 20), (.int 4)])]),
  .expr (.pOut [(.call "range_cons_ewi_count" [(.int 1), (.int 8), (.int 3), (.int 3), (.int 4)])])]

end SpinelSem.FromRuby.ArrRangeSliceConsWiCountNone

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArrRangeSliceConsWiCountNone.Code

open SpinelSem

/-- `def arr_cons_wio_count(a, n, o, t, u)` を翻訳した Lean のコード（引数はローカル変数 `a`, `n`, `o`, `t`, `u`）。 -/
def «arr_cons_wio_count» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "a") "each_cons" [← var "n"]) "with_index" [← var "o"]) "count" [] (blockM ["w", "i"] ["w", "i"] (do
    let _ ← if (← binop .gt (← dispatch call (← var "w") "[]" [← lit 0]) (← var "t")).truthy then (do
        breakM (← dispatch call (← var "w") "[]" [← lit 0])
      ) else (do
        pure .nil
      )
    binop .lt (← var "i") (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_cons_wio_count_eq» (call : Callee) : denote call ArrRangeSliceConsWiCountNone.«arr_cons_wio_count».body = «arr_cons_wio_count» call := by
  simp only [ArrRangeSliceConsWiCountNone.«arr_cons_wio_count», «arr_cons_wio_count», denote_unfold] <;> rfl

/-- `def arr_slice_ewi_none(a, n, t, u)` を翻訳した Lean のコード（引数はローカル変数 `a`, `n`, `t`, `u`）。 -/
def «arr_slice_ewi_none» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "a") "each_slice" [← var "n"]) "each_with_index" []) "none?" [] (blockM ["s", "i"] ["s", "i"] (do
    let _ ← if (← binop .gt (← dispatch call (← var "s") "[]" [← lit 0]) (← var "t")).truthy then (do
        breakM (← var "i")
      ) else (do
        pure .nil
      )
    binop .eq (← var "i") (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_slice_ewi_none_eq» (call : Callee) : denote call ArrRangeSliceConsWiCountNone.«arr_slice_ewi_none».body = «arr_slice_ewi_none» call := by
  simp only [ArrRangeSliceConsWiCountNone.«arr_slice_ewi_none», «arr_slice_ewi_none», denote_unfold] <;> rfl

/-- `def range_cons_wio_none(lo, hi, n, o, t, u)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `n`, `o`, `t`, `u`）。 -/
def «range_cons_wio_none» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each_cons" [← var "n"]) "with_index" [← var "o"]) "none?" [] (blockM ["w", "i"] ["w", "i"] (do
    let _ ← if (← binop .gt (← dispatch call (← var "w") "[]" [← lit 0]) (← var "t")).truthy then (do
        breakM (← dispatch call (← var "w") "[]" [← lit 0])
      ) else (do
        pure .nil
      )
    binop .eq (← var "i") (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_cons_wio_none_eq» (call : Callee) : denote call ArrRangeSliceConsWiCountNone.«range_cons_wio_none».body = «range_cons_wio_none» call := by
  simp only [ArrRangeSliceConsWiCountNone.«range_cons_wio_none», «range_cons_wio_none», denote_unfold] <;> rfl

/-- `def range_cons_ewi_count(lo, hi, n, t, u)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `n`, `t`, `u`）。 -/
def «range_cons_ewi_count» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each_cons" [← var "n"]) "each_with_index" []) "count" [] (blockM ["w", "i"] ["w", "i"] (do
    let _ ← if (← binop .gt (← dispatch call (← var "w") "[]" [← lit 0]) (← var "t")).truthy then (do
        breakM (← var "i")
      ) else (do
        pure .nil
      )
    binop .lt (← dispatch call (← var "w") "[]" [← lit 0]) (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_cons_ewi_count_eq» (call : Callee) : denote call ArrRangeSliceConsWiCountNone.«range_cons_ewi_count».body = «range_cons_ewi_count» call := by
  simp only [ArrRangeSliceConsWiCountNone.«range_cons_ewi_count», «range_cons_ewi_count», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ArrRangeSliceConsWiCountNone.Code
