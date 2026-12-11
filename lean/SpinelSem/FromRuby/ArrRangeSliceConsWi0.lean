-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/arr_range_slice_cons_wi0.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArrRangeSliceConsWi0

open SpinelSem

/-- `def arr_cons_wi_any(a, n, t)` -/
def «arr_cons_wi_any» : MethodDef where
  name := "arr_cons_wi_any"
  params := ["a", "n", "t"]
  body := (.sendBlock (.send (.send (.var "a") "each_cons" [(.var "n")]) "with_index" []) "any?" [] ["w", "i"] ["w", "i"] (.seq (.ite (.binop .gt (.send (.var "w") "[]" [(.int 0)]) (.var "t")) (.brk (.send (.var "w") "[]" [(.int 0)])) .nil) (.binop .eq (.send (.var "w") "[]" [(.int 0)]) (.var "i"))))

/-- `def arr_slice_wi_index(a, n, t)` -/
def «arr_slice_wi_index» : MethodDef where
  name := "arr_slice_wi_index"
  params := ["a", "n", "t"]
  body := (.sendBlock (.send (.send (.var "a") "each_slice" [(.var "n")]) "with_index" []) "find_index" [] ["s", "i"] ["s", "i"] (.seq (.ite (.binop .gt (.var "i") (.var "t")) (.brk .nil) .nil) (.binop .eq (.send (.var "s") "[]" [(.int 0)]) (.var "i"))))

/-- `def range_cons_wi_all(lo, hi, n, t, u)` -/
def «range_cons_wi_all» : MethodDef where
  name := "range_cons_wi_all"
  params := ["lo", "hi", "n", "t", "u"]
  body := (.sendBlock (.send (.send (.range (.var "lo") (.var "hi") false) "each_cons" [(.var "n")]) "with_index" []) "all?" [] ["w", "i"] ["w", "i"] (.seq (.ite (.binop .gt (.send (.var "w") "[]" [(.int 0)]) (.var "t")) (.brk (.var "i")) .nil) (.binop .ne (.var "i") (.var "u"))))

/-- `def range_slice_wi_count(lo, hi, n, t, u)` -/
def «range_slice_wi_count» : MethodDef where
  name := "range_slice_wi_count"
  params := ["lo", "hi", "n", "t", "u"]
  body := (.sendBlock (.send (.send (.range (.var "lo") (.var "hi") false) "each_slice" [(.var "n")]) "with_index" []) "count" [] ["s", "i"] ["s", "i"] (.seq (.ite (.binop .gt (.send (.var "s") "[]" [(.int 0)]) (.var "t")) (.brk (.send (.var "s") "[]" [(.int 0)])) .nil) (.binop .lt (.var "i") (.var "u"))))

/-- `tests/programs/arr_range_slice_cons_wi0.rb` のプログラム全体。 -/
def program : Program := [
  .defn «arr_cons_wi_any»,
  .defn «arr_slice_wi_index»,
  .defn «range_cons_wi_all»,
  .defn «range_slice_wi_count»,
  .expr (.pOut [(.call "arr_cons_wi_any" [(.arr [(.int 5), (.int 3), (.int 2), (.int 7)]), (.int 2), (.int 9)])]),
  .expr (.pOut [(.call "arr_cons_wi_any" [(.arr [(.int 5), (.int 3), (.int 4), (.int 7)]), (.int 2), (.int 9)])]),
  .expr (.pOut [(.call "arr_cons_wi_any" [(.arr [(.int 5), (.int 3), (.int 12), (.int 2)]), (.int 2), (.int 9)])]),
  .expr (.pOut [(.call "arr_cons_wi_any" [(.arr [(.int 1), (.int 2)]), (.int 3), (.int 0)])]),
  .expr (.pOut [(.call "arr_slice_wi_index" [(.arr [(.int 4), (.int 0), (.int 1), (.int 9), (.int 2), (.int 2)]), (.int 2), (.int 5)])]),
  .expr (.pOut [(.call "arr_slice_wi_index" [(.arr [(.int 4), (.int 0), (.int 3), (.int 9), (.int 7), (.int 2)]), (.int 2), (.int 5)])]),
  .expr (.pOut [(.call "arr_slice_wi_index" [(.arr []), (.int 2), (.int 0)])]),
  .expr (.pOut [(.call "range_cons_wi_all" [(.int 1), (.int 6), (.int 2), (.int 20), (.int 3)])]),
  .expr (.pOut [(.call "range_cons_wi_all" [(.int 1), (.int 6), (.int 2), (.int 20), (.int 9)])]),
  .expr (.pOut [(.call "range_cons_wi_all" [(.int 1), (.int 6), (.int 3), (.int 2), (.int 3)])]),
  .expr (.pOut [(.call "range_slice_wi_count" [(.int 1), (.int 10), (.int 3), (.int 20), (.int 2)])]),
  .expr (.pOut [(.call "range_slice_wi_count" [(.int 1), (.int 10), (.int 3), (.int 5), (.int 9)])]),
  .expr (.pOut [(.call "range_slice_wi_count" [(.int 5), (.int 1), (.int 2), (.int 0), (.int 0)])])]

end SpinelSem.FromRuby.ArrRangeSliceConsWi0

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArrRangeSliceConsWi0.Code

open SpinelSem

/-- `def arr_cons_wi_any(a, n, t)` を翻訳した Lean のコード（引数はローカル変数 `a`, `n`, `t`）。 -/
def «arr_cons_wi_any» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "a") "each_cons" [← var "n"]) "with_index" []) "any?" [] (blockM ["w", "i"] ["w", "i"] (do
    let _ ← if (← binop .gt (← dispatch call (← var "w") "[]" [← lit 0]) (← var "t")).truthy then (do
        breakM (← dispatch call (← var "w") "[]" [← lit 0])
      ) else (do
        pure .nil
      )
    binop .eq (← dispatch call (← var "w") "[]" [← lit 0]) (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_cons_wi_any_eq» (call : Callee) : denote call ArrRangeSliceConsWi0.«arr_cons_wi_any».body = «arr_cons_wi_any» call := by
  simp only [ArrRangeSliceConsWi0.«arr_cons_wi_any», «arr_cons_wi_any», denote_unfold] <;> rfl

/-- `def arr_slice_wi_index(a, n, t)` を翻訳した Lean のコード（引数はローカル変数 `a`, `n`, `t`）。 -/
def «arr_slice_wi_index» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "a") "each_slice" [← var "n"]) "with_index" []) "find_index" [] (blockM ["s", "i"] ["s", "i"] (do
    let _ ← if (← binop .gt (← var "i") (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .eq (← dispatch call (← var "s") "[]" [← lit 0]) (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_slice_wi_index_eq» (call : Callee) : denote call ArrRangeSliceConsWi0.«arr_slice_wi_index».body = «arr_slice_wi_index» call := by
  simp only [ArrRangeSliceConsWi0.«arr_slice_wi_index», «arr_slice_wi_index», denote_unfold] <;> rfl

/-- `def range_cons_wi_all(lo, hi, n, t, u)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `n`, `t`, `u`）。 -/
def «range_cons_wi_all» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each_cons" [← var "n"]) "with_index" []) "all?" [] (blockM ["w", "i"] ["w", "i"] (do
    let _ ← if (← binop .gt (← dispatch call (← var "w") "[]" [← lit 0]) (← var "t")).truthy then (do
        breakM (← var "i")
      ) else (do
        pure .nil
      )
    binop .ne (← var "i") (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_cons_wi_all_eq» (call : Callee) : denote call ArrRangeSliceConsWi0.«range_cons_wi_all».body = «range_cons_wi_all» call := by
  simp only [ArrRangeSliceConsWi0.«range_cons_wi_all», «range_cons_wi_all», denote_unfold] <;> rfl

/-- `def range_slice_wi_count(lo, hi, n, t, u)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `n`, `t`, `u`）。 -/
def «range_slice_wi_count» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each_slice" [← var "n"]) "with_index" []) "count" [] (blockM ["s", "i"] ["s", "i"] (do
    let _ ← if (← binop .gt (← dispatch call (← var "s") "[]" [← lit 0]) (← var "t")).truthy then (do
        breakM (← dispatch call (← var "s") "[]" [← lit 0])
      ) else (do
        pure .nil
      )
    binop .lt (← var "i") (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_slice_wi_count_eq» (call : Callee) : denote call ArrRangeSliceConsWi0.«range_slice_wi_count».body = «range_slice_wi_count» call := by
  simp only [ArrRangeSliceConsWi0.«range_slice_wi_count», «range_slice_wi_count», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ArrRangeSliceConsWi0.Code
