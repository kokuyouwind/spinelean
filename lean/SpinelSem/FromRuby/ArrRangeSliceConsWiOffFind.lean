-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/arr_range_slice_cons_wi_off_find.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArrRangeSliceConsWiOffFind

open SpinelSem

/-- `def arr_cons_wio_find(a, n, o, t)` -/
def «arr_cons_wio_find» : MethodDef where
  name := "arr_cons_wio_find"
  params := ["a", "n", "o", "t"]
  body := (.sendBlock (.send (.send (.var "a") "each_cons" [(.var "n")]) "with_index" [(.var "o")]) "find" [] ["w", "i"] ["w", "i"] (.seq (.ite (.binop .gt (.send (.var "w") "[]" [(.int 0)]) (.var "t")) (.brk .nil) .nil) (.binop .eq (.send (.var "w") "[]" [(.int 0)]) (.var "i"))))

/-- `def arr_slice_wio_index(a, n, o, t)` -/
def «arr_slice_wio_index» : MethodDef where
  name := "arr_slice_wio_index"
  params := ["a", "n", "o", "t"]
  body := (.sendBlock (.send (.send (.var "a") "each_slice" [(.var "n")]) "with_index" [(.var "o")]) "find_index" [] ["s", "i"] ["s", "i"] (.seq (.ite (.binop .gt (.var "i") (.var "t")) (.brk .nil) .nil) (.binop .eq (.send (.var "s") "[]" [(.int 0)]) (.var "i"))))

/-- `def range_cons_wio_find(lo, hi, n, o, t, u)` -/
def «range_cons_wio_find» : MethodDef where
  name := "range_cons_wio_find"
  params := ["lo", "hi", "n", "o", "t", "u"]
  body := (.sendBlock (.send (.send (.range (.var "lo") (.var "hi") false) "each_cons" [(.var "n")]) "with_index" [(.var "o")]) "find" [] ["w", "i"] ["w", "i"] (.seq (.ite (.binop .gt (.send (.var "w") "[]" [(.int 0)]) (.var "t")) (.brk .nil) .nil) (.binop .eq (.var "i") (.var "u"))))

/-- `def range_slice_wio_find(lo, hi, n, o, t, u)` -/
def «range_slice_wio_find» : MethodDef where
  name := "range_slice_wio_find"
  params := ["lo", "hi", "n", "o", "t", "u"]
  body := (.sendBlock (.send (.send (.range (.var "lo") (.var "hi") false) "each_slice" [(.var "n")]) "with_index" [(.var "o")]) "find" [] ["s", "i"] ["s", "i"] (.seq (.ite (.binop .gt (.send (.var "s") "[]" [(.int 0)]) (.var "t")) (.brk .nil) .nil) (.binop .ge (.var "i") (.var "u"))))

/-- `tests/programs/arr_range_slice_cons_wi_off_find.rb` のプログラム全体。 -/
def program : Program := [
  .defn «arr_cons_wio_find»,
  .defn «arr_slice_wio_index»,
  .defn «range_cons_wio_find»,
  .defn «range_slice_wio_find»,
  .expr (.pOut [(.call "arr_cons_wio_find" [(.arr [(.int 2), (.int 4), (.int 7), (.int 9)]), (.int 2), (.int 3), (.int 20)])]),
  .expr (.pOut [(.call "arr_cons_wio_find" [(.arr [(.int 5), (.int 3), (.int 2)]), (.int 2), (.int 0), (.int 20)])]),
  .expr (.pOut [(.call "arr_cons_wio_find" [(.arr [(.int 2), (.int 30), (.int 7), (.int 9)]), (.int 2), (.int 5), (.int 20)])]),
  .expr (.pOut [(.call "arr_slice_wio_index" [(.arr [(.int 4), (.int 0), (.int 6), (.int 9), (.int 2), (.int 2)]), (.int 2), (.int 5), (.int 9)])]),
  .expr (.pOut [(.call "arr_slice_wio_index" [(.arr [(.int 4), (.int 0), (.int 3), (.int 9), (.int 7), (.int 2)]), (.int 2), (.int 5), (.int 9)])]),
  .expr (.pOut [(.call "arr_slice_wio_index" [(.arr [(.int 4), (.int 0), (.int 3), (.int 9), (.int 7), (.int 2)]), (.int 2), (.int (-1)), (.int 0)])]),
  .expr (.pOut [(.call "range_cons_wio_find" [(.int 1), (.int 6), (.int 2), (.int 10), (.int 20), (.int 12)])]),
  .expr (.pOut [(.call "range_cons_wio_find" [(.int 1), (.int 6), (.int 2), (.int 10), (.int 20), (.int 30)])]),
  .expr (.pOut [(.call "range_cons_wio_find" [(.int 1), (.int 6), (.int 3), (.int (-3)), (.int 2), (.int (-1))])]),
  .expr (.pOut [(.call "range_slice_wio_find" [(.int 1), (.int 10), (.int 3), (.int 4), (.int 20), (.int 6)])]),
  .expr (.pOut [(.call "range_slice_wio_find" [(.int 1), (.int 10), (.int 3), (.int (-2)), (.int 20), (.int 9)])]),
  .expr (.pOut [(.call "range_slice_wio_find" [(.int 1), (.int 10), (.int 3), (.int 0), (.int 3), (.int 2)])])]

end SpinelSem.FromRuby.ArrRangeSliceConsWiOffFind

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArrRangeSliceConsWiOffFind.Code

open SpinelSem

/-- `def arr_cons_wio_find(a, n, o, t)` を翻訳した Lean のコード（引数はローカル変数 `a`, `n`, `o`, `t`）。 -/
def «arr_cons_wio_find» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "a") "each_cons" [← var "n"]) "with_index" [← var "o"]) "find" [] (blockM ["w", "i"] ["w", "i"] (do
    let _ ← if (← binop .gt (← dispatch call (← var "w") "[]" [← lit 0]) (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .eq (← dispatch call (← var "w") "[]" [← lit 0]) (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_cons_wio_find_eq» (call : Callee) : denote call ArrRangeSliceConsWiOffFind.«arr_cons_wio_find».body = «arr_cons_wio_find» call := by
  simp only [ArrRangeSliceConsWiOffFind.«arr_cons_wio_find», «arr_cons_wio_find», denote_unfold] <;> rfl

/-- `def arr_slice_wio_index(a, n, o, t)` を翻訳した Lean のコード（引数はローカル変数 `a`, `n`, `o`, `t`）。 -/
def «arr_slice_wio_index» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "a") "each_slice" [← var "n"]) "with_index" [← var "o"]) "find_index" [] (blockM ["s", "i"] ["s", "i"] (do
    let _ ← if (← binop .gt (← var "i") (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .eq (← dispatch call (← var "s") "[]" [← lit 0]) (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_slice_wio_index_eq» (call : Callee) : denote call ArrRangeSliceConsWiOffFind.«arr_slice_wio_index».body = «arr_slice_wio_index» call := by
  simp only [ArrRangeSliceConsWiOffFind.«arr_slice_wio_index», «arr_slice_wio_index», denote_unfold] <;> rfl

/-- `def range_cons_wio_find(lo, hi, n, o, t, u)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `n`, `o`, `t`, `u`）。 -/
def «range_cons_wio_find» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each_cons" [← var "n"]) "with_index" [← var "o"]) "find" [] (blockM ["w", "i"] ["w", "i"] (do
    let _ ← if (← binop .gt (← dispatch call (← var "w") "[]" [← lit 0]) (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .eq (← var "i") (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_cons_wio_find_eq» (call : Callee) : denote call ArrRangeSliceConsWiOffFind.«range_cons_wio_find».body = «range_cons_wio_find» call := by
  simp only [ArrRangeSliceConsWiOffFind.«range_cons_wio_find», «range_cons_wio_find», denote_unfold] <;> rfl

/-- `def range_slice_wio_find(lo, hi, n, o, t, u)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `n`, `o`, `t`, `u`）。 -/
def «range_slice_wio_find» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each_slice" [← var "n"]) "with_index" [← var "o"]) "find" [] (blockM ["s", "i"] ["s", "i"] (do
    let _ ← if (← binop .gt (← dispatch call (← var "s") "[]" [← lit 0]) (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .ge (← var "i") (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_slice_wio_find_eq» (call : Callee) : denote call ArrRangeSliceConsWiOffFind.«range_slice_wio_find».body = «range_slice_wio_find» call := by
  simp only [ArrRangeSliceConsWiOffFind.«range_slice_wio_find», «range_slice_wio_find», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ArrRangeSliceConsWiOffFind.Code
