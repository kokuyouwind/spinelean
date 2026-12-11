-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/range_slice_cons_wi_off_index.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RangeSliceConsWiOffIndex

open SpinelSem

/-- `def range_cons_wio_index(lo, hi, n, o, t, u)` -/
def «range_cons_wio_index» : MethodDef where
  name := "range_cons_wio_index"
  params := ["lo", "hi", "n", "o", "t", "u"]
  body := (.sendBlock (.send (.send (.range (.var "lo") (.var "hi") false) "each_cons" [(.var "n")]) "with_index" [(.var "o")]) "find_index" [] ["w", "i"] ["w", "i"] (.seq (.ite (.binop .gt (.send (.var "w") "[]" [(.int 0)]) (.var "t")) (.brk .nil) .nil) (.binop .ge (.var "i") (.var "u"))))

/-- `def range_slice_wio_index(lo, hi, n, o, t, u)` -/
def «range_slice_wio_index» : MethodDef where
  name := "range_slice_wio_index"
  params := ["lo", "hi", "n", "o", "t", "u"]
  body := (.sendBlock (.send (.send (.range (.var "lo") (.var "hi") false) "each_slice" [(.var "n")]) "with_index" [(.var "o")]) "find_index" [] ["s", "i"] ["s", "i"] (.seq (.ite (.binop .gt (.var "i") (.var "t")) (.brk .nil) .nil) (.binop .ge (.send (.var "s") "[]" [(.int 0)]) (.var "u"))))

/-- `def range_cons_ewi_index(lo, hi, n, t, u)` -/
def «range_cons_ewi_index» : MethodDef where
  name := "range_cons_ewi_index"
  params := ["lo", "hi", "n", "t", "u"]
  body := (.sendBlock (.send (.send (.range (.var "lo") (.var "hi") false) "each_cons" [(.var "n")]) "each_with_index" []) "find_index" [] ["w", "i"] ["w", "i"] (.seq (.ite (.binop .gt (.var "i") (.var "t")) (.brk .nil) .nil) (.binop .eq (.send (.var "w") "[]" [(.int 0)]) (.var "u"))))

/-- `def range_slice_ewi_index(lo, hi, n, t, u)` -/
def «range_slice_ewi_index» : MethodDef where
  name := "range_slice_ewi_index"
  params := ["lo", "hi", "n", "t", "u"]
  body := (.sendBlock (.send (.send (.range (.var "lo") (.var "hi") false) "each_slice" [(.var "n")]) "each_with_index" []) "find_index" [] ["s", "i"] ["s", "i"] (.seq (.ite (.binop .gt (.send (.var "s") "[]" [(.int 0)]) (.var "t")) (.brk .nil) .nil) (.binop .eq (.var "i") (.var "u"))))

/-- `tests/programs/range_slice_cons_wi_off_index.rb` のプログラム全体。 -/
def program : Program := [
  .defn «range_cons_wio_index»,
  .defn «range_slice_wio_index»,
  .defn «range_cons_ewi_index»,
  .defn «range_slice_ewi_index»,
  .expr (.pOut [(.call "range_cons_wio_index" [(.int 1), (.int 6), (.int 2), (.int 10), (.int 20), (.int 11)])]),
  .expr (.pOut [(.call "range_cons_wio_index" [(.int 1), (.int 6), (.int 2), (.int 10), (.int 20), (.int 30)])]),
  .expr (.pOut [(.call "range_cons_wio_index" [(.int 1), (.int 6), (.int 3), (.int (-3)), (.int 2), (.int (-1))])]),
  .expr (.pOut [(.call "range_slice_wio_index" [(.int 1), (.int 10), (.int 3), (.int 4), (.int 20), (.int 10)])]),
  .expr (.pOut [(.call "range_slice_wio_index" [(.int 1), (.int 10), (.int 3), (.int (-2)), (.int 20), (.int 30)])]),
  .expr (.pOut [(.call "range_slice_wio_index" [(.int 1), (.int 10), (.int 3), (.int 0), (.int 1), (.int 7)])]),
  .expr (.pOut [(.call "range_cons_ewi_index" [(.int 3), (.int 9), (.int 2), (.int 10), (.int 3)])]),
  .expr (.pOut [(.call "range_cons_ewi_index" [(.int 3), (.int 9), (.int 2), (.int 10), (.int 20)])]),
  .expr (.pOut [(.call "range_cons_ewi_index" [(.int 3), (.int 9), (.int 2), (.int 1), (.int 7)])]),
  .expr (.pOut [(.call "range_slice_ewi_index" [(.int 1), (.int 10), (.int 3), (.int 20), (.int 2)])]),
  .expr (.pOut [(.call "range_slice_ewi_index" [(.int 1), (.int 10), (.int 3), (.int 20), (.int 9)])]),
  .expr (.pOut [(.call "range_slice_ewi_index" [(.int 1), (.int 10), (.int 3), (.int 3), (.int 2)])])]

end SpinelSem.FromRuby.RangeSliceConsWiOffIndex

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RangeSliceConsWiOffIndex.Code

open SpinelSem

/-- `def range_cons_wio_index(lo, hi, n, o, t, u)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `n`, `o`, `t`, `u`）。 -/
def «range_cons_wio_index» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each_cons" [← var "n"]) "with_index" [← var "o"]) "find_index" [] (blockM ["w", "i"] ["w", "i"] (do
    let _ ← if (← binop .gt (← dispatch call (← var "w") "[]" [← lit 0]) (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .ge (← var "i") (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_cons_wio_index_eq» (call : Callee) : denote call RangeSliceConsWiOffIndex.«range_cons_wio_index».body = «range_cons_wio_index» call := by
  simp only [RangeSliceConsWiOffIndex.«range_cons_wio_index», «range_cons_wio_index», denote_unfold] <;> rfl

/-- `def range_slice_wio_index(lo, hi, n, o, t, u)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `n`, `o`, `t`, `u`）。 -/
def «range_slice_wio_index» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each_slice" [← var "n"]) "with_index" [← var "o"]) "find_index" [] (blockM ["s", "i"] ["s", "i"] (do
    let _ ← if (← binop .gt (← var "i") (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .ge (← dispatch call (← var "s") "[]" [← lit 0]) (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_slice_wio_index_eq» (call : Callee) : denote call RangeSliceConsWiOffIndex.«range_slice_wio_index».body = «range_slice_wio_index» call := by
  simp only [RangeSliceConsWiOffIndex.«range_slice_wio_index», «range_slice_wio_index», denote_unfold] <;> rfl

/-- `def range_cons_ewi_index(lo, hi, n, t, u)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `n`, `t`, `u`）。 -/
def «range_cons_ewi_index» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each_cons" [← var "n"]) "each_with_index" []) "find_index" [] (blockM ["w", "i"] ["w", "i"] (do
    let _ ← if (← binop .gt (← var "i") (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .eq (← dispatch call (← var "w") "[]" [← lit 0]) (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_cons_ewi_index_eq» (call : Callee) : denote call RangeSliceConsWiOffIndex.«range_cons_ewi_index».body = «range_cons_ewi_index» call := by
  simp only [RangeSliceConsWiOffIndex.«range_cons_ewi_index», «range_cons_ewi_index», denote_unfold] <;> rfl

/-- `def range_slice_ewi_index(lo, hi, n, t, u)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `n`, `t`, `u`）。 -/
def «range_slice_ewi_index» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each_slice" [← var "n"]) "each_with_index" []) "find_index" [] (blockM ["s", "i"] ["s", "i"] (do
    let _ ← if (← binop .gt (← dispatch call (← var "s") "[]" [← lit 0]) (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .eq (← var "i") (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_slice_ewi_index_eq» (call : Callee) : denote call RangeSliceConsWiOffIndex.«range_slice_ewi_index».body = «range_slice_ewi_index» call := by
  simp only [RangeSliceConsWiOffIndex.«range_slice_ewi_index», «range_slice_ewi_index», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RangeSliceConsWiOffIndex.Code
