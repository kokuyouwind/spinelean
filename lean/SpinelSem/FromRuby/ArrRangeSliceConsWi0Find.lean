-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/arr_range_slice_cons_wi0_find.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArrRangeSliceConsWi0Find

open SpinelSem

/-- `def arr_cons_wi_find(a, n, t)` -/
def «arr_cons_wi_find» : MethodDef where
  name := "arr_cons_wi_find"
  params := ["a", "n", "t"]
  body := (.sendBlock (.send (.send (.var "a") "each_cons" [(.var "n")]) "with_index" []) "find" [] ["w", "i"] ["w", "i"] (.seq (.ite (.binop .gt (.send (.var "w") "[]" [(.int 0)]) (.var "t")) (.brk .nil) .nil) (.binop .eq (.send (.var "w") "[]" [(.int 0)]) (.var "i"))))

/-- `def arr_slice_wi_find(a, n, t)` -/
def «arr_slice_wi_find» : MethodDef where
  name := "arr_slice_wi_find"
  params := ["a", "n", "t"]
  body := (.sendBlock (.send (.send (.var "a") "each_slice" [(.var "n")]) "with_index" []) "find" [] ["s", "i"] ["s", "i"] (.seq (.ite (.binop .gt (.var "i") (.var "t")) (.brk .nil) .nil) (.binop .eq (.send (.var "s") "[]" [(.int 0)]) (.var "i"))))

/-- `def range_cons_wi_find(lo, hi, n, t, u)` -/
def «range_cons_wi_find» : MethodDef where
  name := "range_cons_wi_find"
  params := ["lo", "hi", "n", "t", "u"]
  body := (.sendBlock (.send (.send (.range (.var "lo") (.var "hi") false) "each_cons" [(.var "n")]) "with_index" []) "find" [] ["w", "i"] ["w", "i"] (.seq (.ite (.binop .gt (.send (.var "w") "[]" [(.int 0)]) (.var "t")) (.brk .nil) .nil) (.binop .eq (.var "i") (.var "u"))))

/-- `def range_slice_wi_find(lo, hi, n, t, u)` -/
def «range_slice_wi_find» : MethodDef where
  name := "range_slice_wi_find"
  params := ["lo", "hi", "n", "t", "u"]
  body := (.sendBlock (.send (.send (.range (.var "lo") (.var "hi") false) "each_slice" [(.var "n")]) "with_index" []) "find" [] ["s", "i"] ["s", "i"] (.seq (.ite (.binop .gt (.send (.var "s") "[]" [(.int 0)]) (.var "t")) (.brk .nil) .nil) (.binop .ge (.var "i") (.var "u"))))

/-- `tests/programs/arr_range_slice_cons_wi0_find.rb` のプログラム全体。 -/
def program : Program := [
  .defn «arr_cons_wi_find»,
  .defn «arr_slice_wi_find»,
  .defn «range_cons_wi_find»,
  .defn «range_slice_wi_find»,
  .expr (.pOut [(.call "arr_cons_wi_find" [(.arr [(.int 5), (.int 3), (.int 2), (.int 7)]), (.int 2), (.int 9)])]),
  .expr (.pOut [(.call "arr_cons_wi_find" [(.arr [(.int 5), (.int 3), (.int 4), (.int 7)]), (.int 2), (.int 9)])]),
  .expr (.pOut [(.call "arr_cons_wi_find" [(.arr [(.int 5), (.int 3), (.int 12), (.int 2)]), (.int 2), (.int 9)])]),
  .expr (.pOut [(.call "arr_slice_wi_find" [(.arr [(.int 4), (.int 0), (.int 1), (.int 9), (.int 2), (.int 2)]), (.int 2), (.int 5)])]),
  .expr (.pOut [(.call "arr_slice_wi_find" [(.arr [(.int 4), (.int 0), (.int 3), (.int 9), (.int 7), (.int 2)]), (.int 2), (.int 5)])]),
  .expr (.pOut [(.call "arr_slice_wi_find" [(.arr [(.int 4), (.int 0), (.int 3), (.int 9), (.int 7), (.int 2)]), (.int 2), (.int 1)])]),
  .expr (.pOut [(.call "range_cons_wi_find" [(.int 1), (.int 6), (.int 2), (.int 20), (.int 3)])]),
  .expr (.pOut [(.call "range_cons_wi_find" [(.int 1), (.int 6), (.int 2), (.int 20), (.int 9)])]),
  .expr (.pOut [(.call "range_cons_wi_find" [(.int 1), (.int 6), (.int 3), (.int 2), (.int 3)])]),
  .expr (.pOut [(.call "range_slice_wi_find" [(.int 1), (.int 10), (.int 3), (.int 20), (.int 2)])]),
  .expr (.pOut [(.call "range_slice_wi_find" [(.int 1), (.int 10), (.int 3), (.int 5), (.int 3)])]),
  .expr (.pOut [(.call "range_slice_wi_find" [(.int 5), (.int 1), (.int 2), (.int 0), (.int 0)])])]

end SpinelSem.FromRuby.ArrRangeSliceConsWi0Find

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArrRangeSliceConsWi0Find.Code

open SpinelSem

/-- `def arr_cons_wi_find(a, n, t)` を翻訳した Lean のコード（引数はローカル変数 `a`, `n`, `t`）。 -/
def «arr_cons_wi_find» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "a") "each_cons" [← var "n"]) "with_index" []) "find" [] (blockM ["w", "i"] ["w", "i"] (do
    let _ ← if (← binop .gt (← dispatch call (← var "w") "[]" [← lit 0]) (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .eq (← dispatch call (← var "w") "[]" [← lit 0]) (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_cons_wi_find_eq» (call : Callee) : denote call ArrRangeSliceConsWi0Find.«arr_cons_wi_find».body = «arr_cons_wi_find» call := by
  simp only [ArrRangeSliceConsWi0Find.«arr_cons_wi_find», «arr_cons_wi_find», denote_unfold] <;> rfl

/-- `def arr_slice_wi_find(a, n, t)` を翻訳した Lean のコード（引数はローカル変数 `a`, `n`, `t`）。 -/
def «arr_slice_wi_find» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "a") "each_slice" [← var "n"]) "with_index" []) "find" [] (blockM ["s", "i"] ["s", "i"] (do
    let _ ← if (← binop .gt (← var "i") (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .eq (← dispatch call (← var "s") "[]" [← lit 0]) (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_slice_wi_find_eq» (call : Callee) : denote call ArrRangeSliceConsWi0Find.«arr_slice_wi_find».body = «arr_slice_wi_find» call := by
  simp only [ArrRangeSliceConsWi0Find.«arr_slice_wi_find», «arr_slice_wi_find», denote_unfold] <;> rfl

/-- `def range_cons_wi_find(lo, hi, n, t, u)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `n`, `t`, `u`）。 -/
def «range_cons_wi_find» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each_cons" [← var "n"]) "with_index" []) "find" [] (blockM ["w", "i"] ["w", "i"] (do
    let _ ← if (← binop .gt (← dispatch call (← var "w") "[]" [← lit 0]) (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .eq (← var "i") (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_cons_wi_find_eq» (call : Callee) : denote call ArrRangeSliceConsWi0Find.«range_cons_wi_find».body = «range_cons_wi_find» call := by
  simp only [ArrRangeSliceConsWi0Find.«range_cons_wi_find», «range_cons_wi_find», denote_unfold] <;> rfl

/-- `def range_slice_wi_find(lo, hi, n, t, u)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `n`, `t`, `u`）。 -/
def «range_slice_wi_find» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each_slice" [← var "n"]) "with_index" []) "find" [] (blockM ["s", "i"] ["s", "i"] (do
    let _ ← if (← binop .gt (← dispatch call (← var "s") "[]" [← lit 0]) (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .ge (← var "i") (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_slice_wi_find_eq» (call : Callee) : denote call ArrRangeSliceConsWi0Find.«range_slice_wi_find».body = «range_slice_wi_find» call := by
  simp only [ArrRangeSliceConsWi0Find.«range_slice_wi_find», «range_slice_wi_find», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ArrRangeSliceConsWi0Find.Code
