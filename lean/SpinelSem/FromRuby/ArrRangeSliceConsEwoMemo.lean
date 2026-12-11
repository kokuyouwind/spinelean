-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/arr_range_slice_cons_ewo_memo.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArrRangeSliceConsEwoMemo

open SpinelSem

/-- `def slice_collect_until(xs, k, t)` -/
def «slice_collect_until» : MethodDef where
  name := "slice_collect_until"
  params := ["xs", "k", "t"]
  body := (.seq (.assign "m" (.arr [])) (.seq (.sendBlock (.send (.send (.var "xs") "each_slice" [(.var "k")]) "each_with_object" [(.var "m")]) "any?" [] ["s", "w"] ["s", "w"] (.seq (.ite (.binop .lt (.send (.var "s") "[]" [(.int 0)]) (.int 0)) (.brk .nil) .nil) (.seq (.send (.var "w") "<<" [(.send (.var "s") "[]" [(.int 0)])]) (.binop .gt (.send (.var "s") "[]" [(.int 0)]) (.var "t"))))) (.send (.var "m") "size" [])))

/-- `def cons_count_over_first(xs)` -/
def «cons_count_over_first» : MethodDef where
  name := "cons_count_over_first"
  params := ["xs"]
  body := (.seq (.assign "m" (.arr [])) (.sendBlock (.send (.send (.var "xs") "each_cons" [(.int 2)]) "each_with_object" [(.var "m")]) "count" [] ["s", "w"] ["s", "w"] (.seq (.ite (.binop .lt (.send (.var "s") "[]" [(.int 0)]) (.int 0)) (.brk (.int (-1))) .nil) (.seq (.send (.var "w") "<<" [(.send (.var "s") "[]" [(.int 0)])]) (.binop .gt (.send (.var "s") "[]" [(.int 1)]) (.send (.var "w") "[]" [(.int 0)]))))))

/-- `def range_slice_collect_index(lo, up, k, u, t)` -/
def «range_slice_collect_index» : MethodDef where
  name := "range_slice_collect_index"
  params := ["lo", "up", "k", "u", "t"]
  body := (.seq (.assign "m" (.arr [])) (.seq (.sendBlock (.send (.send (.range (.var "lo") (.var "up") false) "each_slice" [(.var "k")]) "each_with_object" [(.var "m")]) "find_index" [] ["s", "w"] ["s", "w"] (.seq (.ite (.binop .gt (.send (.var "s") "[]" [(.int 0)]) (.var "t")) (.brk .nil) .nil) (.seq (.send (.var "w") "<<" [(.send (.var "s") "[]" [(.int 0)])]) (.binop .eq (.send (.var "s") "[]" [(.int 0)]) (.var "u"))))) (.send (.var "m") "size" [])))

/-- `def range_cons_find(lo, up, t)` -/
def «range_cons_find» : MethodDef where
  name := "range_cons_find"
  params := ["lo", "up", "t"]
  body := (.seq (.assign "m" (.arr [])) (.sendBlock (.send (.send (.range (.var "lo") (.var "up") false) "each_cons" [(.int 2)]) "each_with_object" [(.var "m")]) "find" [] ["s", "w"] ["s", "w"] (.seq (.ite (.binop .lt (.send (.var "s") "[]" [(.int 0)]) (.int 0)) (.brk .nil) .nil) (.seq (.send (.var "w") "<<" [(.send (.var "s") "[]" [(.int 1)])]) (.binop .gt (.send (.var "s") "[]" [(.int 1)]) (.var "t"))))))

/-- `tests/programs/arr_range_slice_cons_ewo_memo.rb` のプログラム全体。 -/
def program : Program := [
  .defn «slice_collect_until»,
  .defn «cons_count_over_first»,
  .defn «range_slice_collect_index»,
  .defn «range_cons_find»,
  .expr (.pOut [(.call "slice_collect_until" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4), (.int 5)]), (.int 2), (.int 9)])]),
  .expr (.pOut [(.call "slice_collect_until" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4), (.int 5)]), (.int 2), (.int 2)])]),
  .expr (.pOut [(.call "slice_collect_until" [(.arr [(.int 1), (.int 2), (.int (-3)), (.int 4), (.int 5)]), (.int 2), (.int 9)])]),
  .expr (.pOut [(.call "slice_collect_until" [(.arr []), (.int 2), (.int 0)])]),
  .expr (.pOut [(.call "cons_count_over_first" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)])])]),
  .expr (.pOut [(.call "cons_count_over_first" [(.arr [(.int 3), (.int 9), (.int (-1)), (.int 7)])])]),
  .expr (.pOut [(.call "cons_count_over_first" [(.arr [(.int 3)])])]),
  .expr (.pOut [(.call "range_slice_collect_index" [(.int 1), (.int 9), (.int 2), (.int 5), (.int 9)])]),
  .expr (.pOut [(.call "range_slice_collect_index" [(.int 1), (.int 9), (.int 2), (.int 5), (.int 2)])]),
  .expr (.pOut [(.call "range_slice_collect_index" [(.int 1), (.int 3), (.int 2), (.int 7), (.int 9)])]),
  .expr (.pOut [(.call "range_cons_find" [(.int 1), (.int 5), (.int 9)])]),
  .expr (.pOut [(.call "range_cons_find" [(.int 1), (.int 5), (.int 2)])]),
  .expr (.pOut [(.call "range_cons_find" [(.int (-1)), (.int 5), (.int 2)])]),
  .expr (.pOut [(.call "range_cons_find" [(.int 5), (.int 1), (.int 0)])])]

end SpinelSem.FromRuby.ArrRangeSliceConsEwoMemo

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArrRangeSliceConsEwoMemo.Code

open SpinelSem

/-- `def slice_collect_until(xs, k, t)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `k`, `t`）。 -/
def «slice_collect_until» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← arrLit [])
  let _ ← sendBlock call (← dispatch call (← dispatch call (← var "xs") "each_slice" [← var "k"]) "each_with_object" [← var "m"]) "any?" [] (blockM ["s", "w"] ["s", "w"] (do
    let _ ← if (← binop .lt (← dispatch call (← var "s") "[]" [← lit 0]) (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "w") "<<" [← dispatch call (← var "s") "[]" [← lit 0]]
    binop .gt (← dispatch call (← var "s") "[]" [← lit 0]) (← var "t")
  ))
  dispatch call (← var "m") "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «slice_collect_until_eq» (call : Callee) : denote call ArrRangeSliceConsEwoMemo.«slice_collect_until».body = «slice_collect_until» call := by
  simp only [ArrRangeSliceConsEwoMemo.«slice_collect_until», «slice_collect_until», denote_unfold] <;> rfl

/-- `def cons_count_over_first(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «cons_count_over_first» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← arrLit [])
  sendBlock call (← dispatch call (← dispatch call (← var "xs") "each_cons" [← lit 2]) "each_with_object" [← var "m"]) "count" [] (blockM ["s", "w"] ["s", "w"] (do
    let _ ← if (← binop .lt (← dispatch call (← var "s") "[]" [← lit 0]) (← lit 0)).truthy then (do
        breakM (← lit (-1))
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "w") "<<" [← dispatch call (← var "s") "[]" [← lit 0]]
    binop .gt (← dispatch call (← var "s") "[]" [← lit 1]) (← dispatch call (← var "w") "[]" [← lit 0])
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «cons_count_over_first_eq» (call : Callee) : denote call ArrRangeSliceConsEwoMemo.«cons_count_over_first».body = «cons_count_over_first» call := by
  simp only [ArrRangeSliceConsEwoMemo.«cons_count_over_first», «cons_count_over_first», denote_unfold] <;> rfl

/-- `def range_slice_collect_index(lo, up, k, u, t)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `up`, `k`, `u`, `t`）。 -/
def «range_slice_collect_index» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← arrLit [])
  let _ ← sendBlock call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "up")) "each_slice" [← var "k"]) "each_with_object" [← var "m"]) "find_index" [] (blockM ["s", "w"] ["s", "w"] (do
    let _ ← if (← binop .gt (← dispatch call (← var "s") "[]" [← lit 0]) (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "w") "<<" [← dispatch call (← var "s") "[]" [← lit 0]]
    binop .eq (← dispatch call (← var "s") "[]" [← lit 0]) (← var "u")
  ))
  dispatch call (← var "m") "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_slice_collect_index_eq» (call : Callee) : denote call ArrRangeSliceConsEwoMemo.«range_slice_collect_index».body = «range_slice_collect_index» call := by
  simp only [ArrRangeSliceConsEwoMemo.«range_slice_collect_index», «range_slice_collect_index», denote_unfold] <;> rfl

/-- `def range_cons_find(lo, up, t)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `up`, `t`）。 -/
def «range_cons_find» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← arrLit [])
  sendBlock call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "up")) "each_cons" [← lit 2]) "each_with_object" [← var "m"]) "find" [] (blockM ["s", "w"] ["s", "w"] (do
    let _ ← if (← binop .lt (← dispatch call (← var "s") "[]" [← lit 0]) (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "w") "<<" [← dispatch call (← var "s") "[]" [← lit 1]]
    binop .gt (← dispatch call (← var "s") "[]" [← lit 1]) (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_cons_find_eq» (call : Callee) : denote call ArrRangeSliceConsEwoMemo.«range_cons_find».body = «range_cons_find» call := by
  simp only [ArrRangeSliceConsEwoMemo.«range_cons_find», «range_cons_find», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ArrRangeSliceConsEwoMemo.Code
