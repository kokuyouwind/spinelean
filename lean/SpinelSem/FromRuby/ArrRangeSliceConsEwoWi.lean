-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/arr_range_slice_cons_ewo_wi.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArrRangeSliceConsEwoWi

open SpinelSem

/-- `def slice_wi_collect(xs, k, t)` -/
def «slice_wi_collect» : MethodDef where
  name := "slice_wi_collect"
  params := ["xs", "k", "t"]
  body := (.seq (.assign "m" (.arr [])) (.seq (.sendBlock (.send (.send (.send (.var "xs") "each_slice" [(.var "k")]) "each_with_object" [(.var "m")]) "with_index" [(.int 1)]) "any?" [] ["%d0", "i"] ["s", "w", "i", "%d0"] (.seq (.masgn [(.var "s"), (.var "w")] [(.var "%d0")]) (.seq (.ite (.binop .lt (.send (.var "s") "[]" [(.int 0)]) (.int 0)) (.brk .nil) .nil) (.seq (.send (.var "w") "<<" [(.send (.var "s") "[]" [(.int 0)])]) (.binop .gt (.send (.var "s") "[]" [(.int 0)]) (.binop .add (.var "t") (.var "i"))))))) (.send (.var "m") "size" [])))

/-- `def cons_ewi_count_up(xs)` -/
def «cons_ewi_count_up» : MethodDef where
  name := "cons_ewi_count_up"
  params := ["xs"]
  body := (.seq (.assign "m" (.arr [])) (.sendBlock (.send (.send (.send (.var "xs") "each_cons" [(.int 2)]) "each_with_object" [(.var "m")]) "each_with_index" []) "count" [] ["%d0", "i"] ["s", "w", "i", "%d0"] (.seq (.masgn [(.var "s"), (.var "w")] [(.var "%d0")]) (.seq (.ite (.binop .lt (.send (.var "s") "[]" [(.int 0)]) (.int 0)) (.brk (.int (-1))) .nil) (.seq (.send (.var "w") "<<" [(.send (.var "s") "[]" [(.int 0)])]) (.binop .gt (.send (.var "s") "[]" [(.int 1)]) (.send (.var "w") "[]" [(.var "i")])))))))

/-- `def range_slice_wio_index(lo, up, k, o, u, t)` -/
def «range_slice_wio_index» : MethodDef where
  name := "range_slice_wio_index"
  params := ["lo", "up", "k", "o", "u", "t"]
  body := (.seq (.assign "m" (.arr [])) (.seq (.sendBlock (.send (.send (.send (.range (.var "lo") (.var "up") false) "each_slice" [(.var "k")]) "each_with_object" [(.var "m")]) "with_index" [(.var "o")]) "find_index" [] ["%d0", "i"] ["s", "w", "i", "%d0"] (.seq (.masgn [(.var "s"), (.var "w")] [(.var "%d0")]) (.seq (.ite (.binop .gt (.send (.var "s") "[]" [(.int 0)]) (.var "t")) (.brk .nil) .nil) (.seq (.send (.var "w") "<<" [(.var "i")]) (.binop .eq (.send (.var "s") "[]" [(.int 0)]) (.var "u")))))) (.send (.var "m") "size" [])))

/-- `def range_cons_wi_find(lo, up, t)` -/
def «range_cons_wi_find» : MethodDef where
  name := "range_cons_wi_find"
  params := ["lo", "up", "t"]
  body := (.seq (.assign "m" (.arr [])) (.sendBlock (.send (.send (.send (.range (.var "lo") (.var "up") false) "each_cons" [(.int 2)]) "each_with_object" [(.var "m")]) "with_index" [(.int 1)]) "find" [] ["%d0", "i"] ["s", "w", "i", "%d0"] (.seq (.masgn [(.var "s"), (.var "w")] [(.var "%d0")]) (.seq (.ite (.binop .lt (.send (.var "s") "[]" [(.int 0)]) (.int 0)) (.brk .nil) .nil) (.seq (.send (.var "w") "<<" [(.send (.var "s") "[]" [(.int 1)])]) (.binop .gt (.send (.var "s") "[]" [(.int 1)]) (.var "t")))))))

/-- `tests/programs/arr_range_slice_cons_ewo_wi.rb` のプログラム全体。 -/
def program : Program := [
  .defn «slice_wi_collect»,
  .defn «cons_ewi_count_up»,
  .defn «range_slice_wio_index»,
  .defn «range_cons_wi_find»,
  .expr (.pOut [(.call "slice_wi_collect" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4), (.int 5)]), (.int 2), (.int 0)])]),
  .expr (.pOut [(.call "slice_wi_collect" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4), (.int 5)]), (.int 2), (.int 9)])]),
  .expr (.pOut [(.call "slice_wi_collect" [(.arr [(.int 1), (.int 2), (.int (-3)), (.int 4), (.int 5)]), (.int 2), (.int 9)])]),
  .expr (.pOut [(.call "cons_ewi_count_up" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)])])]),
  .expr (.pOut [(.call "cons_ewi_count_up" [(.arr [(.int 3), (.int 9), (.int (-1)), (.int 7)])])]),
  .expr (.pOut [(.call "range_slice_wio_index" [(.int 1), (.int 9), (.int 2), (.int 10), (.int 5), (.int 9)])]),
  .expr (.pOut [(.call "range_slice_wio_index" [(.int 1), (.int 9), (.int 2), (.int 0), (.int 5), (.int 2)])]),
  .expr (.pOut [(.call "range_cons_wi_find" [(.int 1), (.int 5), (.int 3)])]),
  .expr (.pOut [(.call "range_cons_wi_find" [(.int 1), (.int 5), (.int 9)])]),
  .expr (.pOut [(.call "range_cons_wi_find" [(.int (-1)), (.int 5), (.int 2)])])]

end SpinelSem.FromRuby.ArrRangeSliceConsEwoWi

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArrRangeSliceConsEwoWi.Code

open SpinelSem

/-- `def slice_wi_collect(xs, k, t)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `k`, `t`）。 -/
def «slice_wi_collect» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← arrLit [])
  let _ ← sendBlock call (← dispatch call (← dispatch call (← dispatch call (← var "xs") "each_slice" [← var "k"]) "each_with_object" [← var "m"]) "with_index" [← lit 1]) "any?" [] (blockM ["%d0", "i"] ["s", "w", "i", "%d0"] (do
    let _ ← masgnM [(.var "s"), (.var "w")] [← var "%d0"]
    let _ ← if (← binop .lt (← dispatch call (← var "s") "[]" [← lit 0]) (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "w") "<<" [← dispatch call (← var "s") "[]" [← lit 0]]
    binop .gt (← dispatch call (← var "s") "[]" [← lit 0]) (← binop .add (← var "t") (← var "i"))
  ))
  dispatch call (← var "m") "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «slice_wi_collect_eq» (call : Callee) : denote call ArrRangeSliceConsEwoWi.«slice_wi_collect».body = «slice_wi_collect» call := by
  simp only [ArrRangeSliceConsEwoWi.«slice_wi_collect», «slice_wi_collect», denote_unfold] <;> rfl

/-- `def cons_ewi_count_up(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «cons_ewi_count_up» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← arrLit [])
  sendBlock call (← dispatch call (← dispatch call (← dispatch call (← var "xs") "each_cons" [← lit 2]) "each_with_object" [← var "m"]) "each_with_index" []) "count" [] (blockM ["%d0", "i"] ["s", "w", "i", "%d0"] (do
    let _ ← masgnM [(.var "s"), (.var "w")] [← var "%d0"]
    let _ ← if (← binop .lt (← dispatch call (← var "s") "[]" [← lit 0]) (← lit 0)).truthy then (do
        breakM (← lit (-1))
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "w") "<<" [← dispatch call (← var "s") "[]" [← lit 0]]
    binop .gt (← dispatch call (← var "s") "[]" [← lit 1]) (← dispatch call (← var "w") "[]" [← var "i"])
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «cons_ewi_count_up_eq» (call : Callee) : denote call ArrRangeSliceConsEwoWi.«cons_ewi_count_up».body = «cons_ewi_count_up» call := by
  simp only [ArrRangeSliceConsEwoWi.«cons_ewi_count_up», «cons_ewi_count_up», denote_unfold] <;> rfl

/-- `def range_slice_wio_index(lo, up, k, o, u, t)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `up`, `k`, `o`, `u`, `t`）。 -/
def «range_slice_wio_index» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← arrLit [])
  let _ ← sendBlock call (← dispatch call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "up")) "each_slice" [← var "k"]) "each_with_object" [← var "m"]) "with_index" [← var "o"]) "find_index" [] (blockM ["%d0", "i"] ["s", "w", "i", "%d0"] (do
    let _ ← masgnM [(.var "s"), (.var "w")] [← var "%d0"]
    let _ ← if (← binop .gt (← dispatch call (← var "s") "[]" [← lit 0]) (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "w") "<<" [← var "i"]
    binop .eq (← dispatch call (← var "s") "[]" [← lit 0]) (← var "u")
  ))
  dispatch call (← var "m") "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_slice_wio_index_eq» (call : Callee) : denote call ArrRangeSliceConsEwoWi.«range_slice_wio_index».body = «range_slice_wio_index» call := by
  simp only [ArrRangeSliceConsEwoWi.«range_slice_wio_index», «range_slice_wio_index», denote_unfold] <;> rfl

/-- `def range_cons_wi_find(lo, up, t)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `up`, `t`）。 -/
def «range_cons_wi_find» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← arrLit [])
  sendBlock call (← dispatch call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "up")) "each_cons" [← lit 2]) "each_with_object" [← var "m"]) "with_index" [← lit 1]) "find" [] (blockM ["%d0", "i"] ["s", "w", "i", "%d0"] (do
    let _ ← masgnM [(.var "s"), (.var "w")] [← var "%d0"]
    let _ ← if (← binop .lt (← dispatch call (← var "s") "[]" [← lit 0]) (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "w") "<<" [← dispatch call (← var "s") "[]" [← lit 1]]
    binop .gt (← dispatch call (← var "s") "[]" [← lit 1]) (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_cons_wi_find_eq» (call : Callee) : denote call ArrRangeSliceConsEwoWi.«range_cons_wi_find».body = «range_cons_wi_find» call := by
  simp only [ArrRangeSliceConsEwoWi.«range_cons_wi_find», «range_cons_wi_find», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ArrRangeSliceConsEwoWi.Code
