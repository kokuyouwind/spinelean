-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/arr_range_ewo_memo.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArrRangeEwoMemo

open SpinelSem

/-- `def range_collect_until(lo, up, t)` -/
def «range_collect_until» : MethodDef where
  name := "range_collect_until"
  params := ["lo", "up", "t"]
  body := (.seq (.assign "m" (.arr [])) (.seq (.sendBlock (.send (.range (.var "lo") (.var "up") false) "each_with_object" [(.var "m")]) "any?" [] ["x", "w"] ["x", "w"] (.seq (.ite (.binop .lt (.var "x") (.int 0)) (.brk .nil) .nil) (.seq (.send (.var "w") "<<" [(.var "x")]) (.binop .gt (.var "x") (.var "t"))))) (.send (.var "m") "size" [])))

/-- `def count_over_first(xs)` -/
def «count_over_first» : MethodDef where
  name := "count_over_first"
  params := ["xs"]
  body := (.seq (.assign "m" (.arr [])) (.sendBlock (.send (.var "xs") "each_with_object" [(.var "m")]) "count" [] ["x", "w"] ["x", "w"] (.seq (.ite (.binop .lt (.var "x") (.int 0)) (.brk (.int (-1))) .nil) (.seq (.send (.var "w") "<<" [(.var "x")]) (.binop .gt (.var "x") (.send (.var "w") "[]" [(.int 0)]))))))

/-- `def range_collect_index(lo, up, u, t)` -/
def «range_collect_index» : MethodDef where
  name := "range_collect_index"
  params := ["lo", "up", "u", "t"]
  body := (.seq (.assign "m" (.arr [])) (.seq (.sendBlock (.send (.range (.var "lo") (.var "up") false) "each_with_object" [(.var "m")]) "find_index" [] ["x", "w"] ["x", "w"] (.seq (.ite (.binop .gt (.var "x") (.var "t")) (.brk .nil) .nil) (.seq (.send (.var "w") "<<" [(.var "x")]) (.binop .eq (.var "x") (.var "u"))))) (.send (.var "m") "size" [])))

/-- `def collect_find(xs, t)` -/
def «collect_find» : MethodDef where
  name := "collect_find"
  params := ["xs", "t"]
  body := (.seq (.assign "m" (.arr [])) (.sendBlock (.send (.var "xs") "each_with_object" [(.var "m")]) "find" [] ["x", "w"] ["x", "w"] (.seq (.ite (.binop .lt (.var "x") (.int 0)) (.brk .nil) .nil) (.seq (.send (.var "w") "<<" [(.var "x")]) (.binop .gt (.var "x") (.var "t"))))))

/-- `tests/programs/arr_range_ewo_memo.rb` のプログラム全体。 -/
def program : Program := [
  .defn «range_collect_until»,
  .defn «count_over_first»,
  .defn «range_collect_index»,
  .defn «collect_find»,
  .expr (.pOut [(.call "range_collect_until" [(.int 1), (.int 5), (.int 9)])]),
  .expr (.pOut [(.call "range_collect_until" [(.int 1), (.int 5), (.int 2)])]),
  .expr (.pOut [(.call "range_collect_until" [(.int (-1)), (.int 5), (.int 2)])]),
  .expr (.pOut [(.call "range_collect_until" [(.int 5), (.int 1), (.int 0)])]),
  .expr (.pOut [(.call "count_over_first" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)])])]),
  .expr (.pOut [(.call "count_over_first" [(.arr [(.int 3), (.int 9), (.int (-1)), (.int 7)])])]),
  .expr (.pOut [(.call "count_over_first" [(.arr [])])]),
  .expr (.pOut [(.call "range_collect_index" [(.int 1), (.int 9), (.int 4), (.int 9)])]),
  .expr (.pOut [(.call "range_collect_index" [(.int 1), (.int 9), (.int 4), (.int 2)])]),
  .expr (.pOut [(.call "range_collect_index" [(.int 1), (.int 3), (.int 7), (.int 9)])]),
  .expr (.pOut [(.call "collect_find" [(.arr [(.int 1), (.int 2), (.int 3)]), (.int 9)])]),
  .expr (.pOut [(.call "collect_find" [(.arr [(.int 1), (.int 7), (.int 3)]), (.int 5)])]),
  .expr (.pOut [(.call "collect_find" [(.arr [(.int 1), (.int (-2)), (.int 8)]), (.int 5)])]),
  .expr (.pOut [(.call "collect_find" [(.arr []), (.int 5)])])]

end SpinelSem.FromRuby.ArrRangeEwoMemo

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArrRangeEwoMemo.Code

open SpinelSem

/-- `def range_collect_until(lo, up, t)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `up`, `t`）。 -/
def «range_collect_until» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← arrLit [])
  let _ ← sendBlock call (← dispatch call (← rangeM false (← var "lo") (← var "up")) "each_with_object" [← var "m"]) "any?" [] (blockM ["x", "w"] ["x", "w"] (do
    let _ ← if (← binop .lt (← var "x") (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "w") "<<" [← var "x"]
    binop .gt (← var "x") (← var "t")
  ))
  dispatch call (← var "m") "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_collect_until_eq» (call : Callee) : denote call ArrRangeEwoMemo.«range_collect_until».body = «range_collect_until» call := by
  simp only [ArrRangeEwoMemo.«range_collect_until», «range_collect_until», denote_unfold] <;> rfl

/-- `def count_over_first(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «count_over_first» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← arrLit [])
  sendBlock call (← dispatch call (← var "xs") "each_with_object" [← var "m"]) "count" [] (blockM ["x", "w"] ["x", "w"] (do
    let _ ← if (← binop .lt (← var "x") (← lit 0)).truthy then (do
        breakM (← lit (-1))
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "w") "<<" [← var "x"]
    binop .gt (← var "x") (← dispatch call (← var "w") "[]" [← lit 0])
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «count_over_first_eq» (call : Callee) : denote call ArrRangeEwoMemo.«count_over_first».body = «count_over_first» call := by
  simp only [ArrRangeEwoMemo.«count_over_first», «count_over_first», denote_unfold] <;> rfl

/-- `def range_collect_index(lo, up, u, t)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `up`, `u`, `t`）。 -/
def «range_collect_index» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← arrLit [])
  let _ ← sendBlock call (← dispatch call (← rangeM false (← var "lo") (← var "up")) "each_with_object" [← var "m"]) "find_index" [] (blockM ["x", "w"] ["x", "w"] (do
    let _ ← if (← binop .gt (← var "x") (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "w") "<<" [← var "x"]
    binop .eq (← var "x") (← var "u")
  ))
  dispatch call (← var "m") "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_collect_index_eq» (call : Callee) : denote call ArrRangeEwoMemo.«range_collect_index».body = «range_collect_index» call := by
  simp only [ArrRangeEwoMemo.«range_collect_index», «range_collect_index», denote_unfold] <;> rfl

/-- `def collect_find(xs, t)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `t`）。 -/
def «collect_find» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← arrLit [])
  sendBlock call (← dispatch call (← var "xs") "each_with_object" [← var "m"]) "find" [] (blockM ["x", "w"] ["x", "w"] (do
    let _ ← if (← binop .lt (← var "x") (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "w") "<<" [← var "x"]
    binop .gt (← var "x") (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «collect_find_eq» (call : Callee) : denote call ArrRangeEwoMemo.«collect_find».body = «collect_find» call := by
  simp only [ArrRangeEwoMemo.«collect_find», «collect_find», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ArrRangeEwoMemo.Code
