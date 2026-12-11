-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/arr_range_ewo_break.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArrRangeEwoBreak

open SpinelSem

/-- `def arr_ewo_any_brk(xs, k)` -/
def «arr_ewo_any_brk» : MethodDef where
  name := "arr_ewo_any_brk"
  params := ["xs", "k"]
  body := (.sendBlock (.send (.var "xs") "each_with_object" [(.var "k")]) "any?" [] ["x", "m"] ["x", "m"] (.seq (.ite (.binop .lt (.var "x") (.int 0)) (.brk (.var "x")) .nil) (.binop .gt (.var "x") (.var "m"))))

/-- `def arr_ewo_count_brk(xs, k)` -/
def «arr_ewo_count_brk» : MethodDef where
  name := "arr_ewo_count_brk"
  params := ["xs", "k"]
  body := (.sendBlock (.send (.var "xs") "each_with_object" [(.var "k")]) "count" [] ["x", "m"] ["x", "m"] (.seq (.ite (.binop .eq (.var "x") (.int 0)) (.brk (.int (-1))) .nil) (.binop .gt (.var "x") (.var "m"))))

/-- `def range_ewo_index_brk(lo, up, k)` -/
def «range_ewo_index_brk» : MethodDef where
  name := "range_ewo_index_brk"
  params := ["lo", "up", "k"]
  body := (.sendBlock (.send (.range (.var "lo") (.var "up") false) "each_with_object" [(.var "k")]) "find_index" [] ["x", "m"] ["x", "m"] (.seq (.ite (.binop .lt (.var "x") (.int 0)) (.brk .nil) .nil) (.binop .eq (.var "x") (.var "m"))))

/-- `def range_ewo_all_brk(lo, up, k)` -/
def «range_ewo_all_brk» : MethodDef where
  name := "range_ewo_all_brk"
  params := ["lo", "up", "k"]
  body := (.sendBlock (.send (.range (.var "lo") (.var "up") false) "each_with_object" [(.var "k")]) "all?" [] ["x", "m"] ["x", "m"] (.seq (.ite (.binop .eq (.var "x") (.int 0)) (.brk (.var "x")) .nil) (.binop .lt (.var "x") (.var "m"))))

/-- `def collect_until(xs, t)` -/
def «collect_until» : MethodDef where
  name := "collect_until"
  params := ["xs", "t"]
  body := (.seq (.assign "m" (.arr [])) (.seq (.sendBlock (.send (.var "xs") "each_with_object" [(.var "m")]) "any?" [] ["x", "w"] ["x", "w"] (.seq (.ite (.binop .lt (.var "x") (.int 0)) (.brk .nil) .nil) (.seq (.send (.var "w") "<<" [(.var "x")]) (.binop .gt (.var "x") (.var "t"))))) (.send (.var "m") "size" [])))

/-- `tests/programs/arr_range_ewo_break.rb` のプログラム全体。 -/
def program : Program := [
  .defn «arr_ewo_any_brk»,
  .defn «arr_ewo_count_brk»,
  .defn «range_ewo_index_brk»,
  .defn «range_ewo_all_brk»,
  .defn «collect_until»,
  .expr (.pOut [(.call "arr_ewo_any_brk" [(.arr [(.int 1), (.int 2), (.int 3)]), (.int 2)])]),
  .expr (.pOut [(.call "arr_ewo_any_brk" [(.arr [(.int 1), (.int 2), (.int 3)]), (.int 5)])]),
  .expr (.pOut [(.call "arr_ewo_any_brk" [(.arr [(.int 1), (.int (-4)), (.int 9)]), (.int 5)])]),
  .expr (.pOut [(.call "arr_ewo_any_brk" [(.arr []), (.int 0)])]),
  .expr (.pOut [(.call "arr_ewo_count_brk" [(.arr [(.int 1), (.int 5), (.int 7)]), (.int 4)])]),
  .expr (.pOut [(.call "arr_ewo_count_brk" [(.arr [(.int 5), (.int 0), (.int 7)]), (.int 4)])]),
  .expr (.pOut [(.call "arr_ewo_count_brk" [(.arr []), (.int 4)])]),
  .expr (.pOut [(.call "range_ewo_index_brk" [(.int 1), (.int 5), (.int 3)])]),
  .expr (.pOut [(.call "range_ewo_index_brk" [(.int 1), (.int 5), (.int 9)])]),
  .expr (.pOut [(.call "range_ewo_index_brk" [(.int (-2)), (.int 5), (.int 3)])]),
  .expr (.pOut [(.call "range_ewo_all_brk" [(.int 1), (.int 4), (.int 9)])]),
  .expr (.pOut [(.call "range_ewo_all_brk" [(.int 1), (.int 4), (.int 3)])]),
  .expr (.pOut [(.call "range_ewo_all_brk" [(.int (-1)), (.int 4), (.int 9)])]),
  .expr (.pOut [(.call "range_ewo_all_brk" [(.int 5), (.int 4), (.int 0)])]),
  .expr (.pOut [(.call "collect_until" [(.arr [(.int 1), (.int 2), (.int 3)]), (.int 9)])]),
  .expr (.pOut [(.call "collect_until" [(.arr [(.int 1), (.int 7), (.int 3)]), (.int 5)])]),
  .expr (.pOut [(.call "collect_until" [(.arr [(.int 1), (.int 2), (.int (-1)), (.int 8)]), (.int 5)])]),
  .expr (.pOut [(.call "collect_until" [(.arr []), (.int 5)])])]

end SpinelSem.FromRuby.ArrRangeEwoBreak

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArrRangeEwoBreak.Code

open SpinelSem

/-- `def arr_ewo_any_brk(xs, k)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `k`）。 -/
def «arr_ewo_any_brk» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "each_with_object" [← var "k"]) "any?" [] (blockM ["x", "m"] ["x", "m"] (do
    let _ ← if (← binop .lt (← var "x") (← lit 0)).truthy then (do
        breakM (← var "x")
      ) else (do
        pure .nil
      )
    binop .gt (← var "x") (← var "m")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_ewo_any_brk_eq» (call : Callee) : denote call ArrRangeEwoBreak.«arr_ewo_any_brk».body = «arr_ewo_any_brk» call := by
  simp only [ArrRangeEwoBreak.«arr_ewo_any_brk», «arr_ewo_any_brk», denote_unfold] <;> rfl

/-- `def arr_ewo_count_brk(xs, k)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `k`）。 -/
def «arr_ewo_count_brk» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "each_with_object" [← var "k"]) "count" [] (blockM ["x", "m"] ["x", "m"] (do
    let _ ← if (← binop .eq (← var "x") (← lit 0)).truthy then (do
        breakM (← lit (-1))
      ) else (do
        pure .nil
      )
    binop .gt (← var "x") (← var "m")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_ewo_count_brk_eq» (call : Callee) : denote call ArrRangeEwoBreak.«arr_ewo_count_brk».body = «arr_ewo_count_brk» call := by
  simp only [ArrRangeEwoBreak.«arr_ewo_count_brk», «arr_ewo_count_brk», denote_unfold] <;> rfl

/-- `def range_ewo_index_brk(lo, up, k)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `up`, `k`）。 -/
def «range_ewo_index_brk» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← rangeM false (← var "lo") (← var "up")) "each_with_object" [← var "k"]) "find_index" [] (blockM ["x", "m"] ["x", "m"] (do
    let _ ← if (← binop .lt (← var "x") (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .eq (← var "x") (← var "m")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_ewo_index_brk_eq» (call : Callee) : denote call ArrRangeEwoBreak.«range_ewo_index_brk».body = «range_ewo_index_brk» call := by
  simp only [ArrRangeEwoBreak.«range_ewo_index_brk», «range_ewo_index_brk», denote_unfold] <;> rfl

/-- `def range_ewo_all_brk(lo, up, k)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `up`, `k`）。 -/
def «range_ewo_all_brk» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← rangeM false (← var "lo") (← var "up")) "each_with_object" [← var "k"]) "all?" [] (blockM ["x", "m"] ["x", "m"] (do
    let _ ← if (← binop .eq (← var "x") (← lit 0)).truthy then (do
        breakM (← var "x")
      ) else (do
        pure .nil
      )
    binop .lt (← var "x") (← var "m")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_ewo_all_brk_eq» (call : Callee) : denote call ArrRangeEwoBreak.«range_ewo_all_brk».body = «range_ewo_all_brk» call := by
  simp only [ArrRangeEwoBreak.«range_ewo_all_brk», «range_ewo_all_brk», denote_unfold] <;> rfl

/-- `def collect_until(xs, t)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `t`）。 -/
def «collect_until» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← arrLit [])
  let _ ← sendBlock call (← dispatch call (← var "xs") "each_with_object" [← var "m"]) "any?" [] (blockM ["x", "w"] ["x", "w"] (do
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
theorem «collect_until_eq» (call : Callee) : denote call ArrRangeEwoBreak.«collect_until».body = «collect_until» call := by
  simp only [ArrRangeEwoBreak.«collect_until», «collect_until», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ArrRangeEwoBreak.Code
