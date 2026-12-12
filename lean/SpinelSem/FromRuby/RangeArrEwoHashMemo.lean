-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/range_arr_ewo_hash_memo.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RangeArrEwoHashMemo

open SpinelSem

/-- `def range_mark_until(lo, up, t)` -/
def «range_mark_until» : MethodDef where
  name := "range_mark_until"
  params := ["lo", "up", "t"]
  body := (.seq (.assign "m" (.hash [.nil])) (.seq (.sendBlock (.send (.range (.var "lo") (.var "up") false) "each_with_object" [(.var "m")]) "any?" [] ["x", "w"] ["x", "w"] (.seq (.ite (.binop .lt (.var "x") (.int 0)) (.brk .nil) .nil) (.seq (.send (.var "w") "[]=" [(.var "x"), (.bool true)]) (.binop .gt (.var "x") (.var "t"))))) (.send (.var "m") "size" [])))

/-- `def count_over_first_h(xs)` -/
def «count_over_first_h» : MethodDef where
  name := "count_over_first_h"
  params := ["xs"]
  body := (.seq (.assign "m" (.hash [.nil])) (.sendBlock (.send (.var "xs") "each_with_object" [(.var "m")]) "count" [] ["x", "w"] ["x", "w"] (.seq (.ite (.binop .lt (.var "x") (.int 0)) (.brk (.int (-1))) .nil) (.seq (.send (.var "w") "[]=" [(.send (.var "w") "size" []), (.var "x")]) (.binop .gt (.var "x") (.send (.var "w") "[]" [(.int 0)]))))))

/-- `def range_mark_index(lo, up, u, t)` -/
def «range_mark_index» : MethodDef where
  name := "range_mark_index"
  params := ["lo", "up", "u", "t"]
  body := (.seq (.assign "m" (.hash [.nil])) (.seq (.sendBlock (.send (.range (.var "lo") (.var "up") false) "each_with_object" [(.var "m")]) "find_index" [] ["x", "w"] ["x", "w"] (.seq (.ite (.binop .gt (.var "x") (.var "t")) (.brk .nil) .nil) (.seq (.send (.var "w") "[]=" [(.var "x"), (.var "x")]) (.binop .eq (.var "x") (.var "u"))))) (.send (.var "m") "size" [])))

/-- `def collect_find_h(xs, t)` -/
def «collect_find_h» : MethodDef where
  name := "collect_find_h"
  params := ["xs", "t"]
  body := (.seq (.assign "m" (.hash [.nil])) (.sendBlock (.send (.var "xs") "each_with_object" [(.var "m")]) "find" [] ["x", "w"] ["x", "w"] (.seq (.ite (.binop .lt (.var "x") (.int 0)) (.brk .nil) .nil) (.seq (.send (.var "w") "[]=" [(.send (.var "w") "size" []), (.var "x")]) (.binop .gt (.var "x") (.var "t"))))))

/-- `tests/programs/range_arr_ewo_hash_memo.rb` のプログラム全体。 -/
def program : Program := [
  .defn «range_mark_until»,
  .defn «count_over_first_h»,
  .defn «range_mark_index»,
  .defn «collect_find_h»,
  .expr (.pOut [(.call "range_mark_until" [(.int 1), (.int 5), (.int 9)])]),
  .expr (.pOut [(.call "range_mark_until" [(.int 1), (.int 5), (.int 2)])]),
  .expr (.pOut [(.call "range_mark_until" [(.int (-1)), (.int 5), (.int 2)])]),
  .expr (.pOut [(.call "range_mark_until" [(.int 5), (.int 1), (.int 0)])]),
  .expr (.pOut [(.call "count_over_first_h" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)])])]),
  .expr (.pOut [(.call "count_over_first_h" [(.arr [(.int 3), (.int 9), (.int (-1)), (.int 7)])])]),
  .expr (.pOut [(.call "count_over_first_h" [(.arr [])])]),
  .expr (.pOut [(.call "range_mark_index" [(.int 1), (.int 9), (.int 4), (.int 9)])]),
  .expr (.pOut [(.call "range_mark_index" [(.int 1), (.int 9), (.int 4), (.int 2)])]),
  .expr (.pOut [(.call "range_mark_index" [(.int 1), (.int 3), (.int 7), (.int 9)])]),
  .expr (.pOut [(.call "collect_find_h" [(.arr [(.int 1), (.int 2), (.int 3)]), (.int 9)])]),
  .expr (.pOut [(.call "collect_find_h" [(.arr [(.int 1), (.int 7), (.int 3)]), (.int 5)])]),
  .expr (.pOut [(.call "collect_find_h" [(.arr [(.int 1), (.int (-2)), (.int 8)]), (.int 5)])]),
  .expr (.pOut [(.call "collect_find_h" [(.arr []), (.int 5)])])]

end SpinelSem.FromRuby.RangeArrEwoHashMemo

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RangeArrEwoHashMemo.Code

open SpinelSem

/-- `def range_mark_until(lo, up, t)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `up`, `t`）。 -/
def «range_mark_until» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← hashLit [.nil])
  let _ ← sendBlock call (← dispatch call (← rangeM false (← var "lo") (← var "up")) "each_with_object" [← var "m"]) "any?" [] (blockM ["x", "w"] ["x", "w"] (do
    let _ ← if (← binop .lt (← var "x") (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "w") "[]=" [← var "x", (.bool true)]
    binop .gt (← var "x") (← var "t")
  ))
  dispatch call (← var "m") "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_mark_until_eq» (call : Callee) : denote call RangeArrEwoHashMemo.«range_mark_until».body = «range_mark_until» call := by
  simp only [RangeArrEwoHashMemo.«range_mark_until», «range_mark_until», denote_unfold] <;> rfl

/-- `def count_over_first_h(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «count_over_first_h» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← hashLit [.nil])
  sendBlock call (← dispatch call (← var "xs") "each_with_object" [← var "m"]) "count" [] (blockM ["x", "w"] ["x", "w"] (do
    let _ ← if (← binop .lt (← var "x") (← lit 0)).truthy then (do
        breakM (← lit (-1))
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "w") "[]=" [← dispatch call (← var "w") "size" [], ← var "x"]
    binop .gt (← var "x") (← dispatch call (← var "w") "[]" [← lit 0])
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «count_over_first_h_eq» (call : Callee) : denote call RangeArrEwoHashMemo.«count_over_first_h».body = «count_over_first_h» call := by
  simp only [RangeArrEwoHashMemo.«count_over_first_h», «count_over_first_h», denote_unfold] <;> rfl

/-- `def range_mark_index(lo, up, u, t)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `up`, `u`, `t`）。 -/
def «range_mark_index» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← hashLit [.nil])
  let _ ← sendBlock call (← dispatch call (← rangeM false (← var "lo") (← var "up")) "each_with_object" [← var "m"]) "find_index" [] (blockM ["x", "w"] ["x", "w"] (do
    let _ ← if (← binop .gt (← var "x") (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "w") "[]=" [← var "x", ← var "x"]
    binop .eq (← var "x") (← var "u")
  ))
  dispatch call (← var "m") "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_mark_index_eq» (call : Callee) : denote call RangeArrEwoHashMemo.«range_mark_index».body = «range_mark_index» call := by
  simp only [RangeArrEwoHashMemo.«range_mark_index», «range_mark_index», denote_unfold] <;> rfl

/-- `def collect_find_h(xs, t)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `t`）。 -/
def «collect_find_h» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← hashLit [.nil])
  sendBlock call (← dispatch call (← var "xs") "each_with_object" [← var "m"]) "find" [] (blockM ["x", "w"] ["x", "w"] (do
    let _ ← if (← binop .lt (← var "x") (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "w") "[]=" [← dispatch call (← var "w") "size" [], ← var "x"]
    binop .gt (← var "x") (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «collect_find_h_eq» (call : Callee) : denote call RangeArrEwoHashMemo.«collect_find_h».body = «collect_find_h» call := by
  simp only [RangeArrEwoHashMemo.«collect_find_h», «collect_find_h», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RangeArrEwoHashMemo.Code
