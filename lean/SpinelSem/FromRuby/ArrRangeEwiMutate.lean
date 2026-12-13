-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/arr_range_ewi_mutate.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArrRangeEwiMutate

open SpinelSem

/-- `def arr_ewi_cons_last_any(xs, k, t)` -/
def «arr_ewi_cons_last_any» : MethodDef where
  name := "arr_ewi_cons_last_any"
  params := ["xs", "k", "t"]
  body := (.sendBlock (.send (.send (.var "xs") "each_with_index" []) "each_cons" [(.var "k")]) "any?" [] ["s"] ["s"] (.seq (.ite (.binop .lt (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) (.int 0)) (.brk .nil) .nil) (.seq (.send (.var "s") "[]=" [(.int 0), (.send (.var "s") "last" [])]) (.binop .gt (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) (.var "t")))))

/-- `def range_ewi_cons_dup_count(lo, up, k, t)` -/
def «range_ewi_cons_dup_count» : MethodDef where
  name := "range_ewi_cons_dup_count"
  params := ["lo", "up", "k", "t"]
  body := (.sendBlock (.send (.send (.range (.var "lo") (.var "up") false) "each_with_index" []) "each_cons" [(.var "k")]) "count" [] ["s"] ["s"] (.seq (.send (.var "s") "<<" [(.send (.var "s") "[]" [(.int 0)])]) (.binop .gt (.send (.send (.var "s") "last" []) "[]" [(.int 0)]) (.var "t"))))

/-- `def arr_ewi_slice_double_count(xs, k, t)` -/
def «arr_ewi_slice_double_count» : MethodDef where
  name := "arr_ewi_slice_double_count"
  params := ["xs", "k", "t"]
  body := (.sendBlock (.send (.send (.var "xs") "each_with_index" []) "each_slice" [(.var "k")]) "count" [] ["s"] ["s"] (.seq (.send (.send (.var "s") "[]" [(.int 0)]) "[]=" [(.int 0), (.binop .mul (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) (.int 2))]) (.binop .gt (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) (.var "t"))))

/-- `def range_ewi_slice_last_index(lo, up, k, u, t)` -/
def «range_ewi_slice_last_index» : MethodDef where
  name := "range_ewi_slice_last_index"
  params := ["lo", "up", "k", "u", "t"]
  body := (.sendBlock (.send (.send (.range (.var "lo") (.var "up") false) "each_with_index" []) "each_slice" [(.var "k")]) "find_index" [] ["s"] ["s"] (.seq (.ite (.binop .gt (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) (.var "t")) (.brk .nil) .nil) (.seq (.send (.var "s") "[]=" [(.int 0), (.send (.var "s") "last" [])]) (.binop .eq (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) (.var "u")))))

/-- `tests/programs/arr_range_ewi_mutate.rb` のプログラム全体。 -/
def program : Program := [
  .defn «arr_ewi_cons_last_any»,
  .defn «range_ewi_cons_dup_count»,
  .defn «arr_ewi_slice_double_count»,
  .defn «range_ewi_slice_last_index»,
  .expr (.assign "xs" (.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)])),
  .expr (.assign "ys" (.arr [(.int 3), (.int 9), (.int (-1)), (.int 7)])),
  .expr (.pOut [(.call "arr_ewi_cons_last_any" [(.var "xs"), (.int 2), (.int 4)])]),
  .expr (.pOut [(.call "arr_ewi_cons_last_any" [(.var "xs"), (.int 3), (.int 5)])]),
  .expr (.pOut [(.call "arr_ewi_cons_last_any" [(.var "ys"), (.int 2), (.int 99)])]),
  .expr (.pOut [(.call "range_ewi_cons_dup_count" [(.int 1), (.int 6), (.int 2), (.int 3)])]),
  .expr (.pOut [(.call "range_ewi_cons_dup_count" [(.int 5), (.int 9), (.int 3), (.int 6)])]),
  .expr (.pOut [(.call "arr_ewi_slice_double_count" [(.var "xs"), (.int 2), (.int 5)])]),
  .expr (.pOut [(.call "arr_ewi_slice_double_count" [(.var "ys"), (.int 3), (.int 0)])]),
  .expr (.pOut [(.call "range_ewi_slice_last_index" [(.int 5), (.int 11), (.int 3), (.int 10), (.int 9)])]),
  .expr (.pOut [(.call "range_ewi_slice_last_index" [(.int 5), (.int 11), (.int 3), (.int 10), (.int 2)])]),
  .expr (.pOut [(.var "xs")])]

end SpinelSem.FromRuby.ArrRangeEwiMutate

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArrRangeEwiMutate.Code

open SpinelSem

/-- `def arr_ewi_cons_last_any(xs, k, t)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `k`, `t`）。 -/
def «arr_ewi_cons_last_any» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "xs") "each_with_index" []) "each_cons" [← var "k"]) "any?" [] (blockM ["s"] ["s"] (do
    let _ ← if (← binop .lt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "s") "[]=" [← lit 0, ← dispatch call (← var "s") "last" []]
    binop .gt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_ewi_cons_last_any_eq» (call : Callee) : denote call ArrRangeEwiMutate.«arr_ewi_cons_last_any».body = «arr_ewi_cons_last_any» call := by
  simp only [ArrRangeEwiMutate.«arr_ewi_cons_last_any», «arr_ewi_cons_last_any», denote_unfold] <;> rfl

/-- `def range_ewi_cons_dup_count(lo, up, k, t)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `up`, `k`, `t`）。 -/
def «range_ewi_cons_dup_count» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "up")) "each_with_index" []) "each_cons" [← var "k"]) "count" [] (blockM ["s"] ["s"] (do
    let _ ← dispatch call (← var "s") "<<" [← dispatch call (← var "s") "[]" [← lit 0]]
    binop .gt (← dispatch call (← dispatch call (← var "s") "last" []) "[]" [← lit 0]) (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_ewi_cons_dup_count_eq» (call : Callee) : denote call ArrRangeEwiMutate.«range_ewi_cons_dup_count».body = «range_ewi_cons_dup_count» call := by
  simp only [ArrRangeEwiMutate.«range_ewi_cons_dup_count», «range_ewi_cons_dup_count», denote_unfold] <;> rfl

/-- `def arr_ewi_slice_double_count(xs, k, t)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `k`, `t`）。 -/
def «arr_ewi_slice_double_count» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "xs") "each_with_index" []) "each_slice" [← var "k"]) "count" [] (blockM ["s"] ["s"] (do
    let _ ← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]=" [← lit 0, ← binop .mul (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) (← lit 2)]
    binop .gt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_ewi_slice_double_count_eq» (call : Callee) : denote call ArrRangeEwiMutate.«arr_ewi_slice_double_count».body = «arr_ewi_slice_double_count» call := by
  simp only [ArrRangeEwiMutate.«arr_ewi_slice_double_count», «arr_ewi_slice_double_count», denote_unfold] <;> rfl

/-- `def range_ewi_slice_last_index(lo, up, k, u, t)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `up`, `k`, `u`, `t`）。 -/
def «range_ewi_slice_last_index» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "up")) "each_with_index" []) "each_slice" [← var "k"]) "find_index" [] (blockM ["s"] ["s"] (do
    let _ ← if (← binop .gt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "s") "[]=" [← lit 0, ← dispatch call (← var "s") "last" []]
    binop .eq (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_ewi_slice_last_index_eq» (call : Callee) : denote call ArrRangeEwiMutate.«range_ewi_slice_last_index».body = «range_ewi_slice_last_index» call := by
  simp only [ArrRangeEwiMutate.«range_ewi_slice_last_index», «range_ewi_slice_last_index», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ArrRangeEwiMutate.Code
