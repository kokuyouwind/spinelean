-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/arr_range_ewi_slice_cons.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArrRangeEwiSliceCons

open SpinelSem

/-- `def arr_ewi_slice_any(xs, k, t)` -/
def «arr_ewi_slice_any» : MethodDef where
  name := "arr_ewi_slice_any"
  params := ["xs", "k", "t"]
  body := (.sendBlock (.send (.send (.var "xs") "each_with_index" []) "each_slice" [(.var "k")]) "any?" [] ["s"] ["s"] (.seq (.ite (.binop .lt (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) (.var "t")) (.brk .nil) .nil) (.binop .gt (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]))))

/-- `def arr_ewi_slice_find(xs, k, t)` -/
def «arr_ewi_slice_find» : MethodDef where
  name := "arr_ewi_slice_find"
  params := ["xs", "k", "t"]
  body := (.sendBlock (.send (.send (.var "xs") "each_with_index" []) "each_slice" [(.var "k")]) "find" [] ["s"] ["s"] (.seq (.ite (.binop .lt (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) (.int 0)) (.brk .nil) .nil) (.binop .gt (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) (.var "t"))))

/-- `def arr_ewi_cons_count_up(xs, k)` -/
def «arr_ewi_cons_count_up» : MethodDef where
  name := "arr_ewi_cons_count_up"
  params := ["xs", "k"]
  body := (.sendBlock (.send (.send (.var "xs") "each_with_index" []) "each_cons" [(.var "k")]) "count" [] ["s"] ["s"] (.seq (.ite (.binop .lt (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) (.int 0)) (.brk (.int (-1))) .nil) (.binop .lt (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]))))

/-- `def range_ewi_cons_index(lo, up, k, u, t)` -/
def «range_ewi_cons_index» : MethodDef where
  name := "range_ewi_cons_index"
  params := ["lo", "up", "k", "u", "t"]
  body := (.sendBlock (.send (.send (.range (.var "lo") (.var "up") false) "each_with_index" []) "each_cons" [(.var "k")]) "find_index" [] ["s"] ["s"] (.seq (.ite (.binop .gt (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 1)]) (.var "t")) (.brk .nil) .nil) (.binop .eq (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) (.var "u"))))

/-- `tests/programs/arr_range_ewi_slice_cons.rb` のプログラム全体。 -/
def program : Program := [
  .defn «arr_ewi_slice_any»,
  .defn «arr_ewi_slice_find»,
  .defn «arr_ewi_cons_count_up»,
  .defn «range_ewi_cons_index»,
  .expr (.pOut [(.call "arr_ewi_slice_any" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)]), (.int 2), (.int 0)])]),
  .expr (.pOut [(.call "arr_ewi_slice_any" [(.arr [(.int 0), (.int 5), (.int 1), (.int 5)]), (.int 2), (.int 0)])]),
  .expr (.pOut [(.call "arr_ewi_slice_any" [(.arr [(.int 0), (.int 5), (.int 1), (.int 5)]), (.int 2), (.int 1)])]),
  .expr (.pOut [(.call "arr_ewi_slice_find" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)]), (.int 2), (.int 3)])]),
  .expr (.pOut [(.call "arr_ewi_slice_find" [(.arr [(.int 3), (.int 9), (.int (-1)), (.int 7)]), (.int 2), (.int 99)])]),
  .expr (.pOut [(.call "arr_ewi_cons_count_up" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)]), (.int 2)])]),
  .expr (.pOut [(.call "arr_ewi_cons_count_up" [(.arr [(.int 3), (.int 9), (.int (-1)), (.int 7)]), (.int 3)])]),
  .expr (.pOut [(.call "range_ewi_cons_index" [(.int 5), (.int 9), (.int 2), (.int 7), (.int 9)])]),
  .expr (.pOut [(.call "range_ewi_cons_index" [(.int 5), (.int 9), (.int 3), (.int 8), (.int 1)])])]

end SpinelSem.FromRuby.ArrRangeEwiSliceCons

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArrRangeEwiSliceCons.Code

open SpinelSem

/-- `def arr_ewi_slice_any(xs, k, t)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `k`, `t`）。 -/
def «arr_ewi_slice_any» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "xs") "each_with_index" []) "each_slice" [← var "k"]) "any?" [] (blockM ["s"] ["s"] (do
    let _ ← if (← binop .lt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .gt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1])
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_ewi_slice_any_eq» (call : Callee) : denote call ArrRangeEwiSliceCons.«arr_ewi_slice_any».body = «arr_ewi_slice_any» call := by
  simp only [ArrRangeEwiSliceCons.«arr_ewi_slice_any», «arr_ewi_slice_any», denote_unfold] <;> rfl

/-- `def arr_ewi_slice_find(xs, k, t)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `k`, `t`）。 -/
def «arr_ewi_slice_find» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "xs") "each_with_index" []) "each_slice" [← var "k"]) "find" [] (blockM ["s"] ["s"] (do
    let _ ← if (← binop .lt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .gt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_ewi_slice_find_eq» (call : Callee) : denote call ArrRangeEwiSliceCons.«arr_ewi_slice_find».body = «arr_ewi_slice_find» call := by
  simp only [ArrRangeEwiSliceCons.«arr_ewi_slice_find», «arr_ewi_slice_find», denote_unfold] <;> rfl

/-- `def arr_ewi_cons_count_up(xs, k)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `k`）。 -/
def «arr_ewi_cons_count_up» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "xs") "each_with_index" []) "each_cons" [← var "k"]) "count" [] (blockM ["s"] ["s"] (do
    let _ ← if (← binop .lt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) (← lit 0)).truthy then (do
        breakM (← lit (-1))
      ) else (do
        pure .nil
      )
    binop .lt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0])
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_ewi_cons_count_up_eq» (call : Callee) : denote call ArrRangeEwiSliceCons.«arr_ewi_cons_count_up».body = «arr_ewi_cons_count_up» call := by
  simp only [ArrRangeEwiSliceCons.«arr_ewi_cons_count_up», «arr_ewi_cons_count_up», denote_unfold] <;> rfl

/-- `def range_ewi_cons_index(lo, up, k, u, t)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `up`, `k`, `u`, `t`）。 -/
def «range_ewi_cons_index» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "up")) "each_with_index" []) "each_cons" [← var "k"]) "find_index" [] (blockM ["s"] ["s"] (do
    let _ ← if (← binop .gt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 1]) (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .eq (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_ewi_cons_index_eq» (call : Callee) : denote call ArrRangeEwiSliceCons.«range_ewi_cons_index».body = «range_ewi_cons_index» call := by
  simp only [ArrRangeEwiSliceCons.«range_ewi_cons_index», «range_ewi_cons_index», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ArrRangeEwiSliceCons.Code
