-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/range_ewi_find_index_break.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RangeEwiFindIndexBreak

open SpinelSem

/-- `def range_cons_index_eq(lo, hi, n, t, u)` -/
def «range_cons_index_eq» : MethodDef where
  name := "range_cons_index_eq"
  params := ["lo", "hi", "n", "t", "u"]
  body := (.sendBlock (.send (.range (.var "lo") (.var "hi") false) "each_cons" [(.var "n")]) "find_index" [] ["w"] ["w"] (.seq (.ite (.binop .gt (.send (.var "w") "[]" [(.int 0)]) (.var "t")) (.brk (.send (.var "w") "[]" [(.int 0)])) .nil) (.binop .eq (.send (.var "w") "[]" [(.int 0)]) (.var "u"))))

/-- `def range_slice_index_eq(lo, hi, n, t, u)` -/
def «range_slice_index_eq» : MethodDef where
  name := "range_slice_index_eq"
  params := ["lo", "hi", "n", "t", "u"]
  body := (.sendBlock (.send (.range (.var "lo") (.var "hi") false) "each_slice" [(.var "n")]) "find_index" [] ["s"] ["s"] (.seq (.ite (.binop .gt (.send (.var "s") "[]" [(.int 0)]) (.var "t")) (.brk .nil) .nil) (.binop .eq (.send (.var "s") "[]" [(.int 0)]) (.var "u"))))

/-- `def ewi_index_at_least(xs, t)` -/
def «ewi_index_at_least» : MethodDef where
  name := "ewi_index_at_least"
  params := ["xs", "t"]
  body := (.sendBlock (.send (.var "xs") "each_with_index" []) "find_index" [] ["x", "i"] ["x", "i"] (.seq (.ite (.binop .lt (.var "x") (.int 0)) (.brk (.var "x")) .nil) (.binop .ge (.var "x") (.var "t"))))

/-- `def range_wi_index_eq(lo, hi, t, u)` -/
def «range_wi_index_eq» : MethodDef where
  name := "range_wi_index_eq"
  params := ["lo", "hi", "t", "u"]
  body := (.sendBlock (.send (.send (.range (.var "lo") (.var "hi") false) "each" []) "with_index" [(.int 1)]) "find_index" [] ["x", "i"] ["x", "i"] (.seq (.ite (.binop .gt (.var "i") (.var "t")) (.brk .nil) .nil) (.binop .eq (.var "x") (.var "u"))))

/-- `tests/programs/range_ewi_find_index_break.rb` のプログラム全体。 -/
def program : Program := [
  .defn «range_cons_index_eq»,
  .defn «range_slice_index_eq»,
  .defn «ewi_index_at_least»,
  .defn «range_wi_index_eq»,
  .expr (.pOut [(.call "range_cons_index_eq" [(.int 1), (.int 6), (.int 2), (.int 20), (.int 3)])]),
  .expr (.pOut [(.call "range_cons_index_eq" [(.int 1), (.int 6), (.int 2), (.int 20), (.int 9)])]),
  .expr (.pOut [(.call "range_cons_index_eq" [(.int 1), (.int 6), (.int 3), (.int 2), (.int 5)])]),
  .expr (.pOut [(.call "range_cons_index_eq" [(.int 1), (.int 6), (.int 3), (.int 2), (.int 2)])]),
  .expr (.pOut [(.call "range_cons_index_eq" [(.int 1), (.int 2), (.int 3), (.int 0), (.int 0)])]),
  .expr (.pOut [(.call "range_cons_index_eq" [(.int (-3)), (.int 3), (.int 4), (.int 10), (.int (-2))])]),
  .expr (.pOut [(.call "range_slice_index_eq" [(.int 1), (.int 10), (.int 3), (.int 20), (.int 7)])]),
  .expr (.pOut [(.call "range_slice_index_eq" [(.int 1), (.int 10), (.int 3), (.int 20), (.int 5)])]),
  .expr (.pOut [(.call "range_slice_index_eq" [(.int 1), (.int 10), (.int 3), (.int 5), (.int 10)])]),
  .expr (.pOut [(.call "range_slice_index_eq" [(.int 1), (.int 10), (.int 3), (.int 5), (.int 4)])]),
  .expr (.pOut [(.call "range_slice_index_eq" [(.int 5), (.int 1), (.int 2), (.int 0), (.int 0)])]),
  .expr (.pOut [(.call "range_slice_index_eq" [(.int (-4)), (.int 4), (.int 4), (.int 10), (.int 0)])]),
  .expr (.pOut [(.call "ewi_index_at_least" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5), (.int 9)]), (.int 5)])]),
  .expr (.pOut [(.call "ewi_index_at_least" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5), (.int 9)]), (.int 10)])]),
  .expr (.pOut [(.call "ewi_index_at_least" [(.arr [(.int 3), (.int 1), (.int (-4)), (.int 1), (.int 5), (.int 9)]), (.int 5)])]),
  .expr (.pOut [(.call "ewi_index_at_least" [(.arr [(.int 3), (.int 1), (.int (-4)), (.int 1), (.int 5), (.int 9)]), (.int 2)])]),
  .expr (.pOut [(.call "ewi_index_at_least" [(.arr []), (.int 0)])]),
  .expr (.pOut [(.call "range_wi_index_eq" [(.int 1), (.int 5), (.int 10), (.int 4)])]),
  .expr (.pOut [(.call "range_wi_index_eq" [(.int 1), (.int 5), (.int 10), (.int 9)])]),
  .expr (.pOut [(.call "range_wi_index_eq" [(.int 1), (.int 5), (.int 2), (.int 4)])]),
  .expr (.pOut [(.call "range_wi_index_eq" [(.int 1), (.int 5), (.int 4), (.int 4)])]),
  .expr (.pOut [(.call "range_wi_index_eq" [(.int 5), (.int 1), (.int 0), (.int 0)])]),
  .expr (.pOut [(.call "range_wi_index_eq" [(.int (-3)), (.int 3), (.int 10), (.int 0)])])]

end SpinelSem.FromRuby.RangeEwiFindIndexBreak

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RangeEwiFindIndexBreak.Code

open SpinelSem

/-- `def range_cons_index_eq(lo, hi, n, t, u)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `n`, `t`, `u`）。 -/
def «range_cons_index_eq» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each_cons" [← var "n"]) "find_index" [] (blockM ["w"] ["w"] (do
    let _ ← if (← binop .gt (← dispatch call (← var "w") "[]" [← lit 0]) (← var "t")).truthy then (do
        breakM (← dispatch call (← var "w") "[]" [← lit 0])
      ) else (do
        pure .nil
      )
    binop .eq (← dispatch call (← var "w") "[]" [← lit 0]) (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_cons_index_eq_eq» (call : Callee) : denote call RangeEwiFindIndexBreak.«range_cons_index_eq».body = «range_cons_index_eq» call := by
  simp only [RangeEwiFindIndexBreak.«range_cons_index_eq», «range_cons_index_eq», denote_unfold] <;> rfl

/-- `def range_slice_index_eq(lo, hi, n, t, u)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `n`, `t`, `u`）。 -/
def «range_slice_index_eq» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each_slice" [← var "n"]) "find_index" [] (blockM ["s"] ["s"] (do
    let _ ← if (← binop .gt (← dispatch call (← var "s") "[]" [← lit 0]) (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .eq (← dispatch call (← var "s") "[]" [← lit 0]) (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_slice_index_eq_eq» (call : Callee) : denote call RangeEwiFindIndexBreak.«range_slice_index_eq».body = «range_slice_index_eq» call := by
  simp only [RangeEwiFindIndexBreak.«range_slice_index_eq», «range_slice_index_eq», denote_unfold] <;> rfl

/-- `def ewi_index_at_least(xs, t)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `t`）。 -/
def «ewi_index_at_least» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "each_with_index" []) "find_index" [] (blockM ["x", "i"] ["x", "i"] (do
    let _ ← if (← binop .lt (← var "x") (← lit 0)).truthy then (do
        breakM (← var "x")
      ) else (do
        pure .nil
      )
    binop .ge (← var "x") (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ewi_index_at_least_eq» (call : Callee) : denote call RangeEwiFindIndexBreak.«ewi_index_at_least».body = «ewi_index_at_least» call := by
  simp only [RangeEwiFindIndexBreak.«ewi_index_at_least», «ewi_index_at_least», denote_unfold] <;> rfl

/-- `def range_wi_index_eq(lo, hi, t, u)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `t`, `u`）。 -/
def «range_wi_index_eq» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each" []) "with_index" [← lit 1]) "find_index" [] (blockM ["x", "i"] ["x", "i"] (do
    let _ ← if (← binop .gt (← var "i") (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .eq (← var "x") (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_wi_index_eq_eq» (call : Callee) : denote call RangeEwiFindIndexBreak.«range_wi_index_eq».body = «range_wi_index_eq» call := by
  simp only [RangeEwiFindIndexBreak.«range_wi_index_eq», «range_wi_index_eq», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RangeEwiFindIndexBreak.Code
