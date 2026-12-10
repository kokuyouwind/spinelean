-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/range_all_none_break.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RangeAllNoneBreak

open SpinelSem

/-- `def range_ewi_all_ne(lo, hi, t, u)` -/
def «range_ewi_all_ne» : MethodDef where
  name := "range_ewi_all_ne"
  params := ["lo", "hi", "t", "u"]
  body := (.sendBlock (.send (.range (.var "lo") (.var "hi") false) "each_with_index" []) "all?" [] ["x", "i"] ["x", "i"] (.seq (.ite (.binop .gt (.var "x") (.var "t")) (.brk (.var "i")) .nil) (.binop .ne (.var "x") (.var "u"))))

/-- `def range_wi_none_eq(lo, hi, t, u)` -/
def «range_wi_none_eq» : MethodDef where
  name := "range_wi_none_eq"
  params := ["lo", "hi", "t", "u"]
  body := (.sendBlock (.send (.send (.range (.var "lo") (.var "hi") false) "each" []) "with_index" [(.int 1)]) "none?" [] ["x", "i"] ["x", "i"] (.seq (.ite (.binop .gt (.var "i") (.var "t")) (.brk .nil) .nil) (.binop .eq (.var "x") (.var "u"))))

/-- `tests/programs/range_all_none_break.rb` のプログラム全体。 -/
def program : Program := [
  .defn «range_ewi_all_ne»,
  .defn «range_wi_none_eq»,
  .expr (.pOut [(.call "range_ewi_all_ne" [(.int 1), (.int 5), (.int 10), (.int 9)])]),
  .expr (.pOut [(.call "range_ewi_all_ne" [(.int 1), (.int 5), (.int 10), (.int 3)])]),
  .expr (.pOut [(.call "range_ewi_all_ne" [(.int 1), (.int 5), (.int 3), (.int 9)])]),
  .expr (.pOut [(.call "range_ewi_all_ne" [(.int 1), (.int 5), (.int 3), (.int 4)])]),
  .expr (.pOut [(.call "range_ewi_all_ne" [(.int 5), (.int 1), (.int 0), (.int 0)])]),
  .expr (.pOut [(.call "range_ewi_all_ne" [(.int (-3)), (.int 3), (.int 0), (.int (-1))])]),
  .expr (.pOut [(.call "range_wi_none_eq" [(.int 1), (.int 5), (.int 10), (.int 9)])]),
  .expr (.pOut [(.call "range_wi_none_eq" [(.int 1), (.int 5), (.int 10), (.int 3)])]),
  .expr (.pOut [(.call "range_wi_none_eq" [(.int 1), (.int 5), (.int 2), (.int 4)])]),
  .expr (.pOut [(.call "range_wi_none_eq" [(.int 1), (.int 5), (.int 2), (.int 2)])]),
  .expr (.pOut [(.call "range_wi_none_eq" [(.int 5), (.int 1), (.int 0), (.int 0)])]),
  .expr (.pOut [(.call "range_wi_none_eq" [(.int (-3)), (.int 3), (.int 0), (.int (-3))])])]

end SpinelSem.FromRuby.RangeAllNoneBreak

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RangeAllNoneBreak.Code

open SpinelSem

/-- `def range_ewi_all_ne(lo, hi, t, u)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `t`, `u`）。 -/
def «range_ewi_all_ne» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each_with_index" []) "all?" [] (blockM ["x", "i"] ["x", "i"] (do
    let _ ← if (← binop .gt (← var "x") (← var "t")).truthy then (do
        breakM (← var "i")
      ) else (do
        pure .nil
      )
    binop .ne (← var "x") (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_ewi_all_ne_eq» (call : Callee) : denote call RangeAllNoneBreak.«range_ewi_all_ne».body = «range_ewi_all_ne» call := by
  simp only [RangeAllNoneBreak.«range_ewi_all_ne», «range_ewi_all_ne», denote_unfold] <;> rfl

/-- `def range_wi_none_eq(lo, hi, t, u)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `t`, `u`）。 -/
def «range_wi_none_eq» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each" []) "with_index" [← lit 1]) "none?" [] (blockM ["x", "i"] ["x", "i"] (do
    let _ ← if (← binop .gt (← var "i") (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .eq (← var "x") (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_wi_none_eq_eq» (call : Callee) : denote call RangeAllNoneBreak.«range_wi_none_eq».body = «range_wi_none_eq» call := by
  simp only [RangeAllNoneBreak.«range_wi_none_eq», «range_wi_none_eq», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RangeAllNoneBreak.Code
