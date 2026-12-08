-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/range_slice_cons_enumr.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RangeSliceConsEnumr

open SpinelSem

/-- `def range_slice_wi_rev(lo, up, k, m)` -/
def «range_slice_wi_rev» : MethodDef where
  name := "range_slice_wi_rev"
  params := ["lo", "up", "k", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.rescue (.sendBlock (.send (.send (.range (.var "lo") (.var "up") false) "each_slice" [(.var "k")]) "with_index" [(.int 1)]) "reverse_each" [] ["s", "i"] ["s", "i"] (.seq (.ite (.binop .lt (.var "i") (.var "m")) (.raiseC "IndexError" (.str "IndexError")) .nil) (.assign "t" (.binop .add (.var "t") (.send (.var "s") "length" []))))) [{ classes := ["IndexError"], var := none }] [.nil]) (.var "t")))

/-- `def range_cons_wi_rev(lo, up, k, m)` -/
def «range_cons_wi_rev» : MethodDef where
  name := "range_cons_wi_rev"
  params := ["lo", "up", "k", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.sendBlock (.send (.send (.range (.var "lo") (.var "up") false) "each_cons" [(.var "k")]) "with_index" [(.int 1)]) "reverse_each" [] ["w", "i"] ["w", "i"] (.seq (.ite (.binop .lt (.var "i") (.var "m")) (.brk .nil) .nil) (.assign "t" (.binop .add (.var "t") (.send (.var "w") "length" []))))) (.var "t")))

/-- `tests/programs/range_slice_cons_enumr.rb` のプログラム全体。 -/
def program : Program := [
  .defn «range_slice_wi_rev»,
  .defn «range_cons_wi_rev»,
  .expr (.pOut [(.call "range_slice_wi_rev" [(.int 1), (.int 7), (.int 3), (.int 2)]), (.call "range_slice_wi_rev" [(.int 1), (.int 7), (.int 3), (.int 0)]), (.call "range_slice_wi_rev" [(.int 5), (.int 4), (.int 2), (.int 1)])]),
  .expr (.pOut [(.call "range_slice_wi_rev" [(.int (-3)), (.int 6), (.int 4), (.int 3)]), (.call "range_slice_wi_rev" [(.int 0), (.int 5), (.int 2), (.int 9)])]),
  .expr (.pOut [(.call "range_cons_wi_rev" [(.int 1), (.int 7), (.int 3), (.int 3)]), (.call "range_cons_wi_rev" [(.int 1), (.int 7), (.int 3), (.int 0)]), (.call "range_cons_wi_rev" [(.int 5), (.int 4), (.int 2), (.int 1)])]),
  .expr (.pOut [(.call "range_cons_wi_rev" [(.int 2), (.int 3), (.int 3), (.int 1)]), (.call "range_cons_wi_rev" [(.int (-2)), (.int 2), (.int 1), (.int 5)])])]

end SpinelSem.FromRuby.RangeSliceConsEnumr

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RangeSliceConsEnumr.Code

open SpinelSem

/-- `def range_slice_wi_rev(lo, up, k, m)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `up`, `k`, `m`）。 -/
def «range_slice_wi_rev» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← rescueM (do
    sendBlock call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "up")) "each_slice" [← var "k"]) "with_index" [← lit 1]) "reverse_each" [] (blockM ["s", "i"] ["s", "i"] (do
      let _ ← if (← binop .lt (← var "i") (← var "m")).truthy then (do
          raiseCM "IndexError" (← strLit "IndexError")
        ) else (do
          pure .nil
        )
      assign "t" (← binop .add (← var "t") (← dispatch call (← var "s") "length" []))
    ))
  ) [{ classes := ["IndexError"], var := none }] [
    (do
      pure .nil
    )]
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_slice_wi_rev_eq» (call : Callee) : denote call RangeSliceConsEnumr.«range_slice_wi_rev».body = «range_slice_wi_rev» call := by
  simp only [RangeSliceConsEnumr.«range_slice_wi_rev», «range_slice_wi_rev», denote_unfold] <;> rfl

/-- `def range_cons_wi_rev(lo, up, k, m)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `up`, `k`, `m`）。 -/
def «range_cons_wi_rev» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← sendBlock call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "up")) "each_cons" [← var "k"]) "with_index" [← lit 1]) "reverse_each" [] (blockM ["w", "i"] ["w", "i"] (do
    let _ ← if (← binop .lt (← var "i") (← var "m")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    assign "t" (← binop .add (← var "t") (← dispatch call (← var "w") "length" []))
  ))
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_cons_wi_rev_eq» (call : Callee) : denote call RangeSliceConsEnumr.«range_cons_wi_rev».body = «range_cons_wi_rev» call := by
  simp only [RangeSliceConsEnumr.«range_cons_wi_rev», «range_cons_wi_rev», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RangeSliceConsEnumr.Code
