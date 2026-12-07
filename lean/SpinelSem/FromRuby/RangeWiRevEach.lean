-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/range_wi_rev_each.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RangeWiRevEach

open SpinelSem

/-- `def range_wi_rev(lo, up, m)` -/
def «range_wi_rev» : MethodDef where
  name := "range_wi_rev"
  params := ["lo", "up", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.sendBlock (.send (.send (.range (.var "lo") (.var "up") false) "each" []) "with_index" [(.int 1)]) "reverse_each" [] ["x", "i"] ["x", "i"] (.seq (.ite (.binop .lt (.var "x") (.var "m")) (.brk .nil) .nil) (.assign "t" (.binop .add (.var "t") (.binop .mul (.var "x") (.var "i")))))) (.var "t")))

/-- `def times_wi_rev(n, m)` -/
def «times_wi_rev» : MethodDef where
  name := "times_wi_rev"
  params := ["n", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.sendBlock (.send (.send (.var "n") "times" []) "with_index" [(.int 1)]) "reverse_each" [] ["x", "i"] ["x", "i"] (.seq (.ite (.binop .lt (.var "x") (.var "m")) (.brk .nil) .nil) (.assign "t" (.binop .add (.var "t") (.binop .add (.var "x") (.var "i")))))) (.var "t")))

/-- `tests/programs/range_wi_rev_each.rb` のプログラム全体。 -/
def program : Program := [
  .defn «range_wi_rev»,
  .defn «times_wi_rev»,
  .expr (.pOut [(.call "range_wi_rev" [(.int 1), (.int 5), (.int 3)])]),
  .expr (.pOut [(.call "range_wi_rev" [(.int 1), (.int 5), (.int 0)])]),
  .expr (.pOut [(.call "range_wi_rev" [(.int 1), (.int 5), (.int 6)])]),
  .expr (.pOut [(.call "range_wi_rev" [(.int 5), (.int 1), (.int 0)])]),
  .expr (.pOut [(.call "range_wi_rev" [(.int (-2)), (.int 2), (.int (-1))])]),
  .expr (.pOut [(.call "times_wi_rev" [(.int 5), (.int 2)])]),
  .expr (.pOut [(.call "times_wi_rev" [(.int 5), (.int 0)])]),
  .expr (.pOut [(.call "times_wi_rev" [(.int 0), (.int 0)])]),
  .expr (.pOut [(.call "times_wi_rev" [(.int 3), (.int 9)])])]

end SpinelSem.FromRuby.RangeWiRevEach

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RangeWiRevEach.Code

open SpinelSem

/-- `def range_wi_rev(lo, up, m)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `up`, `m`）。 -/
def «range_wi_rev» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← sendBlock call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "up")) "each" []) "with_index" [← lit 1]) "reverse_each" [] (blockM ["x", "i"] ["x", "i"] (do
    let _ ← if (← binop .lt (← var "x") (← var "m")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    assign "t" (← binop .add (← var "t") (← binop .mul (← var "x") (← var "i")))
  ))
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_wi_rev_eq» (call : Callee) : denote call RangeWiRevEach.«range_wi_rev».body = «range_wi_rev» call := by
  simp only [RangeWiRevEach.«range_wi_rev», «range_wi_rev», denote_unfold] <;> rfl

/-- `def times_wi_rev(n, m)` を翻訳した Lean のコード（引数はローカル変数 `n`, `m`）。 -/
def «times_wi_rev» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← sendBlock call (← dispatch call (← dispatch call (← var "n") "times" []) "with_index" [← lit 1]) "reverse_each" [] (blockM ["x", "i"] ["x", "i"] (do
    let _ ← if (← binop .lt (← var "x") (← var "m")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    assign "t" (← binop .add (← var "t") (← binop .add (← var "x") (← var "i")))
  ))
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «times_wi_rev_eq» (call : Callee) : denote call RangeWiRevEach.«times_wi_rev».body = «times_wi_rev» call := by
  simp only [RangeWiRevEach.«times_wi_rev», «times_wi_rev», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RangeWiRevEach.Code
