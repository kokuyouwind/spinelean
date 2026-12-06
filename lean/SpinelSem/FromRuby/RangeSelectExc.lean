-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/range_select_exc.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RangeSelectExc

open SpinelSem

/-- `def range_gap_sum(lo, hi)` -/
def «range_gap_sum» : MethodDef where
  name := "range_gap_sum"
  params := ["lo", "hi"]
  body := (.seq (.assign "e" (.send (.range (.var "lo") (.var "hi") false) "each" [])) (.seq (.assign "t" (.int 0)) (.seq (.rescue (.seq (.send (.var "e") "next" []) (.sendBlock (.var "e") "select" [] ["x"] ["x"] (.assign "t" (.binop .add (.var "t") (.binop .sub (.send (.var "e") "next" []) (.var "x")))))) [{ classes := ["StopIteration"], var := none }] [.nil]) (.var "t"))))

/-- `tests/programs/range_select_exc.rb` のプログラム全体。 -/
def program : Program := [
  .defn «range_gap_sum»,
  .expr (.pOut [(.call "range_gap_sum" [(.int 1), (.int 5)])]),
  .expr (.pOut [(.call "range_gap_sum" [(.int (-2)), (.int 7)])]),
  .expr (.pOut [(.call "range_gap_sum" [(.int 3), (.int 3)])]),
  .expr (.pOut [(.call "range_gap_sum" [(.int 5), (.int 1)])])]

end SpinelSem.FromRuby.RangeSelectExc

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RangeSelectExc.Code

open SpinelSem

/-- `def range_gap_sum(lo, hi)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`）。 -/
def «range_gap_sum» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each" [])
  let _ ← assign "t" (← lit 0)
  let _ ← rescueM (do
    let _ ← dispatch call (← var "e") "next" []
    sendBlock call (← var "e") "select" [] (blockM ["x"] ["x"] (do
      assign "t" (← binop .add (← var "t") (← binop .sub (← dispatch call (← var "e") "next" []) (← var "x")))
    ))
  ) [{ classes := ["StopIteration"], var := none }] [
    (do
      pure .nil
    )]
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_gap_sum_eq» (call : Callee) : denote call RangeSelectExc.«range_gap_sum».body = «range_gap_sum» call := by
  simp only [RangeSelectExc.«range_gap_sum», «range_gap_sum», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RangeSelectExc.Code
