-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/range_ewi_next.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RangeEwiNext

open SpinelSem

/-- `def range_isum(a, b)` -/
def «range_isum» : MethodDef where
  name := "range_isum"
  params := ["a", "b"]
  body := (.seq (.assign "e" (.send (.range (.var "a") (.var "b") false) "each_with_index" [])) (.seq (.assign "t" (.int 0)) (.seq (.callBlock "%loop" [] [] ["pair"] (.seq (.assign "pair" (.send (.var "e") "next" [])) (.assign "t" (.binop .add (.var "t") (.binop .mul (.send (.var "pair") "[]" [(.int 0)]) (.send (.var "pair") "[]" [(.int 1)])))))) (.var "t"))))

/-- `tests/programs/range_ewi_next.rb` のプログラム全体。 -/
def program : Program := [
  .defn «range_isum»,
  .expr (.pOut [(.call "range_isum" [(.int 5), (.int 8)])]),
  .expr (.pOut [(.call "range_isum" [(.int 3), (.int 1)])]),
  .expr (.pOut [(.call "range_isum" [(.int (-2)), (.int 2)])])]

end SpinelSem.FromRuby.RangeEwiNext

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RangeEwiNext.Code

open SpinelSem

/-- `def range_isum(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «range_isum» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← rangeM false (← var "a") (← var "b")) "each_with_index" [])
  let _ ← assign "t" (← lit 0)
  let _ ← callBlockM call "%loop" [] (blockM [] ["pair"] (do
    let _ ← assign "pair" (← dispatch call (← var "e") "next" [])
    assign "t" (← binop .add (← var "t") (← binop .mul (← dispatch call (← var "pair") "[]" [← lit 0]) (← dispatch call (← var "pair") "[]" [← lit 1])))
  ))
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_isum_eq» (call : Callee) : denote call RangeEwiNext.«range_isum».body = «range_isum» call := by
  simp only [RangeEwiNext.«range_isum», «range_isum», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RangeEwiNext.Code
