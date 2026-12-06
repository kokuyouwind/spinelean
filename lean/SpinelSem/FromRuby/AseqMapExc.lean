-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/aseq_map_exc.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.AseqMapExc

open SpinelSem

/-- `def aseq_gap_sum(a, b, s)` -/
def «aseq_gap_sum» : MethodDef where
  name := "aseq_gap_sum"
  params := ["a", "b", "s"]
  body := (.seq (.assign "e" (.send (.var "a") "step" [(.var "b"), (.var "s")])) (.seq (.assign "t" (.int 0)) (.seq (.rescue (.seq (.send (.var "e") "next" []) (.sendBlock (.var "e") "map" [] ["x"] ["x"] (.assign "t" (.binop .add (.var "t") (.binop .sub (.send (.var "e") "next" []) (.var "x")))))) [{ classes := ["StopIteration"], var := none }] [.nil]) (.var "t"))))

/-- `tests/programs/aseq_map_exc.rb` のプログラム全体。 -/
def program : Program := [
  .defn «aseq_gap_sum»,
  .expr (.pOut [(.call "aseq_gap_sum" [(.int 1), (.int 10), (.int 3)])]),
  .expr (.pOut [(.call "aseq_gap_sum" [(.int 10), (.int (-5)), (.int (-4))])]),
  .expr (.pOut [(.call "aseq_gap_sum" [(.int 3), (.int 3), (.int 1)])]),
  .expr (.pOut [(.call "aseq_gap_sum" [(.int 5), (.int 1), (.int 1)])])]

end SpinelSem.FromRuby.AseqMapExc

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.AseqMapExc.Code

open SpinelSem

/-- `def aseq_gap_sum(a, b, s)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`, `s`）。 -/
def «aseq_gap_sum» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← var "a") "step" [← var "b", ← var "s"])
  let _ ← assign "t" (← lit 0)
  let _ ← rescueM (do
    let _ ← dispatch call (← var "e") "next" []
    sendBlock call (← var "e") "map" [] (blockM ["x"] ["x"] (do
      assign "t" (← binop .add (← var "t") (← binop .sub (← dispatch call (← var "e") "next" []) (← var "x")))
    ))
  ) [{ classes := ["StopIteration"], var := none }] [
    (do
      pure .nil
    )]
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «aseq_gap_sum_eq» (call : Callee) : denote call AseqMapExc.«aseq_gap_sum».body = «aseq_gap_sum» call := by
  simp only [AseqMapExc.«aseq_gap_sum», «aseq_gap_sum», denote_unfold] <;> rfl

end SpinelSem.FromRuby.AseqMapExc.Code
