-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/ewi_select_raise.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EwiSelectRaise

open SpinelSem

/-- `def ewi_big_pairs(xs, m)` -/
def «ewi_big_pairs» : MethodDef where
  name := "ewi_big_pairs"
  params := ["xs", "m"]
  body := (.seq (.assign "r" .nil) (.seq (.rescue (.assign "r" (.sendBlock (.send (.var "xs") "each_with_index" []) "select" [] ["x", "i"] ["x", "i"] (.seq (.ite (.binop .ge (.var "i") (.var "m")) (.raiseC "IndexError" (.str "IndexError")) .nil) (.binop .gt (.var "x") (.var "i"))))) [{ classes := ["IndexError"], var := none }] [.nil]) (.var "r")))

/-- `def range_ewi_even_pairs(lo, hi, m)` -/
def «range_ewi_even_pairs» : MethodDef where
  name := "range_ewi_even_pairs"
  params := ["lo", "hi", "m"]
  body := (.seq (.assign "r" .nil) (.seq (.rescue (.assign "r" (.sendBlock (.send (.range (.var "lo") (.var "hi") false) "each_with_index" []) "select" [] ["x", "i"] ["x", "i"] (.seq (.ite (.binop .ge (.var "i") (.var "m")) (.raiseC "IndexError" (.str "IndexError")) .nil) (.binop .eq (.binop .mod (.var "x") (.int 2)) (.int 0))))) [{ classes := ["IndexError"], var := none }] [.nil]) (.var "r")))

/-- `tests/programs/ewi_select_raise.rb` のプログラム全体。 -/
def program : Program := [
  .defn «ewi_big_pairs»,
  .defn «range_ewi_even_pairs»,
  .expr (.pOut [(.call "ewi_big_pairs" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)]), (.int 5)])]),
  .expr (.pOut [(.call "ewi_big_pairs" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)]), (.int 4)])]),
  .expr (.pOut [(.call "ewi_big_pairs" [(.arr [(.int 0), (.int 0)]), (.int 5)])]),
  .expr (.pOut [(.call "ewi_big_pairs" [(.arr []), (.int 0)])]),
  .expr (.pOut [(.call "ewi_big_pairs" [(.arr [(.int 9), (.int 8)]), (.int 0)])]),
  .expr (.pOut [(.call "range_ewi_even_pairs" [(.int 1), (.int 6), (.int 10)])]),
  .expr (.pOut [(.call "range_ewi_even_pairs" [(.int 1), (.int 6), (.int 3)])]),
  .expr (.pOut [(.call "range_ewi_even_pairs" [(.int (-3)), (.int 3), (.int 7)])]),
  .expr (.pOut [(.call "range_ewi_even_pairs" [(.int 4), (.int 1), (.int 0)])])]

end SpinelSem.FromRuby.EwiSelectRaise

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EwiSelectRaise.Code

open SpinelSem

/-- `def ewi_big_pairs(xs, m)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `m`）。 -/
def «ewi_big_pairs» (call : Callee) : RubyM Value := do
  let _ ← assign "r" .nil
  let _ ← rescueM (do
    assign "r" (← sendBlock call (← dispatch call (← var "xs") "each_with_index" []) "select" [] (blockM ["x", "i"] ["x", "i"] (do
      let _ ← if (← binop .ge (← var "i") (← var "m")).truthy then (do
          raiseCM "IndexError" (← strLit "IndexError")
        ) else (do
          pure .nil
        )
      binop .gt (← var "x") (← var "i")
    )))
  ) [{ classes := ["IndexError"], var := none }] [
    (do
      pure .nil
    )]
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ewi_big_pairs_eq» (call : Callee) : denote call EwiSelectRaise.«ewi_big_pairs».body = «ewi_big_pairs» call := by
  simp only [EwiSelectRaise.«ewi_big_pairs», «ewi_big_pairs», denote_unfold] <;> rfl

/-- `def range_ewi_even_pairs(lo, hi, m)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `m`）。 -/
def «range_ewi_even_pairs» (call : Callee) : RubyM Value := do
  let _ ← assign "r" .nil
  let _ ← rescueM (do
    assign "r" (← sendBlock call (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each_with_index" []) "select" [] (blockM ["x", "i"] ["x", "i"] (do
      let _ ← if (← binop .ge (← var "i") (← var "m")).truthy then (do
          raiseCM "IndexError" (← strLit "IndexError")
        ) else (do
          pure .nil
        )
      binop .eq (← binop .mod (← var "x") (← lit 2)) (← lit 0)
    )))
  ) [{ classes := ["IndexError"], var := none }] [
    (do
      pure .nil
    )]
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_ewi_even_pairs_eq» (call : Callee) : denote call EwiSelectRaise.«range_ewi_even_pairs».body = «range_ewi_even_pairs» call := by
  simp only [EwiSelectRaise.«range_ewi_even_pairs», «range_ewi_even_pairs», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EwiSelectRaise.Code
