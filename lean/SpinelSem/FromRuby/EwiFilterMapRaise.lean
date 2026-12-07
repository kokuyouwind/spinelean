-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/ewi_filter_map_raise.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EwiFilterMapRaise

open SpinelSem

/-- `def ewi_big_prod(xs, m)` -/
def «ewi_big_prod» : MethodDef where
  name := "ewi_big_prod"
  params := ["xs", "m"]
  body := (.seq (.assign "r" .nil) (.seq (.rescue (.assign "r" (.sendBlock (.send (.var "xs") "each_with_index" []) "filter_map" [] ["x", "i"] ["x", "i"] (.seq (.ite (.binop .ge (.var "i") (.var "m")) (.raiseC "IndexError" (.str "IndexError")) .nil) (.ite (.binop .gt (.var "x") (.var "i")) (.binop .mul (.var "x") (.var "i")) .nil)))) [{ classes := ["IndexError"], var := none }] [.nil]) (.var "r")))

/-- `def range_ewi_even_sum(lo, hi, m)` -/
def «range_ewi_even_sum» : MethodDef where
  name := "range_ewi_even_sum"
  params := ["lo", "hi", "m"]
  body := (.seq (.assign "r" .nil) (.seq (.rescue (.assign "r" (.sendBlock (.send (.range (.var "lo") (.var "hi") false) "each_with_index" []) "filter_map" [] ["x", "i"] ["x", "i"] (.seq (.ite (.binop .ge (.var "i") (.var "m")) (.raiseC "IndexError" (.str "IndexError")) .nil) (.ite (.binop .eq (.binop .mod (.var "x") (.int 2)) (.int 0)) (.binop .add (.var "x") (.var "i")) .nil)))) [{ classes := ["IndexError"], var := none }] [.nil]) (.var "r")))

/-- `tests/programs/ewi_filter_map_raise.rb` のプログラム全体。 -/
def program : Program := [
  .defn «ewi_big_prod»,
  .defn «range_ewi_even_sum»,
  .expr (.pOut [(.call "ewi_big_prod" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)]), (.int 5)])]),
  .expr (.pOut [(.call "ewi_big_prod" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)]), (.int 4)])]),
  .expr (.pOut [(.call "ewi_big_prod" [(.arr [(.int 0), (.int 0)]), (.int 5)])]),
  .expr (.pOut [(.call "ewi_big_prod" [(.arr []), (.int 0)])]),
  .expr (.pOut [(.call "ewi_big_prod" [(.arr [(.int 9), (.int 8)]), (.int 0)])]),
  .expr (.pOut [(.call "range_ewi_even_sum" [(.int 1), (.int 6), (.int 10)])]),
  .expr (.pOut [(.call "range_ewi_even_sum" [(.int 1), (.int 6), (.int 3)])]),
  .expr (.pOut [(.call "range_ewi_even_sum" [(.int (-3)), (.int 3), (.int 7)])]),
  .expr (.pOut [(.call "range_ewi_even_sum" [(.int 4), (.int 1), (.int 0)])])]

end SpinelSem.FromRuby.EwiFilterMapRaise

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EwiFilterMapRaise.Code

open SpinelSem

/-- `def ewi_big_prod(xs, m)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `m`）。 -/
def «ewi_big_prod» (call : Callee) : RubyM Value := do
  let _ ← assign "r" .nil
  let _ ← rescueM (do
    assign "r" (← sendBlock call (← dispatch call (← var "xs") "each_with_index" []) "filter_map" [] (blockM ["x", "i"] ["x", "i"] (do
      let _ ← if (← binop .ge (← var "i") (← var "m")).truthy then (do
          raiseCM "IndexError" (← strLit "IndexError")
        ) else (do
          pure .nil
        )
      if (← binop .gt (← var "x") (← var "i")).truthy then
        binop .mul (← var "x") (← var "i")
      else
        pure .nil
    )))
  ) [{ classes := ["IndexError"], var := none }] [
    (do
      pure .nil
    )]
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ewi_big_prod_eq» (call : Callee) : denote call EwiFilterMapRaise.«ewi_big_prod».body = «ewi_big_prod» call := by
  simp only [EwiFilterMapRaise.«ewi_big_prod», «ewi_big_prod», denote_unfold] <;> rfl

/-- `def range_ewi_even_sum(lo, hi, m)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `m`）。 -/
def «range_ewi_even_sum» (call : Callee) : RubyM Value := do
  let _ ← assign "r" .nil
  let _ ← rescueM (do
    assign "r" (← sendBlock call (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each_with_index" []) "filter_map" [] (blockM ["x", "i"] ["x", "i"] (do
      let _ ← if (← binop .ge (← var "i") (← var "m")).truthy then (do
          raiseCM "IndexError" (← strLit "IndexError")
        ) else (do
          pure .nil
        )
      if (← binop .eq (← binop .mod (← var "x") (← lit 2)) (← lit 0)).truthy then
        binop .add (← var "x") (← var "i")
      else
        pure .nil
    )))
  ) [{ classes := ["IndexError"], var := none }] [
    (do
      pure .nil
    )]
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_ewi_even_sum_eq» (call : Callee) : denote call EwiFilterMapRaise.«range_ewi_even_sum».body = «range_ewi_even_sum» call := by
  simp only [EwiFilterMapRaise.«range_ewi_even_sum», «range_ewi_even_sum», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EwiFilterMapRaise.Code
