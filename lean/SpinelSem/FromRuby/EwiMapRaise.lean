-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/ewi_map_raise.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EwiMapRaise

open SpinelSem

/-- `def ewi_prefix(xs, m)` -/
def «ewi_prefix» : MethodDef where
  name := "ewi_prefix"
  params := ["xs", "m"]
  body := (.seq (.assign "r" .nil) (.seq (.assign "t" (.int 0)) (.seq (.rescue (.assign "r" (.sendBlock (.send (.var "xs") "each_with_index" []) "map" [] ["x", "i"] ["x", "i"] (.seq (.ite (.binop .ge (.var "i") (.var "m")) (.raiseC "IndexError" (.str "IndexError")) .nil) (.assign "t" (.binop .add (.var "t") (.binop .mul (.var "x") (.var "i"))))))) [{ classes := ["IndexError"], var := none }] [.nil]) (.var "r"))))

/-- `def range_ewi_prefix(lo, hi, m)` -/
def «range_ewi_prefix» : MethodDef where
  name := "range_ewi_prefix"
  params := ["lo", "hi", "m"]
  body := (.seq (.assign "r" .nil) (.seq (.assign "t" (.int 0)) (.seq (.rescue (.assign "r" (.sendBlock (.send (.range (.var "lo") (.var "hi") false) "each_with_index" []) "map" [] ["x", "i"] ["x", "i"] (.seq (.ite (.binop .ge (.var "i") (.var "m")) (.raiseC "IndexError" (.str "IndexError")) .nil) (.assign "t" (.binop .add (.var "t") (.binop .mul (.var "x") (.var "i"))))))) [{ classes := ["IndexError"], var := none }] [.nil]) (.var "r"))))

/-- `tests/programs/ewi_map_raise.rb` のプログラム全体。 -/
def program : Program := [
  .defn «ewi_prefix»,
  .defn «range_ewi_prefix»,
  .expr (.pOut [(.call "ewi_prefix" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)]), (.int 5)])]),
  .expr (.pOut [(.call "ewi_prefix" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)]), (.int 4)])]),
  .expr (.pOut [(.call "ewi_prefix" [(.arr [(.int 2), (.int 7)]), (.int 5)])]),
  .expr (.pOut [(.call "ewi_prefix" [(.arr []), (.int 0)])]),
  .expr (.pOut [(.call "ewi_prefix" [(.arr [(.int 9), (.int 8)]), (.int 0)])]),
  .expr (.pOut [(.call "range_ewi_prefix" [(.int 1), (.int 5), (.int 10)])]),
  .expr (.pOut [(.call "range_ewi_prefix" [(.int 1), (.int 5), (.int 3)])]),
  .expr (.pOut [(.call "range_ewi_prefix" [(.int (-2)), (.int 3), (.int 6)])]),
  .expr (.pOut [(.call "range_ewi_prefix" [(.int 4), (.int 1), (.int 0)])])]

end SpinelSem.FromRuby.EwiMapRaise

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EwiMapRaise.Code

open SpinelSem

/-- `def ewi_prefix(xs, m)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `m`）。 -/
def «ewi_prefix» (call : Callee) : RubyM Value := do
  let _ ← assign "r" .nil
  let _ ← assign "t" (← lit 0)
  let _ ← rescueM (do
    assign "r" (← sendBlock call (← dispatch call (← var "xs") "each_with_index" []) "map" [] (blockM ["x", "i"] ["x", "i"] (do
      let _ ← if (← binop .ge (← var "i") (← var "m")).truthy then (do
          raiseCM "IndexError" (← strLit "IndexError")
        ) else (do
          pure .nil
        )
      assign "t" (← binop .add (← var "t") (← binop .mul (← var "x") (← var "i")))
    )))
  ) [{ classes := ["IndexError"], var := none }] [
    (do
      pure .nil
    )]
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ewi_prefix_eq» (call : Callee) : denote call EwiMapRaise.«ewi_prefix».body = «ewi_prefix» call := by
  simp only [EwiMapRaise.«ewi_prefix», «ewi_prefix», denote_unfold] <;> rfl

/-- `def range_ewi_prefix(lo, hi, m)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `m`）。 -/
def «range_ewi_prefix» (call : Callee) : RubyM Value := do
  let _ ← assign "r" .nil
  let _ ← assign "t" (← lit 0)
  let _ ← rescueM (do
    assign "r" (← sendBlock call (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each_with_index" []) "map" [] (blockM ["x", "i"] ["x", "i"] (do
      let _ ← if (← binop .ge (← var "i") (← var "m")).truthy then (do
          raiseCM "IndexError" (← strLit "IndexError")
        ) else (do
          pure .nil
        )
      assign "t" (← binop .add (← var "t") (← binop .mul (← var "x") (← var "i")))
    )))
  ) [{ classes := ["IndexError"], var := none }] [
    (do
      pure .nil
    )]
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_ewi_prefix_eq» (call : Callee) : denote call EwiMapRaise.«range_ewi_prefix».body = «range_ewi_prefix» call := by
  simp only [EwiMapRaise.«range_ewi_prefix», «range_ewi_prefix», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EwiMapRaise.Code
