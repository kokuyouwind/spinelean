-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/ewi_each_stops.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EwiEachStops

open SpinelSem

/-- `def ewi_upto(xs, m)` -/
def «ewi_upto» : MethodDef where
  name := "ewi_upto"
  params := ["xs", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.rescue (.sendBlock (.send (.var "xs") "each_with_index" []) "each" [] ["x", "i"] ["x", "i"] (.seq (.ite (.binop .ge (.var "i") (.var "m")) (.raiseC "IndexError" (.str "IndexError")) .nil) (.assign "t" (.binop .add (.var "t") (.binop .mul (.var "x") (.var "i")))))) [{ classes := ["IndexError"], var := none }] [.nil]) (.var "t")))

/-- `def range_ewi_upto(lo, hi, m)` -/
def «range_ewi_upto» : MethodDef where
  name := "range_ewi_upto"
  params := ["lo", "hi", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.rescue (.sendBlock (.send (.range (.var "lo") (.var "hi") false) "each_with_index" []) "each" [] ["x", "i"] ["x", "i"] (.seq (.ite (.binop .ge (.var "i") (.var "m")) (.raiseC "IndexError" (.str "IndexError")) .nil) (.assign "t" (.binop .add (.var "t") (.binop .mul (.var "x") (.var "i")))))) [{ classes := ["IndexError"], var := none }] [.nil]) (.var "t")))

/-- `tests/programs/ewi_each_stops.rb` のプログラム全体。 -/
def program : Program := [
  .defn «ewi_upto»,
  .defn «range_ewi_upto»,
  .expr (.pOut [(.call "ewi_upto" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)]), (.int 4)])]),
  .expr (.pOut [(.call "ewi_upto" [(.arr [(.int 2), (.int 7)]), (.int 5)])]),
  .expr (.pOut [(.call "ewi_upto" [(.arr []), (.int 1)])]),
  .expr (.pOut [(.call "ewi_upto" [(.arr [(.int 9), (.int 8)]), (.int 0)])]),
  .expr (.pOut [(.call "range_ewi_upto" [(.int 1), (.int 5), (.int 10)])]),
  .expr (.pOut [(.call "range_ewi_upto" [(.int 1), (.int 5), (.int 3)])]),
  .expr (.pOut [(.call "range_ewi_upto" [(.int (-2)), (.int 3), (.int 0)])]),
  .expr (.pOut [(.call "range_ewi_upto" [(.int 4), (.int 1), (.int 2)])])]

end SpinelSem.FromRuby.EwiEachStops

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EwiEachStops.Code

open SpinelSem

/-- `def ewi_upto(xs, m)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `m`）。 -/
def «ewi_upto» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← rescueM (do
    sendBlock call (← dispatch call (← var "xs") "each_with_index" []) "each" [] (blockM ["x", "i"] ["x", "i"] (do
      let _ ← if (← binop .ge (← var "i") (← var "m")).truthy then (do
          raiseCM "IndexError" (← strLit "IndexError")
        ) else (do
          pure .nil
        )
      assign "t" (← binop .add (← var "t") (← binop .mul (← var "x") (← var "i")))
    ))
  ) [{ classes := ["IndexError"], var := none }] [
    (do
      pure .nil
    )]
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ewi_upto_eq» (call : Callee) : denote call EwiEachStops.«ewi_upto».body = «ewi_upto» call := by
  simp only [EwiEachStops.«ewi_upto», «ewi_upto», denote_unfold] <;> rfl

/-- `def range_ewi_upto(lo, hi, m)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `m`）。 -/
def «range_ewi_upto» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← rescueM (do
    sendBlock call (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each_with_index" []) "each" [] (blockM ["x", "i"] ["x", "i"] (do
      let _ ← if (← binop .ge (← var "i") (← var "m")).truthy then (do
          raiseCM "IndexError" (← strLit "IndexError")
        ) else (do
          pure .nil
        )
      assign "t" (← binop .add (← var "t") (← binop .mul (← var "x") (← var "i")))
    ))
  ) [{ classes := ["IndexError"], var := none }] [
    (do
      pure .nil
    )]
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_ewi_upto_eq» (call : Callee) : denote call EwiEachStops.«range_ewi_upto».body = «range_ewi_upto» call := by
  simp only [EwiEachStops.«range_ewi_upto», «range_ewi_upto», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EwiEachStops.Code
