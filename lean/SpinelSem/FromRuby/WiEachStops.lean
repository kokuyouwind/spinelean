-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/wi_each_stops.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.WiEachStops

open SpinelSem

/-- `def wsum_upto(lo, hi, m)` -/
def «wsum_upto» : MethodDef where
  name := "wsum_upto"
  params := ["lo", "hi", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.rescue (.sendBlock (.send (.send (.range (.var "lo") (.var "hi") false) "each" []) "with_index" [(.int 1)]) "each" [] ["x", "i"] ["x", "i"] (.seq (.ite (.binop .gt (.var "i") (.var "m")) (.raiseC "IndexError" (.str "IndexError")) .nil) (.assign "t" (.binop .add (.var "t") (.binop .mul (.var "x") (.var "i")))))) [{ classes := ["IndexError"], var := none }] [.nil]) (.var "t")))

/-- `def arr_wsum_upto(xs, m)` -/
def «arr_wsum_upto» : MethodDef where
  name := "arr_wsum_upto"
  params := ["xs", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.rescue (.sendBlock (.send (.send (.var "xs") "each" []) "with_index" [(.int 1)]) "each" [] ["x", "i"] ["x", "i"] (.seq (.ite (.binop .gt (.var "i") (.var "m")) (.raiseC "IndexError" (.str "IndexError")) .nil) (.assign "t" (.binop .add (.var "t") (.binop .mul (.var "x") (.var "i")))))) [{ classes := ["IndexError"], var := none }] [.nil]) (.var "t")))

/-- `tests/programs/wi_each_stops.rb` のプログラム全体。 -/
def program : Program := [
  .defn «wsum_upto»,
  .defn «arr_wsum_upto»,
  .expr (.pOut [(.call "wsum_upto" [(.int 1), (.int 5), (.int 10)])]),
  .expr (.pOut [(.call "wsum_upto" [(.int 1), (.int 5), (.int 3)])]),
  .expr (.pOut [(.call "wsum_upto" [(.int (-2)), (.int 3), (.int 0)])]),
  .expr (.pOut [(.call "wsum_upto" [(.int 4), (.int 1), (.int 2)])]),
  .expr (.pOut [(.call "arr_wsum_upto" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)]), (.int 4)])]),
  .expr (.pOut [(.call "arr_wsum_upto" [(.arr [(.int 2), (.int 7)]), (.int 5)])]),
  .expr (.pOut [(.call "arr_wsum_upto" [(.arr []), (.int 1)])])]

end SpinelSem.FromRuby.WiEachStops

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.WiEachStops.Code

open SpinelSem

/-- `def wsum_upto(lo, hi, m)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `m`）。 -/
def «wsum_upto» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← rescueM (do
    sendBlock call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each" []) "with_index" [← lit 1]) "each" [] (blockM ["x", "i"] ["x", "i"] (do
      let _ ← if (← binop .gt (← var "i") (← var "m")).truthy then (do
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
theorem «wsum_upto_eq» (call : Callee) : denote call WiEachStops.«wsum_upto».body = «wsum_upto» call := by
  simp only [WiEachStops.«wsum_upto», «wsum_upto», denote_unfold] <;> rfl

/-- `def arr_wsum_upto(xs, m)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `m`）。 -/
def «arr_wsum_upto» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← rescueM (do
    sendBlock call (← dispatch call (← dispatch call (← var "xs") "each" []) "with_index" [← lit 1]) "each" [] (blockM ["x", "i"] ["x", "i"] (do
      let _ ← if (← binop .gt (← var "i") (← var "m")).truthy then (do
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
theorem «arr_wsum_upto_eq» (call : Callee) : denote call WiEachStops.«arr_wsum_upto».body = «arr_wsum_upto» call := by
  simp only [WiEachStops.«arr_wsum_upto», «arr_wsum_upto», denote_unfold] <;> rfl

end SpinelSem.FromRuby.WiEachStops.Code
