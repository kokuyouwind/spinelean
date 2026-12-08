-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/arr_slice_enumr.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArrSliceEnumr

open SpinelSem

/-- `def arr_slice_wi_rev(xs, k, m)` -/
def «arr_slice_wi_rev» : MethodDef where
  name := "arr_slice_wi_rev"
  params := ["xs", "k", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.rescue (.sendBlock (.send (.send (.var "xs") "each_slice" [(.var "k")]) "with_index" [(.int 1)]) "reverse_each" [] ["s", "i"] ["s", "i"] (.seq (.ite (.binop .lt (.var "i") (.var "m")) (.raiseC "IndexError" (.str "IndexError")) .nil) (.assign "t" (.binop .add (.var "t") (.send (.var "s") "length" []))))) [{ classes := ["IndexError"], var := none }] [.nil]) (.var "t")))

/-- `tests/programs/arr_slice_enumr.rb` のプログラム全体。 -/
def program : Program := [
  .defn «arr_slice_wi_rev»,
  .expr (.pOut [(.call "arr_slice_wi_rev" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5), (.int 9), (.int 2)]), (.int 2), (.int 3)]), (.call "arr_slice_wi_rev" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5), (.int 9), (.int 2)]), (.int 3), (.int 0)]), (.call "arr_slice_wi_rev" [(.arr []), (.int 2), (.int 1)])]),
  .expr (.pOut [(.call "arr_slice_wi_rev" [(.arr [(.int 2), (.int 7), (.int 1), (.int 8), (.int 2)]), (.int 2), (.int 9)]), (.call "arr_slice_wi_rev" [(.arr [(.int 2), (.int 7), (.int 1), (.int 8), (.int 2), (.int 8)]), (.int 2), (.int 2)])])]

end SpinelSem.FromRuby.ArrSliceEnumr

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArrSliceEnumr.Code

open SpinelSem

/-- `def arr_slice_wi_rev(xs, k, m)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `k`, `m`）。 -/
def «arr_slice_wi_rev» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← rescueM (do
    sendBlock call (← dispatch call (← dispatch call (← var "xs") "each_slice" [← var "k"]) "with_index" [← lit 1]) "reverse_each" [] (blockM ["s", "i"] ["s", "i"] (do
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
theorem «arr_slice_wi_rev_eq» (call : Callee) : denote call ArrSliceEnumr.«arr_slice_wi_rev».body = «arr_slice_wi_rev» call := by
  simp only [ArrSliceEnumr.«arr_slice_wi_rev», «arr_slice_wi_rev», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ArrSliceEnumr.Code
