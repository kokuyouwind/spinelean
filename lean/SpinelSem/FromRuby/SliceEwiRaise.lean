-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/slice_ewi_raise.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.SliceEwiRaise

open SpinelSem

/-- `def slice_ewi_raise(n, k, m)` -/
def «slice_ewi_raise» : MethodDef where
  name := "slice_ewi_raise"
  params := ["n", "k", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.rescue (.sendBlock (.send (.send (.var "n") "times" []) "each_slice" [(.var "k")]) "each_with_index" [] ["s", "i"] ["s", "i"] (.seq (.ite (.binop .ge (.var "i") (.var "m")) (.raiseC "IndexError" (.str "IndexError")) .nil) (.assign "t" (.binop .add (.var "t") (.send (.var "s") "length" []))))) [{ classes := ["IndexError"], var := none }] [.nil]) (.var "t")))

/-- `tests/programs/slice_ewi_raise.rb` のプログラム全体。 -/
def program : Program := [
  .defn «slice_ewi_raise»,
  .expr (.pOut [(.call "slice_ewi_raise" [(.int 7), (.int 2), (.int 2)]), (.call "slice_ewi_raise" [(.int 7), (.int 3), (.int 10)]), (.call "slice_ewi_raise" [(.int 0), (.int 2), (.int 1)]), (.call "slice_ewi_raise" [(.int 5), (.int 2), (.int 0)])])]

end SpinelSem.FromRuby.SliceEwiRaise

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.SliceEwiRaise.Code

open SpinelSem

/-- `def slice_ewi_raise(n, k, m)` を翻訳した Lean のコード（引数はローカル変数 `n`, `k`, `m`）。 -/
def «slice_ewi_raise» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← rescueM (do
    sendBlock call (← dispatch call (← dispatch call (← var "n") "times" []) "each_slice" [← var "k"]) "each_with_index" [] (blockM ["s", "i"] ["s", "i"] (do
      let _ ← if (← binop .ge (← var "i") (← var "m")).truthy then (do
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
theorem «slice_ewi_raise_eq» (call : Callee) : denote call SliceEwiRaise.«slice_ewi_raise».body = «slice_ewi_raise» call := by
  simp only [SliceEwiRaise.«slice_ewi_raise», «slice_ewi_raise», denote_unfold] <;> rfl

end SpinelSem.FromRuby.SliceEwiRaise.Code
