-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/array_cons_grow.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArrayConsGrow

open SpinelSem

/-- `def repeat_cons(xs, k, m)` -/
def «repeat_cons» : MethodDef where
  name := "repeat_cons"
  params := ["xs", "k", "m"]
  body := (.seq (.sendBlock (.var "xs") "each_cons" [(.var "k")] ["w"] ["w"] (.ite (.binop .lt (.send (.var "xs") "size" []) (.var "m")) (.send (.var "xs") "<<" [(.send (.var "w") "[]" [(.int 0)])]) .nil)) (.var "xs"))

/-- `tests/programs/array_cons_grow.rb` のプログラム全体。 -/
def program : Program := [
  .defn «repeat_cons»,
  .expr (.pOut [(.call "repeat_cons" [(.arr [(.int 1), (.int 2), (.int 3)]), (.int 2), (.int 7)]), (.call "repeat_cons" [(.arr [(.int 1), (.int 2), (.int 3)]), (.int 3), (.int 8)]), (.call "repeat_cons" [(.arr [(.int 5)]), (.int 1), (.int 4)])]),
  .expr (.pOut [(.call "repeat_cons" [(.arr [(.int 1), (.int 2)]), (.int 3), (.int 5)]), (.call "repeat_cons" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4)]), (.int 2), (.int 3)]), (.call "repeat_cons" [(.arr []), (.int 1), (.int 2)])]),
  .expr (.pOut [(.call "repeat_cons" [(.arr [(.sym "a"), (.sym "b")]), (.int 2), (.int 5)])]),
  .expr (.assign "c" (.arr [])),
  .expr (.assign "d" (.arr [(.int 1), (.int 2)])),
  .expr (.sendBlock (.var "d") "each_cons" [(.int 2)] ["w"] ["w"] (.seq (.send (.var "c") "<<" [(.var "w")]) (.ite (.binop .lt (.send (.var "d") "size" []) (.int 5)) (.send (.var "d") "<<" [(.send (.var "w") "sum" [])]) .nil))),
  .expr (.pOut [(.var "c"), (.var "d")])]

end SpinelSem.FromRuby.ArrayConsGrow

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArrayConsGrow.Code

open SpinelSem

/-- `def repeat_cons(xs, k, m)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `k`, `m`）。 -/
def «repeat_cons» (call : Callee) : RubyM Value := do
  let _ ← sendBlock call (← var "xs") "each_cons" [← var "k"] (blockM ["w"] ["w"] (do
    if (← binop .lt (← dispatch call (← var "xs") "size" []) (← var "m")).truthy then
      dispatch call (← var "xs") "<<" [← dispatch call (← var "w") "[]" [← lit 0]]
    else
      pure .nil
  ))
  var "xs"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «repeat_cons_eq» (call : Callee) : denote call ArrayConsGrow.«repeat_cons».body = «repeat_cons» call := by
  simp only [ArrayConsGrow.«repeat_cons», «repeat_cons», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ArrayConsGrow.Code
