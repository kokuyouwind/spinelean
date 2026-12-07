-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/for_loop.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ForLoop

open SpinelSem

/-- `def range_sum_for(a, b)` -/
def «range_sum_for» : MethodDef where
  name := "range_sum_for"
  params := ["a", "b"]
  body := (.seq (.assign "s" (.int 0)) (.seq (.sendBlock (.range (.var "a") (.var "b") false) "each" [] ["%for"] ["%for"] (.seq (.assign "i" (.var "%for")) (.assign "s" (.binop .add (.var "s") (.var "i"))))) (.var "s")))

/-- `tests/programs/for_loop.rb` のプログラム全体。 -/
def program : Program := [
  .defn «range_sum_for»,
  .expr (.pOut [(.call "range_sum_for" [(.int 1), (.int 100)])]),
  .expr (.pOut [(.call "range_sum_for" [(.int 3), (.int 2)])]),
  .expr (.sendBlock (.arr [(.int 10), (.int 20), (.int 30)]) "each" [] ["%for"] ["%for"] (.seq (.assign "x" (.var "%for")) (.seq (.assign "last" (.var "x")) (.seq (.ite (.binop .eq (.var "x") (.int 20)) (.next .nil) .nil) (.puts [(.var "x")]))))),
  .expr (.pOut [(.var "x")]),
  .expr (.pOut [(.var "last")]),
  .expr (.sendBlock (.arr [(.arr [(.int 1), (.int 2)]), (.arr [(.int 3), (.int 4)])]) "each" [] ["%for0", "%for1"] ["%for0", "%for1"] (.seq (.assign "a" (.var "%for0")) (.seq (.assign "b" (.var "%for1")) (.puts [(.binop .add (.var "a") (.var "b"))])))),
  .expr (.pOut [(.arr [(.var "a"), (.var "b")])]),
  .expr (.assign "h" (.hash [.nil, (.str "k"), (.int 1), (.str "m"), (.int 2)])),
  .expr (.sendBlock (.var "h") "each" [] ["%for0", "%for1"] ["%for0", "%for1"] (.seq (.assign "k" (.var "%for0")) (.seq (.assign "v" (.var "%for1")) (.puts [(.interp [(.var "k"), (.str "="), (.var "v")])])))),
  .expr (.assign "r" (.sendBlock (.arr [(.int 1), (.int 2), (.int 3)]) "each" [] ["%for"] ["%for"] (.seq (.assign "y" (.var "%for")) (.ite (.binop .eq (.var "y") (.int 2)) (.brk (.binop .mul (.var "y") (.int 100))) .nil)))),
  .expr (.pOut [(.var "r")]),
  .expr (.assign "e" (.arr [])),
  .expr (.pOut [(.sendBlock (.var "e") "each" [] ["%for"] ["%for"] (.seq (.assign "z" (.var "%for")) .nil))]),
  .expr (.pOut [(.var "z")]),
  .expr (.assign "q" (.sendBlock (.arr [(.int 5), (.int 6)]) "each" [] ["%for"] ["%for"] (.seq (.assign "w" (.var "%for")) .nil))),
  .expr (.pOut [(.var "q")]),
  .expr (.sendBlock (.range (.int 1) (.int 3) false) "each" [] ["%for"] ["%for"] (.seq (.assign "t" (.var "%for")) (.sendBlock (.range (.int 1) (.var "t") false) "each" [] ["%for"] ["%for"] (.seq (.assign "u" (.var "%for")) (.printOut [(.var "u")]))))),
  .expr (.puts []),
  .expr (.pOut [(.arr [(.var "t"), (.var "u")])])]

end SpinelSem.FromRuby.ForLoop

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ForLoop.Code

open SpinelSem

/-- `def range_sum_for(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «range_sum_for» (call : Callee) : RubyM Value := do
  let _ ← assign "s" (← lit 0)
  let _ ← sendBlock call (← rangeM false (← var "a") (← var "b")) "each" [] (blockM ["%for"] ["%for"] (do
    let _ ← assign "i" (← var "%for")
    assign "s" (← binop .add (← var "s") (← var "i"))
  ))
  var "s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_sum_for_eq» (call : Callee) : denote call ForLoop.«range_sum_for».body = «range_sum_for» call := by
  simp only [ForLoop.«range_sum_for», «range_sum_for», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ForLoop.Code
