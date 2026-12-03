-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/loop_result.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.LoopResult

open SpinelSem

/-- `def drain(xs)` -/
def «drain» : MethodDef where
  name := "drain"
  params := ["xs"]
  body := (.seq (.assign "e" (.send (.var "xs") "each" [])) (.callBlock "%loop_v" [] [] [] (.send (.var "e") "next" [])))

/-- `tests/programs/loop_result.rb` のプログラム全体。 -/
def program : Program := [
  .defn «drain»,
  .expr (.assign "ys" (.arr [(.int 3), (.int 1), (.int 4)])),
  .expr (.assign "zs" (.call "drain" [(.var "ys")])),
  .expr (.send (.var "zs") "<<" [(.int 5)]),
  .expr (.pOut [(.var "ys")]),
  .expr (.pOut [(.call "drain" [(.arr [])])]),
  .expr (.pOut [(.call "drain" [(.arr [(.str "a"), (.str "b")])])])]

end SpinelSem.FromRuby.LoopResult

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.LoopResult.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def drain(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «drain» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← var "xs") "each" [])
  callBlockM call "%loop_v" [] (blockM [] [] (do
    dispatch call (← var "e") "next" []
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «drain_eq» (call : Callee) : denote call LoopResult.«drain».body = «drain» call := by
  simp only [LoopResult.«drain», «drain», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.LoopResult.Code
