-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/truthy_proc.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.TruthyProc

open SpinelSem

/-- `def count_same_runs(xs)` -/
def «count_same_runs» : MethodDef where
  name := "count_same_runs"
  params := ["xs"]
  body := (.seq (.assign "n" (.int 0)) (.seq (.sendBlock (.send (.var "xs") "%chunk_while_e" [(.procLit false ["a", "b"] [] (.andOp (.binop .eq (.var "a") (.var "b")) (.var "a")))]) "each" [] ["_r"] ["_r"] (.assign "n" (.binop .add (.var "n") (.int 1)))) (.var "n")))

/-- `def count_desc_cuts(xs)` -/
def «count_desc_cuts» : MethodDef where
  name := "count_desc_cuts"
  params := ["xs"]
  body := (.seq (.assign "n" (.int 0)) (.seq (.sendBlock (.send (.var "xs") "%slice_when_e" [(.procLit false ["a", "b"] [] (.ite (.binop .lt (.var "b") (.var "a")) (.var "b") .nil))]) "each" [] ["_r"] ["_r"] (.assign "n" (.binop .add (.var "n") (.int 1)))) (.var "n")))

/-- `tests/programs/truthy_proc.rb` のプログラム全体。 -/
def program : Program := [
  .defn «count_same_runs»,
  .defn «count_desc_cuts»,
  .expr (.pOut [(.call "count_same_runs" [(.arr [(.int 0), (.int 0), (.int 1), (.int 1), (.int 1), (.int 2)])])]),
  .expr (.pOut [(.call "count_same_runs" [(.arr [])])]),
  .expr (.pOut [(.call "count_desc_cuts" [(.arr [(.int 5), (.int 1), (.int 2), (.int 9), (.int 3), (.int 0), (.int 4)])])]),
  .expr (.pOut [(.call "count_desc_cuts" [(.arr [(.int 3)])])]),
  .expr (.pOut [(.sendBlock (.arr [(.int 0), (.int 0), (.int 5), (.int 5), (.int 0)]) "%chunk_while" [] ["a", "b"] ["a", "b"] (.andOp (.binop .eq (.var "a") (.var "b")) (.var "a")))]),
  .expr (.pOut [(.sendBlock (.send (.arr [(.int 3), (.int 1), (.int 2), (.int 0)]) "%slice_when_e" [(.procLit false ["a", "b"] [] (.ite (.binop .lt (.var "b") (.var "a")) (.var "b") .nil))]) "map" [] ["r"] ["r"] (.send (.var "r") "size" []))]),
  .expr (.pOut [(.sendBlock (.arr [(.int 1), (.int 2), (.int 3)]) "%chunk_while" [] ["a", "b"] ["a", "b"] .nil)])]

end SpinelSem.FromRuby.TruthyProc

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.TruthyProc.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def count_same_runs(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «count_same_runs» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← lit 0)
  let _ ← sendBlock call (← dispatch call (← var "xs") "%chunk_while_e" [← procM false ["a", "b"] [] (.andOp (.binop .eq (.var "a") (.var "b")) (.var "a"))]) "each" [] (blockM ["_r"] ["_r"] (do
    assign "n" (← binop .add (← var "n") (← lit 1))
  ))
  var "n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «count_same_runs_eq» (call : Callee) : denote call TruthyProc.«count_same_runs».body = «count_same_runs» call := by
  simp only [TruthyProc.«count_same_runs», «count_same_runs», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def count_desc_cuts(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «count_desc_cuts» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← lit 0)
  let _ ← sendBlock call (← dispatch call (← var "xs") "%slice_when_e" [← procM false ["a", "b"] [] (.ite (.binop .lt (.var "b") (.var "a")) (.var "b") .nil)]) "each" [] (blockM ["_r"] ["_r"] (do
    assign "n" (← binop .add (← var "n") (← lit 1))
  ))
  var "n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «count_desc_cuts_eq» (call : Callee) : denote call TruthyProc.«count_desc_cuts».body = «count_desc_cuts» call := by
  simp only [TruthyProc.«count_desc_cuts», «count_desc_cuts», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.TruthyProc.Code
