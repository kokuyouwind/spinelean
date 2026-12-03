-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/chunk_each.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ChunkEach

open SpinelSem

/-- `def run_lengths(xs)` -/
def «run_lengths» : MethodDef where
  name := "run_lengths"
  params := ["xs"]
  body := (.seq (.assign "out" (.arr [])) (.seq (.sendBlock (.send (.var "xs") "%chunk_e" [(.procLit false ["x"] [] (.var "x"))]) "each" [] ["k", "v"] ["k", "v"] (.send (.var "out") "<<" [(.arr [(.var "k"), (.send (.var "v") "size" [])])])) (.var "out")))

/-- `def longest_run(xs, m)` -/
def «longest_run» : MethodDef where
  name := "longest_run"
  params := ["xs", "m"]
  body := (.seq (.assign "best" (.int 0)) (.seq (.sendBlock (.send (.var "xs") "%chunk_e" [(.procLit false ["x"] ["m"] (.binop .mod (.var "x") (.cvar "m")))]) "each" [] ["_k", "v"] ["_k", "v"] (.ite (.binop .gt (.send (.var "v") "size" []) (.var "best")) (.assign "best" (.send (.var "v") "size" [])) .nil)) (.var "best")))

/-- `def count_runs(xs)` -/
def «count_runs» : MethodDef where
  name := "count_runs"
  params := ["xs"]
  body := (.seq (.assign "n" (.int 0)) (.seq (.sendBlock (.send (.var "xs") "%chunk_e" [(.procLit false ["x"] [] (.send (.var "x") "even?" []))]) "each" [] ["_k", "_v"] ["_k", "_v"] (.assign "n" (.binop .add (.var "n") (.int 1)))) (.var "n")))

/-- `tests/programs/chunk_each.rb` のプログラム全体。 -/
def program : Program := [
  .defn «run_lengths»,
  .defn «longest_run»,
  .defn «count_runs»,
  .expr (.pOut [(.call "run_lengths" [(.arr [(.int 1), (.int 1), (.int 2), (.int 3), (.int 3), (.int 3), (.int 1)])])]),
  .expr (.pOut [(.call "run_lengths" [(.arr [])])]),
  .expr (.pOut [(.call "longest_run" [(.arr [(.int 3), (.int 6), (.int 1), (.int 4), (.int 7), (.int 2), (.int 5)]), (.int 3)])]),
  .expr (.pOut [(.call "count_runs" [(.arr [(.int 2), (.int 4), (.int 1), (.int 3), (.int 6)])])]),
  .expr (.assign "e" (.send (.arr [(.int 1), (.int 2), (.int 4), (.int 5), (.int 7)]) "%chunk_while_e" [(.procLit false ["a", "b"] [] (.binop .eq (.var "b") (.binop .add (.var "a") (.int 1))))])),
  .expr (.sendBlock (.var "e") "each" [] ["r"] ["r"] (.puts [(.send (.var "r") "join" [(.str "-")])])),
  .expr (.pOut [(.sendBlock (.var "e") "map" [] ["r"] ["r"] (.send (.var "r") "size" []))]),
  .expr (.pOut [(.sendBlock (.send (.arr [(.int 1), (.int 3), (.int 4), (.int 8), (.int 9)]) "%slice_when_e" [(.procLit false ["a", "b"] [] (.binop .gt (.var "b") (.binop .add (.var "a") (.int 1))))]) "map" [] ["r"] ["r"] (.send (.var "r") "sum" []))]),
  .expr (.pOut [(.sendBlock (.send (.range (.int 1) (.int 6) false) "%chunk_e" [(.procLit false ["x"] [] (.binop .div (.var "x") (.int 3)))]) "map" [] ["k", "v"] ["k", "v"] (.arr [(.var "k"), (.var "v")]))]),
  .expr (.assign "words" (.arr [(.str "apple"), (.str "avocado"), (.str "banana"), (.str "cherry"), (.str "cranberry")])),
  .expr (.assign "by_letter" (.send (.var "words") "%chunk_e" [(.procLit false ["w"] [] (.send (.var "w") "[]" [(.int 0)]))])),
  .expr (.pOut [(.sendBlock (.var "by_letter") "map" [] ["c", "ws"] ["c", "ws"] (.interp [(.var "c"), (.str ":"), (.send (.var "ws") "size" [])]))]),
  .expr (.pOut [(.send (.send (.var "by_letter") "to_a" []) "length" [])]),
  .expr (.pOut [(.sendBlock (.send (.send (.arr [(.int 1), (.int 2), (.int 3)]) "%chunk_e" [(.procLit false ["x"] [] (.binop .gt (.var "x") (.int 1)))]) "each_with_index" []) "map" [] ["%d0", "i"] ["k", "v", "i", "%d0"] (.seq (.masgn [(.var "k"), (.var "v")] [(.var "%d0")]) (.arr [(.var "i"), (.var "k"), (.send (.var "v") "size" [])])))])]

end SpinelSem.FromRuby.ChunkEach

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ChunkEach.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def run_lengths(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «run_lengths» (call : Callee) : RubyM Value := do
  let _ ← assign "out" (← arrLit [])
  let _ ← sendBlock call (← dispatch call (← var "xs") "%chunk_e" [← procM false ["x"] [] (.var "x")]) "each" [] (blockM ["k", "v"] ["k", "v"] (do
    dispatch call (← var "out") "<<" [← arrLit [← var "k", ← dispatch call (← var "v") "size" []]]
  ))
  var "out"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «run_lengths_eq» (call : Callee) : denote call ChunkEach.«run_lengths».body = «run_lengths» call := by
  simp only [ChunkEach.«run_lengths», «run_lengths», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def longest_run(xs, m)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `m`）。 -/
def «longest_run» (call : Callee) : RubyM Value := do
  let _ ← assign "best" (← lit 0)
  let _ ← sendBlock call (← dispatch call (← var "xs") "%chunk_e" [← procM false ["x"] ["m"] (.binop .mod (.var "x") (.cvar "m"))]) "each" [] (blockM ["_k", "v"] ["_k", "v"] (do
    if (← binop .gt (← dispatch call (← var "v") "size" []) (← var "best")).truthy then
      assign "best" (← dispatch call (← var "v") "size" [])
    else
      pure .nil
  ))
  var "best"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «longest_run_eq» (call : Callee) : denote call ChunkEach.«longest_run».body = «longest_run» call := by
  simp only [ChunkEach.«longest_run», «longest_run», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def count_runs(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «count_runs» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← lit 0)
  let _ ← sendBlock call (← dispatch call (← var "xs") "%chunk_e" [← procM false ["x"] [] (.send (.var "x") "even?" [])]) "each" [] (blockM ["_k", "_v"] ["_k", "_v"] (do
    assign "n" (← binop .add (← var "n") (← lit 1))
  ))
  var "n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «count_runs_eq» (call : Callee) : denote call ChunkEach.«count_runs».body = «count_runs» call := by
  simp only [ChunkEach.«count_runs», «count_runs», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.ChunkEach.Code
