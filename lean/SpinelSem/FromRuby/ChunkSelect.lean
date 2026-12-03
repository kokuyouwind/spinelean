-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/chunk_select.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ChunkSelect

open SpinelSem

/-- `def long_runs(xs)` -/
def «long_runs» : MethodDef where
  name := "long_runs"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%chunk_e" [(.procLit false ["x"] [] (.send (.var "x") "even?" []))]) "select" [] ["_k", "v"] ["_k", "v"] (.binop .ge (.send (.var "v") "size" []) (.int 2)))

/-- `def odd_runs(xs)` -/
def «odd_runs» : MethodDef where
  name := "odd_runs"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%chunk_e" [(.procLit false ["x"] [] (.send (.var "x") "even?" []))]) "reject" [] ["k", "_v"] ["k", "_v"] (.var "k"))

/-- `def runs_of(xs)` -/
def «runs_of» : MethodDef where
  name := "runs_of"
  params := ["xs"]
  body := (.seq (.assign "e" (.send (.var "xs") "%chunk_e" [(.procLit false ["x"] [] (.send (.var "x") "even?" []))])) (.send (.var "e") "to_a" []))

/-- `tests/programs/chunk_select.rb` のプログラム全体。 -/
def program : Program := [
  .defn «long_runs»,
  .defn «odd_runs»,
  .defn «runs_of»,
  .expr (.pOut [(.call "long_runs" [(.arr [(.int 2), (.int 4), (.int 1), (.int 3), (.int 5), (.int 6)])])]),
  .expr (.pOut [(.call "long_runs" [(.arr [])])]),
  .expr (.pOut [(.call "odd_runs" [(.arr [(.int 2), (.int 4), (.int 1), (.int 3), (.int 5), (.int 6)])])]),
  .expr (.pOut [(.call "runs_of" [(.arr [(.int 1), (.int 1), (.int 2), (.int 3)])])]),
  .expr (.pOut [(.send (.call "runs_of" [(.arr [(.int 7), (.int 9), (.int 8)])]) "size" [])])]

end SpinelSem.FromRuby.ChunkSelect

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ChunkSelect.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def long_runs(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «long_runs» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%chunk_e" [← procM false ["x"] [] (.send (.var "x") "even?" [])]) "select" [] (blockM ["_k", "v"] ["_k", "v"] (do
    binop .ge (← dispatch call (← var "v") "size" []) (← lit 2)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «long_runs_eq» (call : Callee) : denote call ChunkSelect.«long_runs».body = «long_runs» call := by
  simp only [ChunkSelect.«long_runs», «long_runs», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def odd_runs(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «odd_runs» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%chunk_e" [← procM false ["x"] [] (.send (.var "x") "even?" [])]) "reject" [] (blockM ["k", "_v"] ["k", "_v"] (do
    var "k"
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «odd_runs_eq» (call : Callee) : denote call ChunkSelect.«odd_runs».body = «odd_runs» call := by
  simp only [ChunkSelect.«odd_runs», «odd_runs», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def runs_of(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «runs_of» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← var "xs") "%chunk_e" [← procM false ["x"] [] (.send (.var "x") "even?" [])])
  dispatch call (← var "e") "to_a" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «runs_of_eq» (call : Callee) : denote call ChunkSelect.«runs_of».body = «runs_of» call := by
  simp only [ChunkSelect.«runs_of», «runs_of», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.ChunkSelect.Code
