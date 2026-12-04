-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/chunk_raise.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ChunkRaise

open SpinelSem

/-- `def runs(xs)` -/
def «runs» : MethodDef where
  name := "runs"
  params := ["xs"]
  body := (.seq (.assign "e" (.send (.var "xs") "%chunk_e" [(.procLit false ["x"] [] (.seq (.ite (.binop .lt (.var "x") (.int 0)) (.raiseC "ArgumentError" (.str "negative")) .nil) (.send (.var "x") "even?" [])))])) (.send (.var "e") "to_a" []))

/-- `def even_runs(xs)` -/
def «even_runs» : MethodDef where
  name := "even_runs"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%chunk_e" [(.procLit false ["x"] [] (.seq (.ite (.binop .lt (.var "x") (.int 0)) (.raiseC "ArgumentError" (.str "negative")) .nil) (.send (.var "x") "even?" [])))]) "select" [] ["k", "_v"] ["k", "_v"] (.var "k"))

/-- `def split_runs(xs)` -/
def «split_runs» : MethodDef where
  name := "split_runs"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%chunk_e" [(.procLit false ["x"] [] (.seq (.ite (.binop .lt (.var "x") (.int 0)) (.raiseC "ArgumentError" (.str "negative")) .nil) (.send (.var "x") "even?" [])))]) "partition" [] ["k", "_v"] ["k", "_v"] (.var "k"))

/-- `tests/programs/chunk_raise.rb` のプログラム全体。 -/
def program : Program := [
  .defn «runs»,
  .defn «even_runs»,
  .defn «split_runs»,
  .expr (.pOut [(.call "runs" [(.arr [(.int 2), (.int 4), (.int 1), (.int 3), (.int 6)])])]),
  .expr (.pOut [(.call "even_runs" [(.arr [(.int 2), (.int 4), (.int 1), (.int 3), (.int 6)])])]),
  .expr (.pOut [(.call "split_runs" [(.arr [(.int 1), (.int 2), (.int 2), (.int 5)])])]),
  .expr (.sendBlock (.arr [(.arr [(.int 1), (.int (-1))]), (.arr [(.int 2), (.int 4), (.int 1), (.int (-3)), (.int 5)]), (.arr [(.int (-2))])]) "each" [] ["xs"] ["xs", "e"] (.seq (.rescue (.pOut [(.call "runs" [(.var "xs")])]) [{ classes := ["ArgumentError"], var := some (.var "e") }] [(.puts [(.interp [(.str "runs: "), (.send (.var "e") "message" [])])])]) (.seq (.rescue (.pOut [(.call "even_runs" [(.var "xs")])]) [{ classes := ["ArgumentError"], var := some (.var "e") }] [(.puts [(.interp [(.str "even_runs: "), (.send (.var "e") "message" [])])])]) (.rescue (.pOut [(.call "split_runs" [(.var "xs")])]) [{ classes := ["ArgumentError"], var := some (.var "e") }] [(.puts [(.interp [(.str "split_runs: "), (.send (.var "e") "message" [])])])]))))]

end SpinelSem.FromRuby.ChunkRaise

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ChunkRaise.Code

open SpinelSem

/-- `def runs(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «runs» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← var "xs") "%chunk_e" [← procM false ["x"] [] (.seq (.ite (.binop .lt (.var "x") (.int 0)) (.raiseC "ArgumentError" (.str "negative")) .nil) (.send (.var "x") "even?" []))])
  dispatch call (← var "e") "to_a" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «runs_eq» (call : Callee) : denote call ChunkRaise.«runs».body = «runs» call := by
  simp only [ChunkRaise.«runs», «runs», denote_unfold] <;> rfl

/-- `def even_runs(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «even_runs» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%chunk_e" [← procM false ["x"] [] (.seq (.ite (.binop .lt (.var "x") (.int 0)) (.raiseC "ArgumentError" (.str "negative")) .nil) (.send (.var "x") "even?" []))]) "select" [] (blockM ["k", "_v"] ["k", "_v"] (do
    var "k"
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «even_runs_eq» (call : Callee) : denote call ChunkRaise.«even_runs».body = «even_runs» call := by
  simp only [ChunkRaise.«even_runs», «even_runs», denote_unfold] <;> rfl

/-- `def split_runs(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «split_runs» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%chunk_e" [← procM false ["x"] [] (.seq (.ite (.binop .lt (.var "x") (.int 0)) (.raiseC "ArgumentError" (.str "negative")) .nil) (.send (.var "x") "even?" []))]) "partition" [] (blockM ["k", "_v"] ["k", "_v"] (do
    var "k"
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «split_runs_eq» (call : Callee) : denote call ChunkRaise.«split_runs».body = «split_runs» call := by
  simp only [ChunkRaise.«split_runs», «split_runs», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ChunkRaise.Code
