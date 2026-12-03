-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/chunk_reserved.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ChunkReserved

open SpinelSem

/-- `def run_sizes(xs)` -/
def «run_sizes» : MethodDef where
  name := "run_sizes"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%chunk_e" [(.procLit false ["x"] [] (.ite (.binop .lt (.var "x") (.int 0)) (.sym "_neg") (.send (.var "x") "even?" [])))]) "map" [] ["_k", "v"] ["_k", "v"] (.send (.var "v") "size" []))

/-- `def show_runs(xs)` -/
def «show_runs» : MethodDef where
  name := "show_runs"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%chunk_e" [(.procLit false ["x"] [] (.ite (.binop .lt (.var "x") (.int 0)) (.sym "_neg") (.send (.var "x") "even?" [])))]) "each" [] ["k", "v"] ["k", "v"] (.puts [(.interp [(.var "k"), (.str ": "), (.send (.var "v") "size" [])])]))

/-- `tests/programs/chunk_reserved.rb` のプログラム全体。 -/
def program : Program := [
  .defn «run_sizes»,
  .defn «show_runs»,
  .expr (.pOut [(.call "run_sizes" [(.arr [(.int 1), (.int 3), (.int 2), (.int 4), (.int 6)])])]),
  .expr (.rescue (.pOut [(.call "run_sizes" [(.arr [(.int 1), (.int 3), (.int 2), (.int (-1)), (.int 4)])])]) [{ classes := ["RuntimeError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])]),
  .expr (.rescue (.call "show_runs" [(.arr [(.int 1), (.int 3), (.int 2), (.int 4), (.int (-5)), (.int 7)])]) [{ classes := ["RuntimeError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])])]

end SpinelSem.FromRuby.ChunkReserved

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ChunkReserved.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def run_sizes(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «run_sizes» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%chunk_e" [← procM false ["x"] [] (.ite (.binop .lt (.var "x") (.int 0)) (.sym "_neg") (.send (.var "x") "even?" []))]) "map" [] (blockM ["_k", "v"] ["_k", "v"] (do
    dispatch call (← var "v") "size" []
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «run_sizes_eq» (call : Callee) : denote call ChunkReserved.«run_sizes».body = «run_sizes» call := by
  simp only [ChunkReserved.«run_sizes», «run_sizes», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def show_runs(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «show_runs» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%chunk_e" [← procM false ["x"] [] (.ite (.binop .lt (.var "x") (.int 0)) (.sym "_neg") (.send (.var "x") "even?" []))]) "each" [] (blockM ["k", "v"] ["k", "v"] (do
    puts [← interp [← var "k", ← strLit ": ", ← dispatch call (← var "v") "size" []]]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «show_runs_eq» (call : Callee) : denote call ChunkReserved.«show_runs».body = «show_runs» call := by
  simp only [ChunkReserved.«show_runs», «show_runs», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.ChunkReserved.Code
