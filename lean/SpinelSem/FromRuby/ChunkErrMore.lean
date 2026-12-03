-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/chunk_err_more.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ChunkErrMore

open SpinelSem

/-- `def odd_runs(xs)` -/
def «odd_runs» : MethodDef where
  name := "odd_runs"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%chunk_e" [(.procLit false ["x"] [] (.ite (.binop .lt (.var "x") (.int 0)) (.sym "_neg") (.send (.var "x") "even?" [])))]) "reject" [] ["k", "_v"] ["k", "_v"] (.var "k"))

/-- `def show_runs(xs)` -/
def «show_runs» : MethodDef where
  name := "show_runs"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%chunk_e" [(.procLit false ["x"] [] (.ite (.binop .lt (.var "x") (.int 0)) (.sym "_neg") (.send (.var "x") "even?" [])))]) "each_with_index" [] ["r", "i"] ["r", "i"] (.puts [(.interp [(.var "i"), (.str ": "), (.send (.var "r") "[]" [(.int 0)]), (.str " "), (.send (.send (.var "r") "[]" [(.int 1)]) "size" [])])]))

/-- `def short_prefix(xs)` -/
def «short_prefix» : MethodDef where
  name := "short_prefix"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%chunk_e" [(.procLit false ["x"] [] (.ite (.binop .lt (.var "x") (.int 0)) (.sym "_neg") (.send (.var "x") "even?" [])))]) "take_while" [] ["_k", "v"] ["_k", "v"] (.binop .lt (.send (.var "v") "size" []) (.int 3)))

/-- `def drop_odd(xs)` -/
def «drop_odd» : MethodDef where
  name := "drop_odd"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%chunk_e" [(.procLit false ["x"] [] (.ite (.binop .lt (.var "x") (.int 0)) (.sym "_neg") (.send (.var "x") "even?" [])))]) "drop_while" [] ["k", "_v"] ["k", "_v"] (.notOp (.var "k")))

/-- `tests/programs/chunk_err_more.rb` のプログラム全体。 -/
def program : Program := [
  .defn «odd_runs»,
  .defn «show_runs»,
  .defn «short_prefix»,
  .defn «drop_odd»,
  .expr (.pOut [(.call "odd_runs" [(.arr [(.int 1), (.int 3), (.int 2), (.int 5), (.int 4)])])]),
  .expr (.rescue (.pOut [(.call "odd_runs" [(.arr [(.int 1), (.int 3), (.int 2), (.int (-1)), (.int 4)])])]) [{ classes := ["RuntimeError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])]),
  .expr (.call "show_runs" [(.arr [(.int 1), (.int 3), (.int 2), (.int 4), (.int 6), (.int 5)])]),
  .expr (.rescue (.call "show_runs" [(.arr [(.int 1), (.int 2), (.int 2), (.int (-3))])]) [{ classes := ["RuntimeError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])]),
  .expr (.pOut [(.call "short_prefix" [(.arr [(.int 1), (.int 2), (.int 4), (.int 6), (.int 3)])])]),
  .expr (.rescue (.pOut [(.call "short_prefix" [(.arr [(.int 1), (.int 2), (.int 4), (.int (-6))])])]) [{ classes := ["RuntimeError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])]),
  .expr (.pOut [(.call "drop_odd" [(.arr [(.int 1), (.int 3), (.int 2), (.int 5)])])]),
  .expr (.rescue (.pOut [(.call "drop_odd" [(.arr [(.int 1), (.int 3), (.int 2), (.int 5), (.int (-1))])])]) [{ classes := ["RuntimeError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])])]

end SpinelSem.FromRuby.ChunkErrMore

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ChunkErrMore.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def odd_runs(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «odd_runs» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%chunk_e" [← procM false ["x"] [] (.ite (.binop .lt (.var "x") (.int 0)) (.sym "_neg") (.send (.var "x") "even?" []))]) "reject" [] (blockM ["k", "_v"] ["k", "_v"] (do
    var "k"
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «odd_runs_eq» (call : Callee) : denote call ChunkErrMore.«odd_runs».body = «odd_runs» call := by
  simp only [ChunkErrMore.«odd_runs», «odd_runs», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def show_runs(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «show_runs» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%chunk_e" [← procM false ["x"] [] (.ite (.binop .lt (.var "x") (.int 0)) (.sym "_neg") (.send (.var "x") "even?" []))]) "each_with_index" [] (blockM ["r", "i"] ["r", "i"] (do
    puts [← interp [← var "i", ← strLit ": ", ← dispatch call (← var "r") "[]" [← lit 0], ← strLit " ", ← dispatch call (← dispatch call (← var "r") "[]" [← lit 1]) "size" []]]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «show_runs_eq» (call : Callee) : denote call ChunkErrMore.«show_runs».body = «show_runs» call := by
  simp only [ChunkErrMore.«show_runs», «show_runs», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def short_prefix(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «short_prefix» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%chunk_e" [← procM false ["x"] [] (.ite (.binop .lt (.var "x") (.int 0)) (.sym "_neg") (.send (.var "x") "even?" []))]) "take_while" [] (blockM ["_k", "v"] ["_k", "v"] (do
    binop .lt (← dispatch call (← var "v") "size" []) (← lit 3)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «short_prefix_eq» (call : Callee) : denote call ChunkErrMore.«short_prefix».body = «short_prefix» call := by
  simp only [ChunkErrMore.«short_prefix», «short_prefix», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def drop_odd(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «drop_odd» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%chunk_e" [← procM false ["x"] [] (.ite (.binop .lt (.var "x") (.int 0)) (.sym "_neg") (.send (.var "x") "even?" []))]) "drop_while" [] (blockM ["k", "_v"] ["k", "_v"] (do
    notM (← var "k")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «drop_odd_eq» (call : Callee) : denote call ChunkErrMore.«drop_odd».body = «drop_odd» call := by
  simp only [ChunkErrMore.«drop_odd», «drop_odd», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.ChunkErrMore.Code
