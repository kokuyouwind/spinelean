-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/chunk_key_while.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ChunkKeyWhile

open SpinelSem

/-- `def head_pos_runs(xs)` -/
def «head_pos_runs» : MethodDef where
  name := "head_pos_runs"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%chunk_e" [(.procLit false ["x"] [] (.ite (.binop .eq (.var "x") (.int 0)) .nil (.ite (.binop .gt (.var "x") (.int 0)) (.sym "pos") (.sym "neg"))))]) "take_while" [] ["k", "_v"] ["k", "_v"] (.binop .eq (.var "k") (.sym "pos")))

/-- `def after_pos_runs(xs)` -/
def «after_pos_runs» : MethodDef where
  name := "after_pos_runs"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%chunk_e" [(.procLit false ["x"] [] (.ite (.binop .eq (.var "x") (.int 0)) .nil (.ite (.binop .gt (.var "x") (.int 0)) (.sym "pos") (.sym "neg"))))]) "drop_while" [] ["k", "_v"] ["k", "_v"] (.binop .eq (.var "k") (.sym "pos")))

/-- `def split_runs(xs)` -/
def «split_runs» : MethodDef where
  name := "split_runs"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%chunk_e" [(.procLit false ["x"] [] (.ite (.send (.var "x") "even?" []) (.sym "even") (.sym "odd")))]) "partition" [] ["_k", "v"] ["_k", "v"] (.binop .ge (.send (.var "v") "size" []) (.int 2)))

/-- `tests/programs/chunk_key_while.rb` のプログラム全体。 -/
def program : Program := [
  .defn «head_pos_runs»,
  .defn «after_pos_runs»,
  .defn «split_runs»,
  .expr (.pOut [(.call "head_pos_runs" [(.arr [(.int 1), (.int 2), (.int 0), (.int 3), (.int (-1)), (.int 4), (.int 0), (.int (-2))])])]),
  .expr (.pOut [(.call "head_pos_runs" [(.arr [(.int (-1)), (.int 2)])])]),
  .expr (.pOut [(.call "head_pos_runs" [(.arr [(.int 0), (.int 0)])])]),
  .expr (.pOut [(.call "after_pos_runs" [(.arr [(.int 1), (.int 2), (.int 0), (.int 3), (.int (-1)), (.int 4), (.int 0), (.int (-2))])])]),
  .expr (.pOut [(.call "after_pos_runs" [(.arr [(.int 1), (.int 2)])])]),
  .expr (.pOut [(.call "split_runs" [(.arr [(.int 1), (.int 3), (.int 2), (.int 5), (.int 7), (.int 9), (.int 4)])])]),
  .expr (.pOut [(.call "split_runs" [(.arr [])])]),
  .expr (.pOut [(.sendBlock (.send (.arr [(.int 1), (.int 0), (.int 2), (.int 3)]) "%chunk_e" [(.procLit false ["x"] [] (.ite (.binop .eq (.var "x") (.int 0)) (.sym "_alone") (.sym "n")))]) "take_while" [] ["k", "_v"] ["k", "_v"] (.binop .ne (.var "k") (.sym "_alone")))]),
  .expr (.pOut [(.sendBlock (.send (.arr [(.int 1), (.int (-1)), (.int 2), (.int 3)]) "%chunk_e" [(.procLit false ["x"] [] (.ite (.binop .lt (.var "x") (.int 0)) (.sym "_separator") (.send (.var "x") "odd?" [])))]) "drop_while" [] ["k", "_v"] ["k", "_v"] (.var "k"))])]

end SpinelSem.FromRuby.ChunkKeyWhile

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ChunkKeyWhile.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def head_pos_runs(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «head_pos_runs» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%chunk_e" [← procM false ["x"] [] (.ite (.binop .eq (.var "x") (.int 0)) .nil (.ite (.binop .gt (.var "x") (.int 0)) (.sym "pos") (.sym "neg")))]) "take_while" [] (blockM ["k", "_v"] ["k", "_v"] (do
    binop .eq (← var "k") (← symLit "pos")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «head_pos_runs_eq» (call : Callee) : denote call ChunkKeyWhile.«head_pos_runs».body = «head_pos_runs» call := by
  simp only [ChunkKeyWhile.«head_pos_runs», «head_pos_runs», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def after_pos_runs(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «after_pos_runs» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%chunk_e" [← procM false ["x"] [] (.ite (.binop .eq (.var "x") (.int 0)) .nil (.ite (.binop .gt (.var "x") (.int 0)) (.sym "pos") (.sym "neg")))]) "drop_while" [] (blockM ["k", "_v"] ["k", "_v"] (do
    binop .eq (← var "k") (← symLit "pos")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «after_pos_runs_eq» (call : Callee) : denote call ChunkKeyWhile.«after_pos_runs».body = «after_pos_runs» call := by
  simp only [ChunkKeyWhile.«after_pos_runs», «after_pos_runs», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def split_runs(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «split_runs» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%chunk_e" [← procM false ["x"] [] (.ite (.send (.var "x") "even?" []) (.sym "even") (.sym "odd"))]) "partition" [] (blockM ["_k", "v"] ["_k", "v"] (do
    binop .ge (← dispatch call (← var "v") "size" []) (← lit 2)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «split_runs_eq» (call : Callee) : denote call ChunkKeyWhile.«split_runs».body = «split_runs» call := by
  simp only [ChunkKeyWhile.«split_runs», «split_runs», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.ChunkKeyWhile.Code
