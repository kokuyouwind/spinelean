-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/chunk_take_while.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ChunkTakeWhile

open SpinelSem

/-- `def long_head_runs(xs)` -/
def «long_head_runs» : MethodDef where
  name := "long_head_runs"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%chunk_e" [(.procLit false ["x"] [] (.send (.var "x") "even?" []))]) "take_while" [] ["_k", "v"] ["_k", "v"] (.binop .ge (.send (.var "v") "size" []) (.int 2)))

/-- `def long_ascent_prefix(xs)` -/
def «long_ascent_prefix» : MethodDef where
  name := "long_ascent_prefix"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%slice_when_e" [(.procLit false ["a", "b"] [] (.binop .le (.var "b") (.var "a")))]) "take_while" [] ["r"] ["r"] (.binop .ge (.send (.var "r") "size" []) (.int 2)))

/-- `tests/programs/chunk_take_while.rb` のプログラム全体。 -/
def program : Program := [
  .defn «long_head_runs»,
  .defn «long_ascent_prefix»,
  .expr (.pOut [(.call "long_head_runs" [(.arr [(.int 2), (.int 4), (.int 1), (.int 3), (.int 5), (.int 6)])])]),
  .expr (.pOut [(.call "long_head_runs" [(.arr [(.int 2), (.int 1), (.int 1)])])]),
  .expr (.pOut [(.call "long_head_runs" [(.arr [])])]),
  .expr (.pOut [(.call "long_ascent_prefix" [(.arr [(.int 1), (.int 2), (.int 5), (.int 3), (.int 4), (.int 2), (.int 1), (.int 7)])])]),
  .expr (.pOut [(.call "long_ascent_prefix" [(.arr [(.int 3), (.int 2), (.int 1)])])]),
  .expr (.pOut [(.call "long_ascent_prefix" [(.arr [(.int 1), (.int 2), (.int 3)])])]),
  .expr (.pOut [(.sendBlock (.send (.arr [(.int 1), (.int 1), (.int 2), (.int 2), (.int 3), (.int 4), (.int 4)]) "%chunk_while_e" [(.procLit false ["a", "b"] [] (.binop .eq (.var "a") (.var "b")))]) "take_while" [] ["r"] ["r"] (.binop .ge (.send (.var "r") "size" []) (.int 2)))]),
  .expr (.pOut [(.sendBlock (.send (.arr [(.int 1), (.int 3), (.int 2), (.int 4), (.int 5)]) "%chunk_e" [(.procLit false ["x"] [] (.send (.var "x") "odd?" []))]) "take_while" [] ["r"] ["r"] (.send (.var "r") "[]" [(.int 0)]))]),
  .expr (.pOut [(.sendBlock (.send (.arr [(.int 5), (.int 6), (.int 1), (.int 2)]) "%slice_when_e" [(.procLit false ["a", "b"] [] (.binop .lt (.var "b") (.var "a")))]) "take_while" [] ["r"] ["r"] (.binop .gt (.send (.var "r") "sum" []) (.int 3)))]),
  .expr (.assign "calls" (.int 0)),
  .expr (.pOut [(.sendBlock (.send (.arr [(.int 1), (.int 2), (.int 4), (.int 3), (.int 5), (.int 0)]) "%slice_when_e" [(.procLit false ["a", "b"] [] (.binop .lt (.var "b") (.var "a")))]) "take_while" [] ["r"] ["r"] (.seq (.assign "calls" (.binop .add (.var "calls") (.int 1))) (.binop .ge (.send (.var "r") "size" []) (.int 3))))]),
  .expr (.pOut [(.var "calls")])]

end SpinelSem.FromRuby.ChunkTakeWhile

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ChunkTakeWhile.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def long_head_runs(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «long_head_runs» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%chunk_e" [← procM false ["x"] [] (.send (.var "x") "even?" [])]) "take_while" [] (blockM ["_k", "v"] ["_k", "v"] (do
    binop .ge (← dispatch call (← var "v") "size" []) (← lit 2)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «long_head_runs_eq» (call : Callee) : denote call ChunkTakeWhile.«long_head_runs».body = «long_head_runs» call := by
  simp only [ChunkTakeWhile.«long_head_runs», «long_head_runs», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def long_ascent_prefix(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «long_ascent_prefix» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%slice_when_e" [← procM false ["a", "b"] [] (.binop .le (.var "b") (.var "a"))]) "take_while" [] (blockM ["r"] ["r"] (do
    binop .ge (← dispatch call (← var "r") "size" []) (← lit 2)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «long_ascent_prefix_eq» (call : Callee) : denote call ChunkTakeWhile.«long_ascent_prefix».body = «long_ascent_prefix» call := by
  simp only [ChunkTakeWhile.«long_ascent_prefix», «long_ascent_prefix», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.ChunkTakeWhile.Code
