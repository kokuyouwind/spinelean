-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/chunk_key_index.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ChunkKeyIndex

open SpinelSem

/-- `def show_even_runs(xs)` -/
def «show_even_runs» : MethodDef where
  name := "show_even_runs"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%chunk_e" [(.procLit false ["x"] [] (.ite (.send (.var "x") "even?" []) (.sym "even") .nil))]) "each_with_index" [] ["r", "i"] ["r", "i"] (.puts [(.interp [(.var "i"), (.str ": "), (.send (.var "r") "[]" [(.int 0)]), (.str " "), (.send (.send (.var "r") "[]" [(.int 1)]) "size" [])])]))

/-- `def long_even_sizes(xs)` -/
def «long_even_sizes» : MethodDef where
  name := "long_even_sizes"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%chunk_e" [(.procLit false ["x"] [] (.ite (.send (.var "x") "even?" []) (.sym "even") (.sym "_separator")))]) "filter_map" [] ["_k", "v"] ["_k", "v"] (.ite (.binop .ge (.send (.var "v") "size" []) (.int 2)) (.send (.var "v") "size" []) .nil))

/-- `def runs_of(xs)` -/
def «runs_of» : MethodDef where
  name := "runs_of"
  params := ["xs"]
  body := (.seq (.assign "e" (.send (.var "xs") "%chunk_e" [(.procLit false ["x"] [] (.ite (.binop .lt (.var "x") (.int 0)) (.sym "_neg") (.send (.var "x") "even?" [])))])) (.send (.var "e") "to_a" []))

/-- `def even_runs(xs)` -/
def «even_runs» : MethodDef where
  name := "even_runs"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%chunk_e" [(.procLit false ["x"] [] (.ite (.binop .lt (.var "x") (.int 0)) (.sym "_neg") (.send (.var "x") "even?" [])))]) "select" [] ["k", "_v"] ["k", "_v"] (.var "k"))

/-- `def split_runs(xs)` -/
def «split_runs» : MethodDef where
  name := "split_runs"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%chunk_e" [(.procLit false ["x"] [] (.ite (.binop .lt (.var "x") (.int 0)) (.sym "_neg") (.send (.var "x") "even?" [])))]) "partition" [] ["_k", "v"] ["_k", "v"] (.binop .ge (.send (.var "v") "size" []) (.int 2)))

/-- `tests/programs/chunk_key_index.rb` のプログラム全体。 -/
def program : Program := [
  .defn «show_even_runs»,
  .defn «long_even_sizes»,
  .defn «runs_of»,
  .defn «even_runs»,
  .defn «split_runs»,
  .expr (.call "show_even_runs" [(.arr [(.int 1), (.int 2), (.int 4), (.int 3), (.int 6), (.int 5), (.int 8), (.int 10), (.int 12)])]),
  .expr (.call "show_even_runs" [(.arr [(.int 1), (.int 3)])]),
  .expr (.pOut [(.call "long_even_sizes" [(.arr [(.int 2), (.int 4), (.int 1), (.int 6), (.int 3), (.int 8), (.int 10), (.int 12)])])]),
  .expr (.pOut [(.call "long_even_sizes" [(.arr [])])]),
  .expr (.pOut [(.call "runs_of" [(.arr [(.int 1), (.int 3), (.int 2), (.int 4), (.int 6)])])]),
  .expr (.rescue (.pOut [(.call "runs_of" [(.arr [(.int 1), (.int 3), (.int 2), (.int (-1)), (.int 4)])])]) [{ classes := ["RuntimeError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])]),
  .expr (.pOut [(.call "even_runs" [(.arr [(.int 1), (.int 3), (.int 2), (.int 4), (.int 5)])])]),
  .expr (.rescue (.pOut [(.call "even_runs" [(.arr [(.int 2), (.int 4), (.int 1), (.int (-5))])])]) [{ classes := ["RuntimeError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])]),
  .expr (.pOut [(.call "split_runs" [(.arr [(.int 1), (.int 3), (.int 2), (.int 5), (.int 7), (.int 9), (.int 4)])])]),
  .expr (.rescue (.pOut [(.call "split_runs" [(.arr [(.int 1), (.int 3), (.int 2), (.int (-1))])])]) [{ classes := ["RuntimeError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])])]

end SpinelSem.FromRuby.ChunkKeyIndex

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ChunkKeyIndex.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def show_even_runs(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «show_even_runs» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%chunk_e" [← procM false ["x"] [] (.ite (.send (.var "x") "even?" []) (.sym "even") .nil)]) "each_with_index" [] (blockM ["r", "i"] ["r", "i"] (do
    puts [← interp [← var "i", ← strLit ": ", ← dispatch call (← var "r") "[]" [← lit 0], ← strLit " ", ← dispatch call (← dispatch call (← var "r") "[]" [← lit 1]) "size" []]]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «show_even_runs_eq» (call : Callee) : denote call ChunkKeyIndex.«show_even_runs».body = «show_even_runs» call := by
  simp only [ChunkKeyIndex.«show_even_runs», «show_even_runs», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def long_even_sizes(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «long_even_sizes» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%chunk_e" [← procM false ["x"] [] (.ite (.send (.var "x") "even?" []) (.sym "even") (.sym "_separator"))]) "filter_map" [] (blockM ["_k", "v"] ["_k", "v"] (do
    if (← binop .ge (← dispatch call (← var "v") "size" []) (← lit 2)).truthy then
      dispatch call (← var "v") "size" []
    else
      pure .nil
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «long_even_sizes_eq» (call : Callee) : denote call ChunkKeyIndex.«long_even_sizes».body = «long_even_sizes» call := by
  simp only [ChunkKeyIndex.«long_even_sizes», «long_even_sizes», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def runs_of(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «runs_of» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← var "xs") "%chunk_e" [← procM false ["x"] [] (.ite (.binop .lt (.var "x") (.int 0)) (.sym "_neg") (.send (.var "x") "even?" []))])
  dispatch call (← var "e") "to_a" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «runs_of_eq» (call : Callee) : denote call ChunkKeyIndex.«runs_of».body = «runs_of» call := by
  simp only [ChunkKeyIndex.«runs_of», «runs_of», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def even_runs(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «even_runs» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%chunk_e" [← procM false ["x"] [] (.ite (.binop .lt (.var "x") (.int 0)) (.sym "_neg") (.send (.var "x") "even?" []))]) "select" [] (blockM ["k", "_v"] ["k", "_v"] (do
    var "k"
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «even_runs_eq» (call : Callee) : denote call ChunkKeyIndex.«even_runs».body = «even_runs» call := by
  simp only [ChunkKeyIndex.«even_runs», «even_runs», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def split_runs(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «split_runs» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%chunk_e" [← procM false ["x"] [] (.ite (.binop .lt (.var "x") (.int 0)) (.sym "_neg") (.send (.var "x") "even?" []))]) "partition" [] (blockM ["_k", "v"] ["_k", "v"] (do
    binop .ge (← dispatch call (← var "v") "size" []) (← lit 2)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «split_runs_eq» (call : Callee) : denote call ChunkKeyIndex.«split_runs».body = «split_runs» call := by
  simp only [ChunkKeyIndex.«split_runs», «split_runs», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.ChunkKeyIndex.Code
