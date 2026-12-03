-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/chunk_map.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ChunkMap

open SpinelSem

/-- `def run_sizes(xs)` -/
def «run_sizes» : MethodDef where
  name := "run_sizes"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%chunk_e" [(.procLit false ["x"] [] (.send (.var "x") "even?" []))]) "map" [] ["_k", "v"] ["_k", "v"] (.send (.var "v") "size" []))

/-- `def run_keys(xs)` -/
def «run_keys» : MethodDef where
  name := "run_keys"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%chunk_e" [(.procLit false ["x"] [] (.send (.var "x") "even?" []))]) "map" [] ["k", "_v"] ["k", "_v"] (.var "k"))

/-- `def run_pairs(xs)` -/
def «run_pairs» : MethodDef where
  name := "run_pairs"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%chunk_e" [(.procLit false ["x"] [] (.send (.var "x") "even?" []))]) "map" [] ["k", "v"] ["k", "v"] (.arr [(.var "k"), (.send (.var "v") "size" [])]))

/-- `tests/programs/chunk_map.rb` のプログラム全体。 -/
def program : Program := [
  .defn «run_sizes»,
  .defn «run_keys»,
  .defn «run_pairs»,
  .expr (.pOut [(.call "run_sizes" [(.arr [(.int 2), (.int 4), (.int 1), (.int 3), (.int 5), (.int 6)])])]),
  .expr (.pOut [(.call "run_sizes" [(.arr [])])]),
  .expr (.pOut [(.call "run_keys" [(.arr [(.int 2), (.int 4), (.int 1), (.int 3), (.int 5), (.int 6)])])]),
  .expr (.pOut [(.call "run_pairs" [(.arr [(.int 1), (.int 1), (.int 2), (.int 3)])])]),
  .expr (.pOut [(.send (.call "run_sizes" [(.arr [(.int 7), (.int 9), (.int 8)])]) "sum" [])])]

end SpinelSem.FromRuby.ChunkMap

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ChunkMap.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def run_sizes(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «run_sizes» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%chunk_e" [← procM false ["x"] [] (.send (.var "x") "even?" [])]) "map" [] (blockM ["_k", "v"] ["_k", "v"] (do
    dispatch call (← var "v") "size" []
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «run_sizes_eq» (call : Callee) : denote call ChunkMap.«run_sizes».body = «run_sizes» call := by
  simp only [ChunkMap.«run_sizes», «run_sizes», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def run_keys(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «run_keys» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%chunk_e" [← procM false ["x"] [] (.send (.var "x") "even?" [])]) "map" [] (blockM ["k", "_v"] ["k", "_v"] (do
    var "k"
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «run_keys_eq» (call : Callee) : denote call ChunkMap.«run_keys».body = «run_keys» call := by
  simp only [ChunkMap.«run_keys», «run_keys», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def run_pairs(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «run_pairs» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%chunk_e" [← procM false ["x"] [] (.send (.var "x") "even?" [])]) "map" [] (blockM ["k", "v"] ["k", "v"] (do
    arrLit [← var "k", ← dispatch call (← var "v") "size" []]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «run_pairs_eq» (call : Callee) : denote call ChunkMap.«run_pairs».body = «run_pairs» call := by
  simp only [ChunkMap.«run_pairs», «run_pairs», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.ChunkMap.Code
