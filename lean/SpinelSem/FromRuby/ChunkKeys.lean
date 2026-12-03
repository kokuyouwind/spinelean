-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/chunk_keys.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ChunkKeys

open SpinelSem

/-- `def nonzero_sizes(xs)` -/
def «nonzero_sizes» : MethodDef where
  name := "nonzero_sizes"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%chunk_e" [(.procLit false ["x"] [] (.ite (.binop .eq (.var "x") (.int 0)) .nil (.bool true)))]) "map" [] ["_k", "v"] ["_k", "v"] (.send (.var "v") "size" []))

/-- `def parity_keys(xs)` -/
def «parity_keys» : MethodDef where
  name := "parity_keys"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%chunk_e" [(.procLit false ["x"] [] (.ite (.send (.var "x") "even?" []) (.sym "even") (.sym "odd")))]) "map" [] ["k", "_v"] ["k", "_v"] (.var "k"))

/-- `def alone_sizes(xs)` -/
def «alone_sizes» : MethodDef where
  name := "alone_sizes"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%chunk_e" [(.procLit false ["x"] [] (.ite (.binop .eq (.var "x") (.int 0)) (.sym "_alone") (.binop .gt (.var "x") (.int 0))))]) "map" [] ["_k", "v"] ["_k", "v"] (.send (.var "v") "size" []))

/-- `tests/programs/chunk_keys.rb` のプログラム全体。 -/
def program : Program := [
  .defn «nonzero_sizes»,
  .defn «parity_keys»,
  .defn «alone_sizes»,
  .expr (.pOut [(.call "nonzero_sizes" [(.arr [(.int 1), (.int 2), (.int 0), (.int 3), (.int 0), (.int 0), (.int 4)])])]),
  .expr (.pOut [(.call "nonzero_sizes" [(.arr [(.int 0), (.int 0)])])]),
  .expr (.pOut [(.call "parity_keys" [(.arr [(.int 1), (.int 3), (.int 2), (.int 4), (.int 5)])])]),
  .expr (.pOut [(.call "alone_sizes" [(.arr [(.int 1), (.int 2), (.int 0), (.int 0), (.int 3), (.int (-1))])])]),
  .expr (.pOut [(.sendBlock (.arr [(.int 1), (.int (-2)), (.int 3), (.int 4), (.int (-5)), (.int 6)]) "%chunk" [] ["x"] ["x"] (.ite (.binop .lt (.var "x") (.int 0)) (.sym "_separator") (.send (.var "x") "even?" [])))])]

end SpinelSem.FromRuby.ChunkKeys

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ChunkKeys.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def nonzero_sizes(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «nonzero_sizes» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%chunk_e" [← procM false ["x"] [] (.ite (.binop .eq (.var "x") (.int 0)) .nil (.bool true))]) "map" [] (blockM ["_k", "v"] ["_k", "v"] (do
    dispatch call (← var "v") "size" []
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «nonzero_sizes_eq» (call : Callee) : denote call ChunkKeys.«nonzero_sizes».body = «nonzero_sizes» call := by
  simp only [ChunkKeys.«nonzero_sizes», «nonzero_sizes», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def parity_keys(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «parity_keys» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%chunk_e" [← procM false ["x"] [] (.ite (.send (.var "x") "even?" []) (.sym "even") (.sym "odd"))]) "map" [] (blockM ["k", "_v"] ["k", "_v"] (do
    var "k"
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «parity_keys_eq» (call : Callee) : denote call ChunkKeys.«parity_keys».body = «parity_keys» call := by
  simp only [ChunkKeys.«parity_keys», «parity_keys», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def alone_sizes(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «alone_sizes» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%chunk_e" [← procM false ["x"] [] (.ite (.binop .eq (.var "x") (.int 0)) (.sym "_alone") (.binop .gt (.var "x") (.int 0)))]) "map" [] (blockM ["_k", "v"] ["_k", "v"] (do
    dispatch call (← var "v") "size" []
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «alone_sizes_eq» (call : Callee) : denote call ChunkKeys.«alone_sizes».body = «alone_sizes» call := by
  simp only [ChunkKeys.«alone_sizes», «alone_sizes», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.ChunkKeys.Code
