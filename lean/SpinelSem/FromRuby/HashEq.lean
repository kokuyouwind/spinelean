-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_eq.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashEq

open SpinelSem

/-- `S = Struct.new(:h)` -/
def «S» : ClassDef where
  name := "S"
  members := []
  struct := some ["h"]

/-- `def same_map?(a, b)` -/
def «same_map?» : MethodDef where
  name := "same_map?"
  params := ["a", "b"]
  body := (.binop .eq (.var "a") (.var "b"))

/-- `tests/programs/hash_eq.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «S»,
  .defn «same_map?»,
  .expr (.puts [(.call "same_map?" [(.hash [.nil, (.int 1), (.int 2), (.int 3), (.int 4)]), (.hash [.nil, (.int 3), (.int 4), (.int 1), (.int 2)])])]),
  .expr (.puts [(.call "same_map?" [(.hash [.nil, (.int 1), (.int 2), (.int 3), (.int 4)]), (.hash [.nil, (.int 1), (.int 2)])])]),
  .expr (.puts [(.call "same_map?" [(.hash [.nil, (.int 1), (.int 2), (.int 3), (.int 4)]), (.hash [.nil, (.int 1), (.int 2), (.int 3), (.int 5)])])]),
  .expr (.puts [(.call "same_map?" [(.hash [.nil, (.int 1), (.int 2)]), (.hash [.nil, (.int 2), (.int 1)])])]),
  .expr (.puts [(.call "same_map?" [(.hash [.nil]), (.hash [.nil])])]),
  .expr (.assign "h" (.hash [.nil, (.str "a"), (.int 1)])),
  .expr (.puts [(.binop .eq (.var "h") (.var "h"))]),
  .expr (.puts [(.binop .ne (.var "h") (.hash [.nil, (.str "a"), (.int 1)]))]),
  .expr (.puts [(.binop .eq (.hash [.nil, (.sym "a"), (.arr [(.int 1), (.int 2)]), (.sym "b"), (.arr [(.int 3)])]) (.hash [.nil, (.sym "b"), (.arr [(.int 3)]), (.sym "a"), (.arr [(.int 1), (.int 2)])]))]),
  .expr (.puts [(.binop .eq (.hash [.nil, (.sym "a"), (.arr [(.int 1), (.int 2)])]) (.hash [.nil, (.sym "a"), (.arr [(.int 1), (.int 3)])]))]),
  .expr (.puts [(.binop .eq (.hash [.nil, (.int 1), (.hash [.nil, (.int 2), (.int 3)])]) (.hash [.nil, (.int 1), (.hash [.nil, (.int 2), (.int 3)])]))]),
  .expr (.puts [(.binop .eq (.hash [.nil, (.int 1), .nil]) (.hash [.nil, (.int 2), .nil]))]),
  .expr (.puts [(.binop .eq (.hash [.nil, (.int 1), (.float 20 (-1))]) (.hash [.nil, (.int 1), (.int 2)]))]),
  .expr (.assign "d" (.hash [(.int 5)])),
  .expr (.puts [(.binop .eq (.var "d") (.hash [.nil]))]),
  .expr (.puts [(.binop .eq (.arr [(.hash [.nil, (.int 1), (.int 2)]), (.hash [.nil, (.int 3), (.int 4)])]) (.arr [(.hash [.nil, (.int 1), (.int 2)]), (.hash [.nil, (.int 3), (.int 4)])]))]),
  .expr (.puts [(.binop .eq (.new "S" [(.hash [.nil, (.int 1), (.int 2)])]) (.new "S" [(.hash [.nil, (.int 1), (.int 2)])]))]),
  .expr (.puts [(.binop .eq (.hash [.nil, (.int 1), (.int 2)]) (.arr [(.arr [(.int 1), (.int 2)])]))]),
  .expr (.assign "hs" (.arr [(.hash [.nil, (.int 1), (.int 2)]), (.hash [.nil, (.int 3), (.int 4)])])),
  .expr (.pOut [(.send (.var "hs") "include?" [(.hash [.nil, (.int 3), (.int 4)])])]),
  .expr (.pOut [(.send (.var "hs") "include?" [(.hash [.nil, (.int 3), (.int 5)])])]),
  .expr (.pOut [(.send (.var "hs") "count" [(.hash [.nil, (.int 1), (.int 2)])])]),
  .expr (.pOut [(.send (.var "hs") "find_index" [(.hash [.nil, (.int 3), (.int 4)])])])]

end SpinelSem.FromRuby.HashEq

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashEq.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def same_map?(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «same_map?» (call : Callee) : RubyM Value := do
  binop .eq (← var "a") (← var "b")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «same_map?_eq» (call : Callee) : denote call HashEq.«same_map?».body = «same_map?» call := by
  simp only [HashEq.«same_map?», «same_map?», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.HashEq.Code
