-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/array_eq.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArrayEq

open SpinelSem

/-- `S = Struct.new(:xs)` -/
def «S» : ClassDef where
  name := "S"
  members := []
  struct := some ["xs"]

/-- `def same_items?(a, b)` -/
def «same_items?» : MethodDef where
  name := "same_items?"
  params := ["a", "b"]
  body := (.binop .eq (.var "a") (.var "b"))

/-- `def pair_index(h, k, v)` -/
def «pair_index» : MethodDef where
  name := "pair_index"
  params := ["h", "k", "v"]
  body := (.send (.var "h") "find_index" [(.arr [(.var "k"), (.var "v")])])

/-- `tests/programs/array_eq.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «S»,
  .defn «same_items?»,
  .defn «pair_index»,
  .expr (.puts [(.call "same_items?" [(.arr [(.int 1), (.int 2), (.int 3)]), (.arr [(.int 1), (.int 2), (.int 3)])])]),
  .expr (.puts [(.call "same_items?" [(.arr [(.int 1), (.int 2), (.int 3)]), (.arr [(.int 1), (.int 2)])])]),
  .expr (.puts [(.call "same_items?" [(.arr [(.int 1), (.int 2), (.int 3)]), (.arr [(.int 1), (.int 2), (.int 4)])])]),
  .expr (.assign "a" (.arr [(.int 1), (.int 2), (.int 3)])),
  .expr (.puts [(.binop .eq (.var "a") (.var "a"))]),
  .expr (.puts [(.binop .ne (.var "a") (.arr [(.int 1), (.int 2), (.int 3)]))]),
  .expr (.puts [(.binop .eq (.arr [(.arr [(.int 1), (.int 2)]), (.arr [(.int 3)])]) (.arr [(.arr [(.int 1), (.int 2)]), (.arr [(.int 3)])]))]),
  .expr (.puts [(.binop .eq (.arr [(.arr [(.int 1), (.int 2)]), (.arr [(.int 3)])]) (.arr [(.arr [(.int 1), (.int 2)]), (.arr [(.int 4)])]))]),
  .expr (.puts [(.binop .eq (.arr [(.str "x"), (.str "y")]) (.arr [(.str "x"), (.str "y")]))]),
  .expr (.puts [(.binop .eq (.arr [(.int 1), (.float 20 (-1))]) (.arr [(.float 10 (-1)), (.int 2)]))]),
  .expr (.puts [(.binop .eq (.arr []) (.arr []))]),
  .expr (.puts [(.binop .eq (.arr [(.int 1)]) (.int 1))]),
  .expr (.puts [(.binop .eq (.arr [.nil, (.bool true), (.sym "a")]) (.arr [.nil, (.bool true), (.sym "a")]))]),
  .expr (.puts [(.binop .eq (.arr [(.sym "a"), (.sym "b")]) (.arr [(.sym "a"), (.sym "c")]))]),
  .expr (.puts [(.binop .eq (.arr [(.int 1), (.str "a")]) (.arr [(.int 1), (.str "a")]))]),
  .expr (.puts [(.binop .ne (.arr [(.int 1), (.arr [(.int 2)])]) (.arr [(.int 1), (.arr [(.int 3)])]))]),
  .expr (.puts [(.binop .eq (.arr [(.range (.int 1) (.int 2) false)]) (.arr [(.range (.int 1) (.int 2) false)]))]),
  .expr (.puts [(.binop .eq (.arr [(.new "S" [(.int 1)])]) (.arr [(.new "S" [(.int 1)])]))]),
  .expr (.puts [(.binop .eq (.new "S" [(.arr [(.int 1), (.int 2)])]) (.new "S" [(.arr [(.int 1), (.int 2)])]))]),
  .expr (.puts [(.binop .eq (.new "S" [(.arr [(.int 1), (.int 2)])]) (.new "S" [(.arr [(.int 1), (.int 3)])]))]),
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 10), (.int 2), (.int 20), (.int 3), (.int 20)])),
  .expr (.pOut [(.call "pair_index" [(.var "h"), (.int 2), (.int 20)])]),
  .expr (.pOut [(.call "pair_index" [(.var "h"), (.int 3), (.int 20)])]),
  .expr (.pOut [(.call "pair_index" [(.var "h"), (.int 1), (.int 10)])]),
  .expr (.pOut [(.send (.var "h") "find_index" [(.arr [(.int 1), (.int 10)])])]),
  .expr (.assign "ps" (.arr [(.arr [(.int 1), (.int 2)]), (.arr [(.int 3), (.int 4)])])),
  .expr (.pOut [(.send (.var "ps") "include?" [(.arr [(.int 3), (.int 4)])])]),
  .expr (.pOut [(.send (.var "ps") "include?" [(.arr [(.int 1), (.int 3)])])]),
  .expr (.pOut [(.send (.var "ps") "find_index" [(.arr [(.int 3), (.int 4)])])]),
  .expr (.pOut [(.send (.var "ps") "count" [(.arr [(.int 1), (.int 2)])])])]

end SpinelSem.FromRuby.ArrayEq

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArrayEq.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def same_items?(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «same_items?» (call : Callee) : RubyM Value := do
  binop .eq (← var "a") (← var "b")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «same_items?_eq» (call : Callee) : denote call ArrayEq.«same_items?».body = «same_items?» call := by
  simp only [ArrayEq.«same_items?», «same_items?», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def pair_index(h, k, v)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `v`）。 -/
def «pair_index» (call : Callee) : RubyM Value := do
  dispatch call (← var "h") "find_index" [← arrLit [← var "k", ← var "v"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «pair_index_eq» (call : Callee) : denote call ArrayEq.«pair_index».body = «pair_index» call := by
  simp only [ArrayEq.«pair_index», «pair_index», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.ArrayEq.Code
