-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/array_index_delete.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArrayIndexDelete

open SpinelSem

/-- `def pos(xs, v)` -/
def «pos» : MethodDef where
  name := "pos"
  params := ["xs", "v"]
  body := (.send (.var "xs") "index" [(.var "v")])

/-- `def first_above(xs, t)` -/
def «first_above» : MethodDef where
  name := "first_above"
  params := ["xs", "t"]
  body := (.sendBlock (.var "xs") "index" [] ["x"] ["x"] (.binop .gt (.var "x") (.var "t")))

/-- `def remove(xs, v)` -/
def «remove» : MethodDef where
  name := "remove"
  params := ["xs", "v"]
  body := (.send (.var "xs") "delete" [(.var "v")])

/-- `def dedup(xs)` -/
def «dedup» : MethodDef where
  name := "dedup"
  params := ["xs"]
  body := (.send (.var "xs") "uniq" [])

/-- `def without(a, b)` -/
def «without» : MethodDef where
  name := "without"
  params := ["a", "b"]
  body := (.binop .sub (.var "a") (.var "b"))

/-- `tests/programs/array_index_delete.rb` のプログラム全体。 -/
def program : Program := [
  .defn «pos»,
  .defn «first_above»,
  .defn «remove»,
  .defn «dedup»,
  .defn «without»,
  .expr (.assign "a" (.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5), (.int 9), (.int 2), (.int 6)])),
  .expr (.pOut [(.call "pos" [(.var "a"), (.int 1)])]),
  .expr (.pOut [(.call "pos" [(.var "a"), (.int 7)])]),
  .expr (.pOut [(.call "first_above" [(.var "a"), (.int 4)])]),
  .expr (.pOut [(.call "first_above" [(.var "a"), (.int 10)])]),
  .expr (.pOut [(.send (.var "a") "index" [(.str "1")])]),
  .expr (.assign "b" (.arr [(.int 1), (.int 2), (.int 1), (.int 3), (.int 1)])),
  .expr (.pOut [(.call "remove" [(.var "b"), (.int 1)])]),
  .expr (.pOut [(.var "b")]),
  .expr (.pOut [(.call "remove" [(.var "b"), (.int 7)])]),
  .expr (.pOut [(.var "b")]),
  .expr (.assign "s" (.arr [(.str "a"), (.str "b"), (.str "a")])),
  .expr (.pOut [(.send (.var "s") "delete" [(.str "a")])]),
  .expr (.pOut [(.var "s")]),
  .expr (.pOut [(.send (.arr [(.sym "a"), (.sym "b")]) "delete" [(.sym "b")])]),
  .expr (.pOut [(.send (.arr [(.arr [(.int 1), (.int 2)]), (.arr [(.int 3)]), (.arr [(.int 1), (.int 2)])]) "delete" [(.arr [(.int 1), (.int 2)])])]),
  .expr (.assign "c" (.arr [(.int 5), (.int 6), (.int 7)])),
  .expr (.pOut [(.sendBlock (.var "c") "delete" [(.int 9)] ["x"] ["x"] (.binop .mul (.var "x") (.int 2)))]),
  .expr (.pOut [(.sendBlock (.var "c") "delete" [(.int 6)] ["x"] ["x"] (.binop .mul (.var "x") (.int 2)))]),
  .expr (.pOut [(.var "c")]),
  .expr (.pOut [(.call "dedup" [(.var "a")])]),
  .expr (.pOut [(.call "dedup" [(.var "s")])]),
  .expr (.pOut [(.call "dedup" [(.arr [])])]),
  .expr (.pOut [(.call "dedup" [(.arr [.nil])])]),
  .expr (.pOut [(.sendBlock (.var "a") "uniq" [] ["x"] ["x"] (.binop .mod (.var "x") (.int 3)))]),
  .expr (.pOut [(.sendBlock (.arr [(.int 7)]) "uniq" [] ["x"] ["x"] (.var "x"))]),
  .expr (.pOut [(.call "without" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)]), (.arr [(.int 1), (.int 5)])])]),
  .expr (.pOut [(.call "without" [(.arr [(.str "x"), (.str "y"), (.str "x")]), (.arr [(.str "x")])])]),
  .expr (.pOut [(.call "without" [(.arr [(.int 1), (.int 2)]), (.arr [])])]),
  .expr (.pOut [(.call "without" [(.arr []), (.arr [(.int 1)])])]),
  .expr (.pOut [(.binop .sub (.arr [.nil, (.int 1), (.sym "a"), (.bool true)]) (.arr [.nil, (.sym "a")]))]),
  .expr (.pOut [(.binop .sub (.arr [(.int 1), (.str "1"), (.sym "one")]) (.arr [(.str "1"), (.sym "one")]))])]

end SpinelSem.FromRuby.ArrayIndexDelete

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArrayIndexDelete.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def pos(xs, v)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `v`）。 -/
def «pos» (call : Callee) : RubyM Value := do
  dispatch call (← var "xs") "index" [← var "v"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «pos_eq» (call : Callee) : denote call ArrayIndexDelete.«pos».body = «pos» call := by
  simp only [ArrayIndexDelete.«pos», «pos», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def first_above(xs, t)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `t`）。 -/
def «first_above» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "index" [] (blockM ["x"] ["x"] (do
    binop .gt (← var "x") (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «first_above_eq» (call : Callee) : denote call ArrayIndexDelete.«first_above».body = «first_above» call := by
  simp only [ArrayIndexDelete.«first_above», «first_above», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def remove(xs, v)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `v`）。 -/
def «remove» (call : Callee) : RubyM Value := do
  dispatch call (← var "xs") "delete" [← var "v"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «remove_eq» (call : Callee) : denote call ArrayIndexDelete.«remove».body = «remove» call := by
  simp only [ArrayIndexDelete.«remove», «remove», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def dedup(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «dedup» (call : Callee) : RubyM Value := do
  dispatch call (← var "xs") "uniq" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «dedup_eq» (call : Callee) : denote call ArrayIndexDelete.«dedup».body = «dedup» call := by
  simp only [ArrayIndexDelete.«dedup», «dedup», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def without(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «without» (call : Callee) : RubyM Value := do
  binop .sub (← var "a") (← var "b")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «without_eq» (call : Callee) : denote call ArrayIndexDelete.«without».body = «without» call := by
  simp only [ArrayIndexDelete.«without», «without», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.ArrayIndexDelete.Code
