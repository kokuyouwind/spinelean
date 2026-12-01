-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/show_table.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ShowTable

open SpinelSem

/-- `def row(i, n)` -/
def «row» : MethodDef where
  name := "row"
  params := ["i", "n"]
  body := (.seq (.assign "r" (.arr [])) (.seq (.assign "j" (.int 1)) (.seq (.whileLoop (.binop .le (.var "j") (.var "n")) (.seq (.send (.var "r") "push" [(.binop .mul (.var "i") (.var "j"))]) (.assign "j" (.binop .add (.var "j") (.int 1))))) (.var "r"))))

/-- `def table(n)` -/
def «table» : MethodDef where
  name := "table"
  params := ["n"]
  body := (.seq (.assign "t" (.arr [])) (.seq (.assign "i" (.int 1)) (.seq (.whileLoop (.binop .le (.var "i") (.var "n")) (.seq (.send (.var "t") "push" [(.call "row" [(.var "i"), (.var "n")])]) (.assign "i" (.binop .add (.var "i") (.int 1))))) (.var "t"))))

/-- `def show(xs)` -/
def «show» : MethodDef where
  name := "show"
  params := ["xs"]
  body := (.send (.var "xs") "to_s" [])

/-- `def dump(xs)` -/
def «dump» : MethodDef where
  name := "dump"
  params := ["xs"]
  body := (.seq (.puts [(.var "xs")]) (.send (.var "xs") "size" []))

/-- `tests/programs/show_table.rb` のプログラム全体。 -/
def program : Program := [
  .defn «row»,
  .defn «table»,
  .defn «show»,
  .defn «dump»,
  .expr (.assign "t" (.call "table" [(.int 3)])),
  .expr (.puts [(.call "show" [(.var "t")])]),
  .expr (.puts [(.call "dump" [(.var "t")])]),
  .expr (.puts [(.call "show" [(.arr [(.int 1), (.int (-2)), (.int 30)])])]),
  .expr (.sendBlock (.var "t") "each_with_index" [] ["r", "i"] ["r", "i"] (.puts [(.interp [(.binop .add (.var "i") (.int 1)), (.str ": "), (.var "r")])])),
  .expr (.puts [(.hash [.nil, (.str "rows"), (.send (.var "t") "size" []), (.str "last"), (.send (.var "t") "[]" [(.int 2)]), (.str "empty"), (.arr []), (.str "nested"), (.hash [.nil, (.int 1), (.arr [.nil, (.str "a")])])])])]

end SpinelSem.FromRuby.ShowTable

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ShowTable.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def row(i, n)` を翻訳した Lean のコード（引数はローカル変数 `i`, `n`）。 -/
def «row» (call : Callee) : RubyM Value := do
  let _ ← assign "r" (← arrLit [])
  let _ ← assign "j" (← lit 1)
  let _ ← whileM (do binop .le (← var "j") (← var "n")) (do
    let _ ← dispatch call (← var "r") "push" [← binop .mul (← var "i") (← var "j")]
    assign "j" (← binop .add (← var "j") (← lit 1))
  )
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «row_eq» (call : Callee) : denote call ShowTable.«row».body = «row» call := by
  simp only [ShowTable.«row», «row», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def table(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «table» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← arrLit [])
  let _ ← assign "i" (← lit 1)
  let _ ← whileM (do binop .le (← var "i") (← var "n")) (do
    let _ ← dispatch call (← var "t") "push" [← call "row" [← var "i", ← var "n"]]
    assign "i" (← binop .add (← var "i") (← lit 1))
  )
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «table_eq» (call : Callee) : denote call ShowTable.«table».body = «table» call := by
  simp only [ShowTable.«table», «table», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def show(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «show» (call : Callee) : RubyM Value := do
  dispatch call (← var "xs") "to_s" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «show_eq» (call : Callee) : denote call ShowTable.«show».body = «show» call := by
  simp only [ShowTable.«show», «show», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def dump(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «dump» (call : Callee) : RubyM Value := do
  let _ ← puts [← var "xs"]
  dispatch call (← var "xs") "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «dump_eq» (call : Callee) : denote call ShowTable.«dump».body = «dump» call := by
  simp only [ShowTable.«dump», «dump», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.ShowTable.Code
