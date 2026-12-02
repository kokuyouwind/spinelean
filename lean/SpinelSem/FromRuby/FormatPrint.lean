-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/format_print.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.FormatPrint

open SpinelSem

/-- `def row(name, qty, price)` -/
def «row» : MethodDef where
  name := "row"
  params := ["name", "qty", "price"]
  body := (.send (.str "%-8s|%4d|%8.2f") "%format" [(.var "name"), (.var "qty"), (.var "price")])

/-- `def hex(n)` -/
def «hex» : MethodDef where
  name := "hex"
  params := ["n"]
  body := (.binop .mod (.str "%04x") (.var "n"))

/-- `tests/programs/format_print.rb` のプログラム全体。 -/
def program : Program := [
  .defn «row»,
  .defn «hex»,
  .expr (.puts [(.call "row" [(.str "apple"), (.int 3), (.float 15 (-1))])]),
  .expr (.puts [(.call "row" [(.str "melon"), (.int 12), (.float 10125 (-3))])]),
  .expr (.puts [(.call "row" [(.str "kiwi"), (.int (-2)), (.float 5 (-3))])]),
  .expr (.puts [(.call "hex" [(.int 255)])]),
  .expr (.puts [(.call "hex" [(.int 4096)])]),
  .expr (.puts [(.send (.str "%d/%d = %.3f") "%format" [(.int 22), (.int 7), (.binop .div (.float 220 (-1)) (.int 7))])]),
  .expr (.puts [(.send (.str "%+05d %+05d % d") "%format" [(.int 42), (.int (-42)), (.int 7)])]),
  .expr (.puts [(.send (.str "%5.1f%%") "%format" [(.float 12345 (-3))])]),
  .expr (.puts [(.send (.str "[%5s][%-5s][%.2s]") "%format" [(.str "ab"), (.str "ab"), (.str "abc")])]),
  .expr (.puts [(.send (.str "%b %o %X %x") "%format" [(.int 10), (.int 64), (.int 48879), (.int 48879)])]),
  .expr (.puts [(.send (.str "%.0f %.0f %.0f %.0f") "%format" [(.float 5 (-1)), (.float 15 (-1)), (.float 25 (-1)), (.float 35 (-1))])]),
  .expr (.puts [(.send (.str "%.2f %.2f %.2f") "%format" [(.float 2675 (-3)), (.float 1005 (-3)), (.float 125 (-3))])]),
  .expr (.puts [(.send (.str "%d %d") "%format" [(.float 399 (-2)), (.neg (.float 399 (-2)))])]),
  .expr (.puts [(.send (.str "%s %s %s") "%format" [.nil, (.bool true), (.float 15 (-1))])]),
  .expr (.puts [(.send (.str "100%%") "%format" [])]),
  .expr (.printOut [(.str "a"), (.int 1), .nil, (.float 25 (-1)), (.str "\n")]),
  .expr (.printOut [(.str "no newline"), (.str " then ")]),
  .expr (.puts [(.str "puts")]),
  .expr (.printOut [(.str "x\n"), (.str "y\n")]),
  .expr (.printOut [(.send (.str "%03d|%s\n") "%format" [(.int 7), (.str "seven")])]),
  .expr (.assign "i" (.int 0)),
  .expr (.whileLoop (.binop .lt (.var "i") (.int 3)) (.seq (.printOut [(.var "i"), (.ite (.binop .lt (.var "i") (.int 2)) (.str ",") (.str "\n"))]) (.assign "i" (.binop .add (.var "i") (.int 1)))))]

end SpinelSem.FromRuby.FormatPrint

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.FormatPrint.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def row(name, qty, price)` を翻訳した Lean のコード（引数はローカル変数 `name`, `qty`, `price`）。 -/
def «row» (call : Callee) : RubyM Value := do
  dispatch call (← strLit "%-8s|%4d|%8.2f") "%format" [← var "name", ← var "qty", ← var "price"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «row_eq» (call : Callee) : denote call FormatPrint.«row».body = «row» call := by
  simp only [FormatPrint.«row», «row», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def hex(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «hex» (call : Callee) : RubyM Value := do
  binop .mod (← strLit "%04x") (← var "n")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hex_eq» (call : Callee) : denote call FormatPrint.«hex».body = «hex» call := by
  simp only [FormatPrint.«hex», «hex», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.FormatPrint.Code
