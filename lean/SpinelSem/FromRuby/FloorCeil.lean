-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/floor_ceil.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.FloorCeil

open SpinelSem

/-- `def floor_to(x, n)` -/
def «floor_to» : MethodDef where
  name := "floor_to"
  params := ["x", "n"]
  body := (.send (.var "x") "floor" [(.var "n")])

/-- `def ceil_to(x, n)` -/
def «ceil_to» : MethodDef where
  name := "ceil_to"
  params := ["x", "n"]
  body := (.send (.var "x") "ceil" [(.var "n")])

/-- `def bracket(x, n)` -/
def «bracket» : MethodDef where
  name := "bracket"
  params := ["x", "n"]
  body := (.interp [(.send (.var "x") "floor" [(.var "n")]), (.str " <= "), (.var "x"), (.str " <= "), (.send (.var "x") "ceil" [(.var "n")])])

/-- `def total_ceil(price, qty)` -/
def «total_ceil» : MethodDef where
  name := "total_ceil"
  params := ["price", "qty"]
  body := (.send (.binop .mul (.var "price") (.var "qty")) "ceil" [(.int 2)])

/-- `tests/programs/floor_ceil.rb` のプログラム全体。 -/
def program : Program := [
  .defn «floor_to»,
  .defn «ceil_to»,
  .defn «bracket»,
  .defn «total_ceil»,
  .expr (.puts [(.call "floor_to" [(.float 435 (-2)), (.int 2)])]),
  .expr (.puts [(.call "ceil_to" [(.float 1234 (-3)), (.int 2)])]),
  .expr (.puts [(.call "floor_to" [(.neg (.float 1 (-3))), (.int 2)])]),
  .expr (.puts [(.call "ceil_to" [(.neg (.float 4 (-2))), (.int 1)])]),
  .expr (.puts [(.call "bracket" [(.float 314159 (-5)), (.int 3)])]),
  .expr (.puts [(.call "bracket" [(.neg (.float 25 (-1))), (.int 1)])]),
  .expr (.puts [(.call "total_ceil" [(.float 1 (-1)), (.int 3)])]),
  .expr (.puts [(.call "total_ceil" [(.float 1999 (-2)), (.int 7)])])]

end SpinelSem.FromRuby.FloorCeil

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.FloorCeil.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def floor_to(x, n)` を翻訳した Lean のコード（引数はローカル変数 `x`, `n`）。 -/
def «floor_to» (call : Callee) : RubyM Value := do
  dispatch call (← var "x") "floor" [← var "n"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «floor_to_eq» (call : Callee) : denote call FloorCeil.«floor_to».body = «floor_to» call := by
  simp only [FloorCeil.«floor_to», «floor_to», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def ceil_to(x, n)` を翻訳した Lean のコード（引数はローカル変数 `x`, `n`）。 -/
def «ceil_to» (call : Callee) : RubyM Value := do
  dispatch call (← var "x") "ceil" [← var "n"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ceil_to_eq» (call : Callee) : denote call FloorCeil.«ceil_to».body = «ceil_to» call := by
  simp only [FloorCeil.«ceil_to», «ceil_to», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def bracket(x, n)` を翻訳した Lean のコード（引数はローカル変数 `x`, `n`）。 -/
def «bracket» (call : Callee) : RubyM Value := do
  interp [← dispatch call (← var "x") "floor" [← var "n"], ← strLit " <= ", ← var "x", ← strLit " <= ", ← dispatch call (← var "x") "ceil" [← var "n"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «bracket_eq» (call : Callee) : denote call FloorCeil.«bracket».body = «bracket» call := by
  simp only [FloorCeil.«bracket», «bracket», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def total_ceil(price, qty)` を翻訳した Lean のコード（引数はローカル変数 `price`, `qty`）。 -/
def «total_ceil» (call : Callee) : RubyM Value := do
  dispatch call (← binop .mul (← var "price") (← var "qty")) "ceil" [← lit 2]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «total_ceil_eq» (call : Callee) : denote call FloorCeil.«total_ceil».body = «total_ceil» call := by
  simp only [FloorCeil.«total_ceil», «total_ceil», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.FloorCeil.Code
