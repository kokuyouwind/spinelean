-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/angle.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.Angle

open SpinelSem

/-- `def normalize_deg(a)` -/
def «normalize_deg» : MethodDef where
  name := "normalize_deg"
  params := ["a"]
  body := (.binop .mod (.var "a") (.float 3600 (-1)))

/-- `def angle_diff(a, b)` -/
def «angle_diff» : MethodDef where
  name := "angle_diff"
  params := ["a", "b"]
  body := (.seq (.assign "d" (.binop .mod (.binop .sub (.var "b") (.var "a")) (.float 3600 (-1)))) (.ite (.binop .gt (.var "d") (.float 1800 (-1))) (.binop .sub (.var "d") (.float 3600 (-1))) (.var "d")))

/-- `def show_fixed(x, n)` -/
def «show_fixed» : MethodDef where
  name := "show_fixed"
  params := ["x", "n"]
  body := (.interp [(.send (.var "x") "round" [(.var "n")])])

/-- `tests/programs/angle.rb` のプログラム全体。 -/
def program : Program := [
  .defn «normalize_deg»,
  .defn «angle_diff»,
  .defn «show_fixed»,
  .expr (.puts [(.call "normalize_deg" [(.float 3700 (-1))])]),
  .expr (.puts [(.call "normalize_deg" [(.neg (.float 305 (-1)))])]),
  .expr (.puts [(.call "normalize_deg" [(.neg (.float 10 (-15)))])]),
  .expr (.puts [(.call "normalize_deg" [(.neg (.float 7200 (-1)))])]),
  .expr (.puts [(.call "angle_diff" [(.float 3500 (-1)), (.float 100 (-1))])]),
  .expr (.puts [(.call "angle_diff" [(.float 100 (-1)), (.float 3500 (-1))])]),
  .expr (.puts [(.call "angle_diff" [(.float 1 (-1)), (.float 1801 (-1))])]),
  .expr (.puts [(.call "show_fixed" [(.float 314159 (-5)), (.int 2)])]),
  .expr (.puts [(.call "show_fixed" [(.float 1005 (-3)), (.int 2)])]),
  .expr (.puts [(.call "show_fixed" [(.call "normalize_deg" [(.neg (.float 3025 (-2)))]), (.int 1)])]),
  .expr (.puts [(.call "show_fixed" [(.float 10 (-21)), (.int 3)])])]

end SpinelSem.FromRuby.Angle

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.Angle.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def normalize_deg(a)` を翻訳した Lean のコード（引数はローカル変数 `a`）。 -/
def «normalize_deg» (call : Callee) : RubyM Value := do
  binop .mod (← var "a") (← floatLitM 3600 (-1))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «normalize_deg_eq» (call : Callee) : denote call Angle.«normalize_deg».body = «normalize_deg» call := by
  simp only [Angle.«normalize_deg», «normalize_deg», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def angle_diff(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «angle_diff» (call : Callee) : RubyM Value := do
  let _ ← assign "d" (← binop .mod (← binop .sub (← var "b") (← var "a")) (← floatLitM 3600 (-1)))
  if (← binop .gt (← var "d") (← floatLitM 1800 (-1))).truthy then
    binop .sub (← var "d") (← floatLitM 3600 (-1))
  else
    var "d"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «angle_diff_eq» (call : Callee) : denote call Angle.«angle_diff».body = «angle_diff» call := by
  simp only [Angle.«angle_diff», «angle_diff», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def show_fixed(x, n)` を翻訳した Lean のコード（引数はローカル変数 `x`, `n`）。 -/
def «show_fixed» (call : Callee) : RubyM Value := do
  interp [← dispatch call (← var "x") "round" [← var "n"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «show_fixed_eq» (call : Callee) : denote call Angle.«show_fixed».body = «show_fixed» call := by
  simp only [Angle.«show_fixed», «show_fixed», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.Angle.Code
