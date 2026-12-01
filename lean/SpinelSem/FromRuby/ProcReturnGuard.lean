-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/proc_return_guard.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ProcReturnGuard

open SpinelSem

/-- `def checked_sum(a, b)` -/
def «checked_sum» : MethodDef where
  name := "checked_sum"
  params := ["a", "b"]
  body := (.seq (.assign "check" (.procLit false ["x"] [] (.ite (.binop .lt (.var "x") (.int 0)) (.ret (.int (-1))) .nil))) (.seq (.send (.var "check") "call" [(.var "a")]) (.seq (.send (.var "check") "call" [(.var "b")]) (.binop .add (.var "a") (.var "b")))))

/-- `def run_check(f, x)` -/
def «run_check» : MethodDef where
  name := "run_check"
  params := ["f", "x"]
  body := (.seq (.send (.var "f") "call" [(.var "x")]) (.int 0))

/-- `def first_square_at_least(n, t)` -/
def «first_square_at_least» : MethodDef where
  name := "first_square_at_least"
  params := ["n", "t"]
  body := (.seq (.assign "found" (.procLit false ["x"] ["t"] (.ite (.binop .ge (.binop .mul (.var "x") (.var "x")) (.cvar "t")) (.ret (.var "x")) .nil))) (.seq (.assign "i" (.int 0)) (.seq (.whileLoop (.binop .lt (.var "i") (.var "n")) (.seq (.call "run_check" [(.var "found"), (.var "i")]) (.assign "i" (.binop .add (.var "i") (.int 1))))) (.int (-1)))))

/-- `def make_guard()` -/
def «make_guard» : MethodDef where
  name := "make_guard"
  params := []
  body := (.procLit false [] [] (.ret (.int 1)))

/-- `tests/programs/proc_return_guard.rb` のプログラム全体。 -/
def program : Program := [
  .defn «checked_sum»,
  .defn «run_check»,
  .defn «first_square_at_least»,
  .defn «make_guard»,
  .expr (.puts [(.call "checked_sum" [(.int 3), (.int 4)])]),
  .expr (.puts [(.call "checked_sum" [(.int (-3)), (.int 4)])]),
  .expr (.puts [(.call "checked_sum" [(.int 3), (.int (-4))])]),
  .expr (.puts [(.call "first_square_at_least" [(.int 10), (.int 20)])]),
  .expr (.puts [(.call "first_square_at_least" [(.int 3), (.int 20)])]),
  .expr (.assign "g" (.call "make_guard" [])),
  .expr (.puts [(.str "before")]),
  .expr (.send (.var "g") "call" []),
  .expr (.puts [(.str "never")])]

end SpinelSem.FromRuby.ProcReturnGuard

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ProcReturnGuard.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def checked_sum(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «checked_sum» (call : Callee) : RubyM Value := do
  let _ ← assign "check" (← procM false ["x"] [] (.ite (.binop .lt (.var "x") (.int 0)) (.ret (.int (-1))) .nil))
  let _ ← dispatch call (← var "check") "call" [← var "a"]
  let _ ← dispatch call (← var "check") "call" [← var "b"]
  binop .add (← var "a") (← var "b")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «checked_sum_eq» (call : Callee) : denote call ProcReturnGuard.«checked_sum».body = «checked_sum» call := by
  simp only [ProcReturnGuard.«checked_sum», «checked_sum», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def run_check(f, x)` を翻訳した Lean のコード（引数はローカル変数 `f`, `x`）。 -/
def «run_check» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← var "f") "call" [← var "x"]
  lit 0

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «run_check_eq» (call : Callee) : denote call ProcReturnGuard.«run_check».body = «run_check» call := by
  simp only [ProcReturnGuard.«run_check», «run_check», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def first_square_at_least(n, t)` を翻訳した Lean のコード（引数はローカル変数 `n`, `t`）。 -/
def «first_square_at_least» (call : Callee) : RubyM Value := do
  let _ ← assign "found" (← procM false ["x"] ["t"] (.ite (.binop .ge (.binop .mul (.var "x") (.var "x")) (.cvar "t")) (.ret (.var "x")) .nil))
  let _ ← assign "i" (← lit 0)
  let _ ← whileM (do binop .lt (← var "i") (← var "n")) (do
    let _ ← call "run_check" [← var "found", ← var "i"]
    assign "i" (← binop .add (← var "i") (← lit 1))
  )
  lit (-1)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «first_square_at_least_eq» (call : Callee) : denote call ProcReturnGuard.«first_square_at_least».body = «first_square_at_least» call := by
  simp only [ProcReturnGuard.«first_square_at_least», «first_square_at_least», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def make_guard()` を翻訳した Lean のコード（引数はローカル変数 ）。 -/
def «make_guard» (call : Callee) : RubyM Value := do
  procM false [] [] (.ret (.int 1))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «make_guard_eq» (call : Callee) : denote call ProcReturnGuard.«make_guard».body = «make_guard» call := by
  simp only [ProcReturnGuard.«make_guard», «make_guard», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.ProcReturnGuard.Code
