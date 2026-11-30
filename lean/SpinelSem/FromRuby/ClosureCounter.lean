-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/closure_counter.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ClosureCounter

open SpinelSem

/-- `def make_counter(start)` -/
def «make_counter» : MethodDef where
  name := "make_counter"
  params := ["start"]
  body := (.seq (.cassign "count" (.var "start")) (.arr [(.procLit false ["d"] ["count"] (.cassign "count" (.binop .add (.cvar "count") (.var "d")))), (.procLit false [] ["count"] (.cvar "count"))]))

/-- `def apply_each(xs, &f)` -/
def «apply_each» : MethodDef where
  name := "apply_each"
  params := ["xs"]
  body := (.seq (.assign "i" (.int 0)) (.seq (.whileLoop (.binop .lt (.var "i") (.send (.var "xs") "size" [])) (.seq (.send (.var "f") "call" [(.send (.var "xs") "[]" [(.var "i")])]) (.assign "i" (.binop .add (.var "i") (.int 1))))) (.send (.var "xs") "size" [])))
  blockParam := some "f"

/-- `tests/programs/closure_counter.rb` のプログラム全体。 -/
def program : Program := [
  .defn «make_counter»,
  .defn «apply_each»,
  .expr (.assign "pair" (.call "make_counter" [(.int 10)])),
  .expr (.assign "inc" (.send (.var "pair") "[]" [(.int 0)])),
  .expr (.assign "get" (.send (.var "pair") "[]" [(.int 1)])),
  .expr (.send (.var "inc") "call" [(.int 5)]),
  .expr (.send (.var "inc") "call" [(.int 7)]),
  .expr (.puts [(.send (.var "get") "call" [])]),
  .expr (.callProc "apply_each" [(.arr [(.int 1), (.int 2), (.int 3)])] (.var "inc")),
  .expr (.puts [(.send (.var "get") "call" [])]),
  .expr (.cassign "total" (.int 0)),
  .expr (.callProc "apply_each" [(.arr [(.int 4), (.int 5)])] (.procLit false ["v"] ["total"] (.cassign "total" (.binop .add (.cvar "total") (.binop .mul (.var "v") (.var "v")))))),
  .expr (.puts [(.cvar "total")]),
  .expr (.assign "other" (.call "make_counter" [(.int 100)])),
  .expr (.send (.send (.var "other") "[]" [(.int 0)]) "call" [(.int 1)]),
  .expr (.puts [(.send (.send (.var "other") "[]" [(.int 1)]) "call" [])]),
  .expr (.puts [(.send (.var "get") "call" [])])]

end SpinelSem.FromRuby.ClosureCounter

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ClosureCounter.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def make_counter(start)` を翻訳した Lean のコード（引数はローカル変数 `start`）。 -/
def «make_counter» (call : Callee) : RubyM Value := do
  let _ ← cassign "count" (← var "start")
  arrLit [← procM false ["d"] ["count"] (.cassign "count" (.binop .add (.cvar "count") (.var "d"))), ← procM false [] ["count"] (.cvar "count")]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «make_counter_eq» (call : Callee) : denote call ClosureCounter.«make_counter».body = «make_counter» call := by
  simp only [ClosureCounter.«make_counter», «make_counter», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def apply_each(xs, &f)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `f`）。 -/
def «apply_each» (call : Callee) : RubyM Value := do
  let _ ← assign "i" (← lit 0)
  let _ ← whileM (do binop .lt (← var "i") (← dispatch call (← var "xs") "size" [])) (do
    let _ ← dispatch call (← var "f") "call" [← dispatch call (← var "xs") "[]" [← var "i"]]
    assign "i" (← binop .add (← var "i") (← lit 1))
  )
  dispatch call (← var "xs") "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «apply_each_eq» (call : Callee) : denote call ClosureCounter.«apply_each».body = «apply_each» call := by
  simp only [ClosureCounter.«apply_each», «apply_each», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.ClosureCounter.Code
