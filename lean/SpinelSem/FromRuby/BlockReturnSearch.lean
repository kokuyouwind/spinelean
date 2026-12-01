-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/block_return_search.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.BlockReturnSearch

open SpinelSem

/-- `def each_below(n)` -/
def «each_below» : MethodDef where
  name := "each_below"
  params := ["n"]
  body := (.seq (.assign "i" (.int 0)) (.seq (.whileLoop (.binop .lt (.var "i") (.var "n")) (.seq (.yield [(.var "i")]) (.assign "i" (.binop .add (.var "i") (.int 1))))) (.var "n")))

/-- `def index_of(xs, t)` -/
def «index_of» : MethodDef where
  name := "index_of"
  params := ["xs", "t"]
  body := (.seq (.callBlock "each_below" [(.send (.var "xs") "size" [])] ["i"] ["i"] (.ite (.binop .eq (.send (.var "xs") "[]" [(.var "i")]) (.var "t")) (.ret (.var "i")) .nil)) .nil)

/-- `def apply_plus1(n, &b)` -/
def «apply_plus1» : MethodDef where
  name := "apply_plus1"
  params := ["n"]
  body := (.binop .add (.send (.var "b") "call" [(.var "n")]) (.int 1))
  blockParam := some "b"

/-- `def bounded(x, cap)` -/
def «bounded» : MethodDef where
  name := "bounded"
  params := ["x", "cap"]
  body := (.callProc "apply_plus1" [(.var "x")] (.procLit false ["y"] ["cap"] (.seq (.ite (.binop .gt (.var "y") (.cvar "cap")) (.brk (.cvar "cap")) .nil) (.binop .mul (.var "y") (.int 2)))))

/-- `def round_gap(n)` -/
def «round_gap» : MethodDef where
  name := "round_gap"
  params := ["n"]
  body := (.binop .sub (.send (.var "n") "ceil" [(.int (-2))]) (.send (.var "n") "floor" [(.int (-2))]))

/-- `tests/programs/block_return_search.rb` のプログラム全体。 -/
def program : Program := [
  .defn «each_below»,
  .defn «index_of»,
  .defn «apply_plus1»,
  .defn «bounded»,
  .defn «round_gap»,
  .expr (.assign "xs" (.arr [(.int 4), (.int 8), (.int 15), (.int 16), (.int 23), (.int 42)])),
  .expr (.puts [(.call "index_of" [(.var "xs"), (.int 16)])]),
  .expr (.puts [(.call "index_of" [(.var "xs"), (.int 5)])]),
  .expr (.puts [(.call "bounded" [(.int 10), (.int 50)])]),
  .expr (.puts [(.call "bounded" [(.int 70), (.int 50)])]),
  .expr (.puts [(.call "round_gap" [(.int 1234)])]),
  .expr (.puts [(.call "round_gap" [(.int (-1200))])]),
  .expr (.puts [(.send (.int 1234) "floor" [(.int (-2))])]),
  .expr (.puts [(.send (.int (-1234)) "truncate" [(.int (-2))])])]

end SpinelSem.FromRuby.BlockReturnSearch

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.BlockReturnSearch.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def each_below(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «each_below» (call : Callee) : RubyM Value := do
  let _ ← assign "i" (← lit 0)
  let _ ← whileM (do binop .lt (← var "i") (← var "n")) (do
    let _ ← yieldM [← var "i"]
    assign "i" (← binop .add (← var "i") (← lit 1))
  )
  var "n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «each_below_eq» (call : Callee) : denote call BlockReturnSearch.«each_below».body = «each_below» call := by
  simp only [BlockReturnSearch.«each_below», «each_below», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def index_of(xs, t)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `t`）。 -/
def «index_of» (call : Callee) : RubyM Value := do
  let _ ← callBlockM call "each_below" [← dispatch call (← var "xs") "size" []] (blockM ["i"] ["i"] (do
    if (← binop .eq (← dispatch call (← var "xs") "[]" [← var "i"]) (← var "t")).truthy then
      returnM (← var "i")
    else
      pure .nil
  ))
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «index_of_eq» (call : Callee) : denote call BlockReturnSearch.«index_of».body = «index_of» call := by
  simp only [BlockReturnSearch.«index_of», «index_of», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def apply_plus1(n, &b)` を翻訳した Lean のコード（引数はローカル変数 `n`, `b`）。 -/
def «apply_plus1» (call : Callee) : RubyM Value := do
  binop .add (← dispatch call (← var "b") "call" [← var "n"]) (← lit 1)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «apply_plus1_eq» (call : Callee) : denote call BlockReturnSearch.«apply_plus1».body = «apply_plus1» call := by
  simp only [BlockReturnSearch.«apply_plus1», «apply_plus1», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def bounded(x, cap)` を翻訳した Lean のコード（引数はローカル変数 `x`, `cap`）。 -/
def «bounded» (call : Callee) : RubyM Value := do
  callProcM call "apply_plus1" [← var "x"] (← procM false ["y"] ["cap"] (.seq (.ite (.binop .gt (.var "y") (.cvar "cap")) (.brk (.cvar "cap")) .nil) (.binop .mul (.var "y") (.int 2)))) true

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «bounded_eq» (call : Callee) : denote call BlockReturnSearch.«bounded».body = «bounded» call := by
  simp only [BlockReturnSearch.«bounded», «bounded», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def round_gap(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «round_gap» (call : Callee) : RubyM Value := do
  binop .sub (← dispatch call (← var "n") "ceil" [← lit (-2)]) (← dispatch call (← var "n") "floor" [← lit (-2)])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «round_gap_eq» (call : Callee) : denote call BlockReturnSearch.«round_gap».body = «round_gap» call := by
  simp only [BlockReturnSearch.«round_gap», «round_gap», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.BlockReturnSearch.Code
