-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/slice_raise_rotate.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.SliceRaise

open SpinelSem

/-- `def run_sizes(xs)` -/
def «run_sizes» : MethodDef where
  name := "run_sizes"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%chunk_while_e" [(.procLit false ["a", "b"] [] (.seq (.ite (.binop .lt (.var "b") (.int 0)) (.raiseC "ArgumentError" (.str "negative")) .nil) (.binop .le (.var "a") (.var "b"))))]) "map" [] ["r"] ["r"] (.send (.var "r") "size" []))

/-- `def print_runs(xs)` -/
def «print_runs» : MethodDef where
  name := "print_runs"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%slice_when_e" [(.procLit false ["a", "b"] [] (.seq (.ite (.binop .lt (.var "b") (.int 0)) (.raiseC "ArgumentError" (.str "negative")) .nil) (.binop .lt (.var "b") (.var "a"))))]) "each" [] ["r"] ["r"] (.puts [(.send (.var "r") "sum" [])]))

/-- `def turn(xs, k)` -/
def «turn» : MethodDef where
  name := "turn"
  params := ["xs", "k"]
  body := (.send (.var "xs") "rotate" [(.var "k")])

/-- `def turn_back(xs, k)` -/
def «turn_back» : MethodDef where
  name := "turn_back"
  params := ["xs", "k"]
  body := (.seq (.assign "ys" (.send (.var "xs") "rotate" [(.var "k")])) (.seq (.send (.var "ys") "rotate!" [(.neg (.var "k"))]) (.var "ys")))

/-- `tests/programs/slice_raise_rotate.rb` のプログラム全体。 -/
def program : Program := [
  .defn «run_sizes»,
  .defn «print_runs»,
  .defn «turn»,
  .defn «turn_back»,
  .expr (.pOut [(.call "run_sizes" [(.arr [(.int 1), (.int 2), (.int 3), (.int 1), (.int 2)])])]),
  .expr (.pOut [(.call "run_sizes" [(.arr [(.int (-4)), (.int 1), (.int 1), (.int 0)])])]),
  .expr (.rescue (.pOut [(.call "run_sizes" [(.arr [(.int 1), (.int 2), (.int 0), (.int (-2)), (.int 5)])])]) [{ classes := ["ArgumentError"], var := some (.var "e") }] [(.puts [(.interp [(.str "error: "), (.send (.var "e") "message" [])])])]),
  .expr (.call "print_runs" [(.arr [(.int 3), (.int 1), (.int 2), (.int 5), (.int 4)])]),
  .expr (.pOut [(.call "turn" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4), (.int 5)]), (.int 2)])]),
  .expr (.pOut [(.call "turn" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4), (.int 5)]), (.int (-1))])]),
  .expr (.pOut [(.call "turn" [(.arr [(.int 1), (.int 2), (.int 3)]), (.int 9223372036854775807)])]),
  .expr (.pOut [(.call "turn" [(.arr []), (.int 3)])]),
  .expr (.pOut [(.call "turn_back" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4)]), (.int 7)])]),
  .expr (.assign "xs" (.arr [(.int 1), (.int 2), (.int 3)])),
  .expr (.pOut [(.send (.var "xs") "rotate!" [])]),
  .expr (.pOut [(.var "xs")]),
  .expr (.pOut [(.send (.var "xs") "rotate" [])]),
  .expr (.pOut [(.send (.arr [(.arr [(.int 1), (.int 2)]), (.arr [(.int 3)])]) "rotate" [(.int (-3))])])]

end SpinelSem.FromRuby.SliceRaise

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.SliceRaise.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def run_sizes(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «run_sizes» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%chunk_while_e" [← procM false ["a", "b"] [] (.seq (.ite (.binop .lt (.var "b") (.int 0)) (.raiseC "ArgumentError" (.str "negative")) .nil) (.binop .le (.var "a") (.var "b")))]) "map" [] (blockM ["r"] ["r"] (do
    dispatch call (← var "r") "size" []
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «run_sizes_eq» (call : Callee) : denote call SliceRaise.«run_sizes».body = «run_sizes» call := by
  simp only [SliceRaise.«run_sizes», «run_sizes», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def print_runs(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «print_runs» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%slice_when_e" [← procM false ["a", "b"] [] (.seq (.ite (.binop .lt (.var "b") (.int 0)) (.raiseC "ArgumentError" (.str "negative")) .nil) (.binop .lt (.var "b") (.var "a")))]) "each" [] (blockM ["r"] ["r"] (do
    puts [← dispatch call (← var "r") "sum" []]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «print_runs_eq» (call : Callee) : denote call SliceRaise.«print_runs».body = «print_runs» call := by
  simp only [SliceRaise.«print_runs», «print_runs», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def turn(xs, k)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `k`）。 -/
def «turn» (call : Callee) : RubyM Value := do
  dispatch call (← var "xs") "rotate" [← var "k"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «turn_eq» (call : Callee) : denote call SliceRaise.«turn».body = «turn» call := by
  simp only [SliceRaise.«turn», «turn», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def turn_back(xs, k)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `k`）。 -/
def «turn_back» (call : Callee) : RubyM Value := do
  let _ ← assign "ys" (← dispatch call (← var "xs") "rotate" [← var "k"])
  let _ ← dispatch call (← var "ys") "rotate!" [← neg (← var "k")]
  var "ys"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «turn_back_eq» (call : Callee) : denote call SliceRaise.«turn_back».body = «turn_back» call := by
  simp only [SliceRaise.«turn_back», «turn_back», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.SliceRaise.Code
