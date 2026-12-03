-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/array_shift_uniq.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArrayShiftUniq

open SpinelSem

/-- `def pop_front(xs)` -/
def «pop_front» : MethodDef where
  name := "pop_front"
  params := ["xs"]
  body := (.send (.var "xs") "shift" [])

/-- `def take_front(xs, n)` -/
def «take_front» : MethodDef where
  name := "take_front"
  params := ["xs", "n"]
  body := (.send (.var "xs") "shift" [(.var "n")])

/-- `def drain_sum(xs)` -/
def «drain_sum» : MethodDef where
  name := "drain_sum"
  params := ["xs"]
  body := (.seq (.assign "s" (.int 0)) (.seq (.whileLoop (.notOp (.send (.var "xs") "empty?" [])) (.assign "s" (.binop .add (.var "s") (.send (.var "xs") "shift" [])))) (.var "s")))

/-- `def dedup_mod3(xs)` -/
def «dedup_mod3» : MethodDef where
  name := "dedup_mod3"
  params := ["xs"]
  body := (.sendBlock (.var "xs") "uniq" [] ["x"] ["x"] (.binop .mod (.var "x") (.int 3)))

/-- `def remove_or(xs, v)` -/
def «remove_or» : MethodDef where
  name := "remove_or"
  params := ["xs", "v"]
  body := (.sendBlock (.var "xs") "delete" [(.var "v")] ["x"] ["x"] (.int (-1)))

/-- `tests/programs/array_shift_uniq.rb` のプログラム全体。 -/
def program : Program := [
  .defn «pop_front»,
  .defn «take_front»,
  .defn «drain_sum»,
  .defn «dedup_mod3»,
  .defn «remove_or»,
  .expr (.assign "a" (.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)])),
  .expr (.pOut [(.call "pop_front" [(.var "a")])]),
  .expr (.pOut [(.var "a")]),
  .expr (.assign "e" (.arr [])),
  .expr (.pOut [(.call "pop_front" [(.var "e")])]),
  .expr (.pOut [(.var "e")]),
  .expr (.assign "b" (.arr [(.int 1), (.int 2), (.int 3), (.int 4)])),
  .expr (.pOut [(.call "take_front" [(.var "b"), (.int 2)])]),
  .expr (.pOut [(.var "b")]),
  .expr (.pOut [(.call "take_front" [(.var "b"), (.int 5)])]),
  .expr (.pOut [(.var "b")]),
  .expr (.pOut [(.call "take_front" [(.var "b"), (.int 0)])]),
  .expr (.rescue (.call "take_front" [(.arr [(.int 1)]), (.int (-1))]) [{ classes := ["ArgumentError"], var := some (.var "ex") }] [(.pOut [(.send (.var "ex") "message" [])])]),
  .expr (.assign "q" (.arr [(.int 5), (.int 6), (.int 7)])),
  .expr (.pOut [(.call "drain_sum" [(.var "q")])]),
  .expr (.pOut [(.var "q")]),
  .expr (.pOut [(.call "drain_sum" [(.arr [])])]),
  .expr (.pOut [(.call "dedup_mod3" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5), (.int 9), (.int 2), (.int 6)])])]),
  .expr (.pOut [(.call "dedup_mod3" [(.arr [(.int 7)])])]),
  .expr (.pOut [(.call "dedup_mod3" [(.arr [])])]),
  .expr (.assign "c" (.arr [(.int 5), (.int 6), (.int 7), (.int 6)])),
  .expr (.pOut [(.call "remove_or" [(.var "c"), (.int 6)])]),
  .expr (.pOut [(.var "c")]),
  .expr (.pOut [(.call "remove_or" [(.var "c"), (.int 9)])]),
  .expr (.pOut [(.var "c")]),
  .expr (.assign "h" (.hash [.nil, .nil, (.int 1), (.bool true), (.int 2), (.bool false), (.int 3)])),
  .expr (.pOut [(.send (.var "h") "[]" [.nil])]),
  .expr (.pOut [(.send (.var "h") "[]" [(.bool true)])]),
  .expr (.pOut [(.send (.var "h") "[]" [(.bool false)])]),
  .expr (.pOut [(.send (.var "h") "key?" [.nil])]),
  .expr (.send (.var "h") "[]=" [.nil, (.int 5)]),
  .expr (.pOut [(.var "h")]),
  .expr (.pOut [(.send (.arr [.nil, (.bool true), (.bool false), .nil, (.int 1)]) "tally" [])]),
  .expr (.pOut [(.send (.arr [(.int 1), .nil, (.int 2), .nil, (.bool true), (.bool false), (.bool true)]) "uniq" [])]),
  .expr (.pOut [(.sendBlock (.arr [(.int 1), (.int 2), (.int 3), (.int 4)]) "group_by" [] ["x"] ["x"] (.send (.var "x") "even?" []))]),
  .expr (.pOut [(.sendBlock (.arr [(.int 1), (.int 2), (.int 3), (.int 4), (.int 5)]) "uniq" [] ["x"] ["x"] (.binop .gt (.var "x") (.int 2)))])]

end SpinelSem.FromRuby.ArrayShiftUniq

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArrayShiftUniq.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def pop_front(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «pop_front» (call : Callee) : RubyM Value := do
  dispatch call (← var "xs") "shift" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «pop_front_eq» (call : Callee) : denote call ArrayShiftUniq.«pop_front».body = «pop_front» call := by
  simp only [ArrayShiftUniq.«pop_front», «pop_front», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def take_front(xs, n)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `n`）。 -/
def «take_front» (call : Callee) : RubyM Value := do
  dispatch call (← var "xs") "shift" [← var "n"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «take_front_eq» (call : Callee) : denote call ArrayShiftUniq.«take_front».body = «take_front» call := by
  simp only [ArrayShiftUniq.«take_front», «take_front», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def drain_sum(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «drain_sum» (call : Callee) : RubyM Value := do
  let _ ← assign "s" (← lit 0)
  let _ ← whileM (do notM (← dispatch call (← var "xs") "empty?" [])) (do
    assign "s" (← binop .add (← var "s") (← dispatch call (← var "xs") "shift" []))
  )
  var "s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «drain_sum_eq» (call : Callee) : denote call ArrayShiftUniq.«drain_sum».body = «drain_sum» call := by
  simp only [ArrayShiftUniq.«drain_sum», «drain_sum», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def dedup_mod3(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «dedup_mod3» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "uniq" [] (blockM ["x"] ["x"] (do
    binop .mod (← var "x") (← lit 3)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «dedup_mod3_eq» (call : Callee) : denote call ArrayShiftUniq.«dedup_mod3».body = «dedup_mod3» call := by
  simp only [ArrayShiftUniq.«dedup_mod3», «dedup_mod3», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def remove_or(xs, v)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `v`）。 -/
def «remove_or» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "delete" [← var "v"] (blockM ["x"] ["x"] (do
    lit (-1)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «remove_or_eq» (call : Callee) : denote call ArrayShiftUniq.«remove_or».body = «remove_or» call := by
  simp only [ArrayShiftUniq.«remove_or», «remove_or», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.ArrayShiftUniq.Code
