-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/array_unshift_float.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArrayUnshiftFloat

open SpinelSem

/-- `def push_front(xs, v)` -/
def «push_front» : MethodDef where
  name := "push_front"
  params := ["xs", "v"]
  body := (.send (.var "xs") "unshift" [(.var "v")])

/-- `def insert_at(xs, i, v)` -/
def «insert_at» : MethodDef where
  name := "insert_at"
  params := ["xs", "i", "v"]
  body := (.send (.var "xs") "insert" [(.var "i"), (.var "v")])

/-- `def insert_sorted(xs, v)` -/
def «insert_sorted» : MethodDef where
  name := "insert_sorted"
  params := ["xs", "v"]
  body := (.seq (.assign "i" (.int 0)) (.seq (.whileLoop (.andOp (.binop .lt (.var "i") (.send (.var "xs") "length" [])) (.binop .lt (.send (.var "xs") "[]" [(.var "i")]) (.var "v"))) (.assign "i" (.binop .add (.var "i") (.int 1)))) (.send (.var "xs") "insert" [(.var "i"), (.var "v")])))

/-- `def dedup_f(xs)` -/
def «dedup_f» : MethodDef where
  name := "dedup_f"
  params := ["xs"]
  body := (.send (.var "xs") "uniq" [])

/-- `def drop_f(xs, ys)` -/
def «drop_f» : MethodDef where
  name := "drop_f"
  params := ["xs", "ys"]
  body := (.binop .sub (.var "xs") (.var "ys"))

/-- `def remove_f(xs, v)` -/
def «remove_f» : MethodDef where
  name := "remove_f"
  params := ["xs", "v"]
  body := (.send (.var "xs") "delete" [(.var "v")])

/-- `tests/programs/array_unshift_float.rb` のプログラム全体。 -/
def program : Program := [
  .defn «push_front»,
  .defn «insert_at»,
  .defn «insert_sorted»,
  .defn «dedup_f»,
  .defn «drop_f»,
  .defn «remove_f»,
  .expr (.assign "a" (.arr [(.int 1), (.int 2), (.int 3)])),
  .expr (.pOut [(.call "push_front" [(.var "a"), (.int 0)])]),
  .expr (.pOut [(.var "a")]),
  .expr (.send (.var "a") "unshift" [(.int 7), (.int 8)]),
  .expr (.pOut [(.var "a")]),
  .expr (.send (.var "a") "unshift" []),
  .expr (.pOut [(.var "a")]),
  .expr (.pOut [(.send (.send (.var "a") "prepend" [(.int (-1))]) "length" [])]),
  .expr (.assign "b" (.arr [(.int 1), (.int 2), (.int 3)])),
  .expr (.pOut [(.call "insert_at" [(.var "b"), (.int 1), (.int 9)])]),
  .expr (.pOut [(.call "insert_at" [(.var "b"), (.int (-2)), (.int 5)])]),
  .expr (.pOut [(.call "insert_at" [(.var "b"), (.int (-1)), (.int 6)])]),
  .expr (.pOut [(.call "insert_at" [(.var "b"), (.int 8), (.int 4)])]),
  .expr (.send (.var "b") "insert" [(.int 2)]),
  .expr (.pOut [(.var "b")]),
  .expr (.send (.var "b") "insert" [(.int 0), (.int 10), (.int 11)]),
  .expr (.pOut [(.var "b")]),
  .expr (.rescue (.call "insert_at" [(.arr [(.int 1), (.int 2)]), (.int (-4)), (.int 0)]) [{ classes := ["IndexError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])]),
  .expr (.assign "c" (.arr [(.int 1), (.int 3), (.int 5), (.int 7)])),
  .expr (.pOut [(.call "insert_sorted" [(.var "c"), (.int 4)])]),
  .expr (.pOut [(.call "insert_sorted" [(.var "c"), (.int 0)])]),
  .expr (.pOut [(.call "insert_sorted" [(.var "c"), (.int 9)])]),
  .expr (.pOut [(.call "insert_sorted" [(.arr []), (.int 2)])]),
  .expr (.assign "f" (.arr [(.float 15 (-1)), (.float 20 (-1)), (.float 15 (-1)), (.float 25 (-2)), (.float 20 (-1))])),
  .expr (.pOut [(.call "dedup_f" [(.var "f")])]),
  .expr (.pOut [(.call "drop_f" [(.var "f"), (.arr [(.float 20 (-1)), (.float 30 (-1))])])]),
  .expr (.pOut [(.call "drop_f" [(.arr [(.float 10 (-1)), (.float 20 (-1))]), (.arr [(.int 1)])])]),
  .expr (.pOut [(.binop .sub (.arr [(.int 1), (.float 20 (-1)), (.int 3)]) (.arr [(.float 30 (-1)), (.float 20 (-1))]))]),
  .expr (.pOut [(.call "remove_f" [(.var "f"), (.float 15 (-1))])]),
  .expr (.pOut [(.var "f")]),
  .expr (.pOut [(.send (.arr [(.int 1), (.float 10 (-1)), (.int 2)]) "delete" [(.int 1)])]),
  .expr (.pOut [(.call "remove_f" [(.arr [(.float 10 (-1)), (.float 20 (-1))]), (.float 35 (-1))])]),
  .expr (.pOut [(.send (.arr [(.int 1), (.float 10 (-1)), (.float 25 (-1)), (.float 25 (-1))]) "uniq" [])]),
  .expr (.pOut [(.send (.arr [(.binop .add (.float 1 (-1)) (.float 2 (-1))), (.float 3 (-1)), (.float 30000000000000004 (-17))]) "uniq" [])]),
  .expr (.assign "h" (.hash [.nil])),
  .expr (.send (.var "h") "[]=" [(.float 15 (-1)), (.int 1)]),
  .expr (.send (.var "h") "[]=" [(.float 20 (-1)), (.int 2)]),
  .expr (.send (.var "h") "[]=" [(.float 15 (-1)), (.binop .add (.send (.var "h") "[]" [(.float 15 (-1))]) (.int 10))]),
  .expr (.send (.var "h") "[]=" [(.int 1), (.int 3)]),
  .expr (.pOut [(.var "h")]),
  .expr (.pOut [(.send (.var "h") "[]" [(.float 20 (-1))])]),
  .expr (.pOut [(.send (.var "h") "key?" [(.float 10 (-1))])]),
  .expr (.pOut [(.send (.arr [(.float 15 (-1)), (.float 25 (-1)), (.float 15 (-1))]) "tally" [])]),
  .expr (.pOut [(.sendBlock (.arr [(.float 125 (-2)), (.float 25 (-1)), (.float 375 (-2))]) "group_by" [] ["x"] ["x"] (.binop .gt (.var "x") (.float 20 (-1))))]),
  .expr (.pOut [(.sendBlock (.arr [(.int 1), (.int 2), (.int 3), (.int 4)]) "group_by" [] ["x"] ["x"] (.binop .div (.var "x") (.float 20 (-1))))]),
  .expr (.pOut [(.sendBlock (.arr [(.float 15 (-1)), (.float 25 (-1)), (.float 35 (-1))]) "uniq" [] ["x"] ["x"] (.send (.var "x") "floor" []))]),
  .expr (.pOut [(.sendBlock (.arr [(.int 1), (.int 2), (.int 3)]) "uniq" [] ["x"] ["x"] (.binop .mul (.var "x") (.float 5 (-1))))])]

end SpinelSem.FromRuby.ArrayUnshiftFloat

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArrayUnshiftFloat.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def push_front(xs, v)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `v`）。 -/
def «push_front» (call : Callee) : RubyM Value := do
  dispatch call (← var "xs") "unshift" [← var "v"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «push_front_eq» (call : Callee) : denote call ArrayUnshiftFloat.«push_front».body = «push_front» call := by
  simp only [ArrayUnshiftFloat.«push_front», «push_front», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def insert_at(xs, i, v)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `i`, `v`）。 -/
def «insert_at» (call : Callee) : RubyM Value := do
  dispatch call (← var "xs") "insert" [← var "i", ← var "v"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «insert_at_eq» (call : Callee) : denote call ArrayUnshiftFloat.«insert_at».body = «insert_at» call := by
  simp only [ArrayUnshiftFloat.«insert_at», «insert_at», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def insert_sorted(xs, v)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `v`）。 -/
def «insert_sorted» (call : Callee) : RubyM Value := do
  let _ ← assign "i" (← lit 0)
  let _ ← whileM (do andM (do binop .lt (← var "i") (← dispatch call (← var "xs") "length" [])) (do binop .lt (← dispatch call (← var "xs") "[]" [← var "i"]) (← var "v"))) (do
    assign "i" (← binop .add (← var "i") (← lit 1))
  )
  dispatch call (← var "xs") "insert" [← var "i", ← var "v"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «insert_sorted_eq» (call : Callee) : denote call ArrayUnshiftFloat.«insert_sorted».body = «insert_sorted» call := by
  simp only [ArrayUnshiftFloat.«insert_sorted», «insert_sorted», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def dedup_f(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «dedup_f» (call : Callee) : RubyM Value := do
  dispatch call (← var "xs") "uniq" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «dedup_f_eq» (call : Callee) : denote call ArrayUnshiftFloat.«dedup_f».body = «dedup_f» call := by
  simp only [ArrayUnshiftFloat.«dedup_f», «dedup_f», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def drop_f(xs, ys)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `ys`）。 -/
def «drop_f» (call : Callee) : RubyM Value := do
  binop .sub (← var "xs") (← var "ys")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «drop_f_eq» (call : Callee) : denote call ArrayUnshiftFloat.«drop_f».body = «drop_f» call := by
  simp only [ArrayUnshiftFloat.«drop_f», «drop_f», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def remove_f(xs, v)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `v`）。 -/
def «remove_f» (call : Callee) : RubyM Value := do
  dispatch call (← var "xs") "delete" [← var "v"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «remove_f_eq» (call : Callee) : denote call ArrayUnshiftFloat.«remove_f».body = «remove_f» call := by
  simp only [ArrayUnshiftFloat.«remove_f», «remove_f», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.ArrayUnshiftFloat.Code
