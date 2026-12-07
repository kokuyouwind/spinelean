-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/global_var.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.GlobalVar

open SpinelSem

/-- `def tick()` -/
def «tick» : MethodDef where
  name := "tick"
  params := []
  body := (.send (.const "$count") "[]=" [(.int 0), (.binop .add (.send (.const "$count") "[]" [(.int 0)]) (.int 1))])

/-- `def total(xs)` -/
def «total» : MethodDef where
  name := "total"
  params := ["xs"]
  body := (.seq (.send (.const "$sum") "[]=" [(.int 0), (.int 0)]) (.seq (.sendBlock (.var "xs") "each" [] ["x"] ["x"] (.send (.const "$sum") "[]=" [(.int 0), (.binop .add (.send (.const "$sum") "[]" [(.int 0)]) (.var "x"))])) (.send (.const "$sum") "[]" [(.int 0)])))

/-- `class Logger` の `def log(msg)` -/
def Logger.«log» : MethodDef where
  name := "log"
  params := ["msg"]
  body := (.seq (.orOp (.send (.const "$log") "[]" [(.int 0)]) (.send (.const "$log") "[]=" [(.int 0), (.arr [])])) (.seq (.send (.send (.const "$log") "[]" [(.int 0)]) "push" [(.var "msg")]) (.send (.send (.const "$log") "[]" [(.int 0)]) "size" [])))

/-- `class Logger` -/
def «Logger» : ClassDef where
  name := "Logger"
  members := [.defn Logger.«log»]

/-- `tests/programs/global_var.rb` のプログラム全体。 -/
def program : Program := [
  .defn «tick»,
  .defn «total»,
  .classDef «Logger»,
  .expr (.seq (.constSet "$count" (.arr [.nil])) (.seq (.constSet "$sum" (.arr [.nil])) (.seq (.constSet "$log" (.arr [.nil])) (.seq (.constSet "$unset" (.arr [.nil])) (.seq (.constSet "$flag" (.arr [.nil])) (.pOut [(.send (.const "$unset") "[]" [(.int 0)])])))))),
  .expr (.send (.const "$count") "[]=" [(.int 0), (.int 0)]),
  .expr (.call "tick" []),
  .expr (.call "tick" []),
  .expr (.pOut [(.call "tick" [])]),
  .expr (.pOut [(.send (.const "$count") "[]" [(.int 0)])]),
  .expr (.pOut [(.call "total" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4)])])]),
  .expr (.pOut [(.send (.const "$sum") "[]" [(.int 0)])]),
  .expr (.assign "l" (.new "Logger" [])),
  .expr (.send (.var "l") "log" [(.str "a")]),
  .expr (.pOut [(.send (.var "l") "log" [(.str "b")])]),
  .expr (.pOut [(.send (.const "$log") "[]" [(.int 0)])]),
  .expr (.send (.const "$flag") "[]=" [(.int 0), (.bool true)]),
  .expr (.andOp (.send (.const "$flag") "[]" [(.int 0)]) (.send (.const "$flag") "[]=" [(.int 0), (.binop .gt (.send (.const "$count") "[]" [(.int 0)]) (.int 2))])),
  .expr (.pOut [(.send (.const "$flag") "[]" [(.int 0)])]),
  .expr (.send (.const "$count") "[]=" [(.int 0), (.binop .sub (.send (.const "$count") "[]" [(.int 0)]) (.int 10))]),
  .expr (.pOut [(.send (.const "$count") "[]" [(.int 0)])])]

end SpinelSem.FromRuby.GlobalVar

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.GlobalVar.Code

open SpinelSem

/-- `def tick()` を翻訳した Lean のコード（引数はローカル変数 ）。 -/
def «tick» (call : Callee) : RubyM Value := do
  dispatch call (← constM "$count") "[]=" [← lit 0, ← binop .add (← dispatch call (← constM "$count") "[]" [← lit 0]) (← lit 1)]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «tick_eq» (call : Callee) : denote call GlobalVar.«tick».body = «tick» call := by
  simp only [GlobalVar.«tick», «tick», denote_unfold] <;> rfl

/-- `def total(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «total» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← constM "$sum") "[]=" [← lit 0, ← lit 0]
  let _ ← sendBlock call (← var "xs") "each" [] (blockM ["x"] ["x"] (do
    dispatch call (← constM "$sum") "[]=" [← lit 0, ← binop .add (← dispatch call (← constM "$sum") "[]" [← lit 0]) (← var "x")]
  ))
  dispatch call (← constM "$sum") "[]" [← lit 0]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «total_eq» (call : Callee) : denote call GlobalVar.«total».body = «total» call := by
  simp only [GlobalVar.«total», «total», denote_unfold] <;> rfl

/-- `class Logger` の `def log(msg)` を翻訳した Lean のコード。 -/
def Logger.«log» (call : Callee) : RubyM Value := do
  let _ ← orM (do dispatch call (← constM "$log") "[]" [← lit 0]) (do dispatch call (← constM "$log") "[]=" [← lit 0, ← arrLit []])
  let _ ← dispatch call (← dispatch call (← constM "$log") "[]" [← lit 0]) "push" [← var "msg"]
  dispatch call (← dispatch call (← constM "$log") "[]" [← lit 0]) "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Logger.«log_eq» (call : Callee) : denote call GlobalVar.Logger.«log».body = Logger.«log» call := by
  simp only [GlobalVar.Logger.«log», Logger.«log», denote_unfold] <;> rfl

end SpinelSem.FromRuby.GlobalVar.Code
