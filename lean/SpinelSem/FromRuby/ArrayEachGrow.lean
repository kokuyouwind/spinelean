-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/array_each_grow.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArrayEachGrow

open SpinelSem

/-- `def echo_upto(xs, m)` -/
def «echo_upto» : MethodDef where
  name := "echo_upto"
  params := ["xs", "m"]
  body := (.seq (.assign "c" (.int 0)) (.seq (.sendBlock (.var "xs") "each" [] ["x"] ["x"] (.seq (.assign "c" (.binop .add (.var "c") (.int 1))) (.ite (.binop .lt (.send (.var "xs") "size" []) (.var "m")) (.send (.var "xs") "<<" [(.var "x")]) .nil))) (.var "c")))

/-- `def echo_forever(xs)` -/
def «echo_forever» : MethodDef where
  name := "echo_forever"
  params := ["xs"]
  body := (.seq (.assign "c" (.int 0)) (.seq (.sendBlock (.var "xs") "each" [] ["x"] ["x"] (.seq (.assign "c" (.binop .add (.var "c") (.int 1))) (.send (.var "xs") "<<" [(.var "x")]))) (.var "c")))

/-- `def cons_forever(xs, k)` -/
def «cons_forever» : MethodDef where
  name := "cons_forever"
  params := ["xs", "k"]
  body := (.seq (.sendBlock (.var "xs") "each_cons" [(.var "k")] ["w"] ["w"] (.send (.var "xs") "<<" [(.send (.var "w") "[]" [(.int 0)])])) (.var "xs"))

/-- `tests/programs/array_each_grow.rb` のプログラム全体。 -/
def program : Program := [
  .defn «echo_upto»,
  .defn «echo_forever»,
  .defn «cons_forever»,
  .expr (.assign "a" (.arr [(.int 1), (.int 2), (.int 3)])),
  .expr (.pOut [(.call "echo_upto" [(.var "a"), (.int 7)]), (.var "a")]),
  .expr (.assign "b" (.arr [(.sym "x")])),
  .expr (.pOut [(.call "echo_upto" [(.var "b"), (.int 4)]), (.var "b")]),
  .expr (.assign "d" (.arr [(.int 1), (.int 2), (.int 3), (.int 4), (.int 5)])),
  .expr (.pOut [(.call "echo_upto" [(.var "d"), (.int 3)]), (.var "d")]),
  .expr (.assign "e" (.arr [])),
  .expr (.pOut [(.call "echo_upto" [(.var "e"), (.int 3)]), (.var "e")]),
  .expr (.assign "f" (.arr [])),
  .expr (.pOut [(.call "echo_forever" [(.var "f")]), (.var "f")]),
  .expr (.pOut [(.call "cons_forever" [(.arr [(.int 1)]), (.int 2)]), (.call "cons_forever" [(.arr []), (.int 1)])])]

end SpinelSem.FromRuby.ArrayEachGrow

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArrayEachGrow.Code

open SpinelSem

/-- `def echo_upto(xs, m)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `m`）。 -/
def «echo_upto» (call : Callee) : RubyM Value := do
  let _ ← assign "c" (← lit 0)
  let _ ← sendBlock call (← var "xs") "each" [] (blockM ["x"] ["x"] (do
    let _ ← assign "c" (← binop .add (← var "c") (← lit 1))
    if (← binop .lt (← dispatch call (← var "xs") "size" []) (← var "m")).truthy then
      dispatch call (← var "xs") "<<" [← var "x"]
    else
      pure .nil
  ))
  var "c"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «echo_upto_eq» (call : Callee) : denote call ArrayEachGrow.«echo_upto».body = «echo_upto» call := by
  simp only [ArrayEachGrow.«echo_upto», «echo_upto», denote_unfold] <;> rfl

/-- `def echo_forever(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «echo_forever» (call : Callee) : RubyM Value := do
  let _ ← assign "c" (← lit 0)
  let _ ← sendBlock call (← var "xs") "each" [] (blockM ["x"] ["x"] (do
    let _ ← assign "c" (← binop .add (← var "c") (← lit 1))
    dispatch call (← var "xs") "<<" [← var "x"]
  ))
  var "c"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «echo_forever_eq» (call : Callee) : denote call ArrayEachGrow.«echo_forever».body = «echo_forever» call := by
  simp only [ArrayEachGrow.«echo_forever», «echo_forever», denote_unfold] <;> rfl

/-- `def cons_forever(xs, k)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `k`）。 -/
def «cons_forever» (call : Callee) : RubyM Value := do
  let _ ← sendBlock call (← var "xs") "each_cons" [← var "k"] (blockM ["w"] ["w"] (do
    dispatch call (← var "xs") "<<" [← dispatch call (← var "w") "[]" [← lit 0]]
  ))
  var "xs"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «cons_forever_eq» (call : Callee) : denote call ArrayEachGrow.«cons_forever».body = «cons_forever» call := by
  simp only [ArrayEachGrow.«cons_forever», «cons_forever», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ArrayEachGrow.Code
