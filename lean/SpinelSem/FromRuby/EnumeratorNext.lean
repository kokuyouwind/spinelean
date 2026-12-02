-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/enumerator_next.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EnumeratorNext

open SpinelSem

/-- `def merge(xs, ys)` -/
def «merge» : MethodDef where
  name := "merge"
  params := ["xs", "ys"]
  body := (.seq (.assign "a" (.send (.var "xs") "each" [])) (.seq (.assign "b" (.send (.var "ys") "each" [])) (.seq (.assign "out" (.arr [])) (.seq (.callBlock "%loop" [] [] [] (.ite (.binop .lt (.send (.var "b") "peek" []) (.send (.var "a") "peek" [])) (.send (.var "out") "<<" [(.send (.var "b") "next" [])]) (.send (.var "out") "<<" [(.send (.var "a") "next" [])]))) (.seq (.callBlock "%loop" [] [] [] (.send (.var "out") "<<" [(.send (.var "a") "next" [])])) (.seq (.callBlock "%loop" [] [] [] (.send (.var "out") "<<" [(.send (.var "b") "next" [])])) (.var "out")))))))

/-- `tests/programs/enumerator_next.rb` のプログラム全体。 -/
def program : Program := [
  .defn «merge»,
  .expr (.pOut [(.call "merge" [(.arr [(.int 1), (.int 4), (.int 9)]), (.arr [(.int 2), (.int 3), (.int 10), (.int 11)])])]),
  .expr (.pOut [(.call "merge" [(.arr []), (.arr [(.int 5), (.int 6)])])]),
  .expr (.assign "e" (.send (.send (.arr [(.str "red"), (.str "green"), (.str "blue")]) "each" []) "with_index" [(.int 1)])),
  .expr (.pOut [(.send (.var "e") "next" [])]),
  .expr (.pOut [(.send (.var "e") "next" [])]),
  .expr (.pOut [(.send (.send (.var "e") "rewind" []) "next" [])]),
  .expr (.assign "t" (.send (.int 3) "times" [])),
  .expr (.assign "total" (.int 0)),
  .expr (.callBlock "%loop" [] [] [] (.assign "total" (.binop .add (.var "total") (.binop .mul (.send (.var "t") "next" []) (.int 10))))),
  .expr (.pOut [(.var "total")]),
  .expr (.assign "s" (.send (.str "BalasRuby") "each_char" [])),
  .expr (.assign "first" (.str "")),
  .expr (.callBlock "%loop" [] [] ["c"] (.seq (.assign "c" (.send (.var "s") "next" [])) (.seq (.ite (.binop .eq (.var "c") (.str "R")) (.brk .nil) .nil) (.assign "first" (.binop .add (.var "first") (.var "c")))))),
  .expr (.puts [(.var "first")]),
  .expr (.assign "k" (.int 0)),
  .expr (.assign "found" (.callBlock "%loop_v" [] [] ["sq"] (.seq (.assign "k" (.binop .add (.var "k") (.int 1))) (.seq (.orOp (.var "sq") (.assign "sq" (.binop .mul (.var "k") (.var "k")))) (.ite (.binop .gt (.var "sq") (.int 20)) (.brk (.var "sq")) .nil))))),
  .expr (.pOut [(.var "found")]),
  .expr (.assign "z" (.send (.arr [(.int 7)]) "each" [])),
  .expr (.pOut [(.send (.var "z") "next" [])]),
  .expr (.rescue (.send (.var "z") "next" []) [{ classes := ["StopIteration"], var := some (.var "ex") }] [(.puts [(.send (.var "ex") "message" [])])])]

end SpinelSem.FromRuby.EnumeratorNext

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EnumeratorNext.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def merge(xs, ys)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `ys`）。 -/
def «merge» (call : Callee) : RubyM Value := do
  let _ ← assign "a" (← dispatch call (← var "xs") "each" [])
  let _ ← assign "b" (← dispatch call (← var "ys") "each" [])
  let _ ← assign "out" (← arrLit [])
  let _ ← callBlockM call "%loop" [] (blockM [] [] (do
    if (← binop .lt (← dispatch call (← var "b") "peek" []) (← dispatch call (← var "a") "peek" [])).truthy then
      dispatch call (← var "out") "<<" [← dispatch call (← var "b") "next" []]
    else
      dispatch call (← var "out") "<<" [← dispatch call (← var "a") "next" []]
  ))
  let _ ← callBlockM call "%loop" [] (blockM [] [] (do
    dispatch call (← var "out") "<<" [← dispatch call (← var "a") "next" []]
  ))
  let _ ← callBlockM call "%loop" [] (blockM [] [] (do
    dispatch call (← var "out") "<<" [← dispatch call (← var "b") "next" []]
  ))
  var "out"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «merge_eq» (call : Callee) : denote call EnumeratorNext.«merge».body = «merge» call := by
  simp only [EnumeratorNext.«merge», «merge», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.EnumeratorNext.Code
