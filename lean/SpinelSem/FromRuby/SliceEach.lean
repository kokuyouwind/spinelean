-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/slice_each.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.SliceEach

open SpinelSem

/-- `def count_equal_runs(xs)` -/
def «count_equal_runs» : MethodDef where
  name := "count_equal_runs"
  params := ["xs"]
  body := (.seq (.assign "n" (.int 0)) (.seq (.sendBlock (.send (.var "xs") "%chunk_while_e" [(.procLit false ["a", "b"] [] (.binop .eq (.var "a") (.var "b")))]) "each" [] ["_r"] ["_r"] (.assign "n" (.binop .add (.var "n") (.int 1)))) (.var "n")))

/-- `def total_slice_size(xs)` -/
def «total_slice_size» : MethodDef where
  name := "total_slice_size"
  params := ["xs"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.sendBlock (.send (.var "xs") "%slice_when_e" [(.procLit false ["a", "b"] [] (.binop .lt (.var "b") (.var "a")))]) "each" [] ["r"] ["r"] (.assign "t" (.binop .add (.var "t") (.send (.var "r") "size" [])))) (.var "t")))

/-- `def longest_ascending(xs)` -/
def «longest_ascending» : MethodDef where
  name := "longest_ascending"
  params := ["xs"]
  body := (.seq (.assign "best" (.int 0)) (.seq (.sendBlock (.send (.var "xs") "%slice_when_e" [(.procLit false ["a", "b"] [] (.binop .le (.var "b") (.var "a")))]) "each" [] ["r"] ["r"] (.ite (.binop .gt (.send (.var "r") "size" []) (.var "best")) (.assign "best" (.send (.var "r") "size" [])) .nil)) (.var "best")))

/-- `tests/programs/slice_each.rb` のプログラム全体。 -/
def program : Program := [
  .defn «count_equal_runs»,
  .defn «total_slice_size»,
  .defn «longest_ascending»,
  .expr (.pOut [(.call "count_equal_runs" [(.arr [(.int 1), (.int 1), (.int 2), (.int 3), (.int 3), (.int 3), (.int 1)])])]),
  .expr (.pOut [(.call "count_equal_runs" [(.arr [])])]),
  .expr (.pOut [(.call "total_slice_size" [(.arr [(.int 5), (.int 1), (.int 2), (.int 9), (.int 3), (.int 4)])])]),
  .expr (.pOut [(.call "total_slice_size" [(.arr [])])]),
  .expr (.pOut [(.call "longest_ascending" [(.arr [(.int 3), (.int 1), (.int 2), (.int 5), (.int 4), (.int 6), (.int 7), (.int 8), (.int 0)])])]),
  .expr (.pOut [(.call "longest_ascending" [(.arr [(.int 2), (.int 2), (.int 2)])])]),
  .expr (.assign "e" (.send (.arr [(.int 4), (.int 3), (.int 3), (.int 7), (.int 8), (.int 8)]) "%slice_when_e" [(.procLit false ["a", "b"] [] (.binop .ne (.var "a") (.var "b")))])),
  .expr (.sendBlock (.var "e") "each" [] ["r"] ["r"] (.puts [(.send (.var "r") "inspect" [])])),
  .expr (.pOut [(.sendBlock (.var "e") "map" [] ["r"] ["r"] (.binop .mul (.send (.var "r") "first" []) (.send (.var "r") "size" [])))]),
  .expr (.pOut [(.sendBlock (.send (.arr [(.int 1), (.int 2), (.int 4), (.int 9), (.int 10), (.int 11), (.int 12)]) "%chunk_while_e" [(.procLit false ["a", "b"] [] (.binop .eq (.var "b") (.binop .add (.var "a") (.int 1))))]) "select" [] ["r"] ["r"] (.binop .gt (.send (.var "r") "size" []) (.int 1)))])]

end SpinelSem.FromRuby.SliceEach

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.SliceEach.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def count_equal_runs(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «count_equal_runs» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← lit 0)
  let _ ← sendBlock call (← dispatch call (← var "xs") "%chunk_while_e" [← procM false ["a", "b"] [] (.binop .eq (.var "a") (.var "b"))]) "each" [] (blockM ["_r"] ["_r"] (do
    assign "n" (← binop .add (← var "n") (← lit 1))
  ))
  var "n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «count_equal_runs_eq» (call : Callee) : denote call SliceEach.«count_equal_runs».body = «count_equal_runs» call := by
  simp only [SliceEach.«count_equal_runs», «count_equal_runs», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def total_slice_size(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «total_slice_size» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← sendBlock call (← dispatch call (← var "xs") "%slice_when_e" [← procM false ["a", "b"] [] (.binop .lt (.var "b") (.var "a"))]) "each" [] (blockM ["r"] ["r"] (do
    assign "t" (← binop .add (← var "t") (← dispatch call (← var "r") "size" []))
  ))
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «total_slice_size_eq» (call : Callee) : denote call SliceEach.«total_slice_size».body = «total_slice_size» call := by
  simp only [SliceEach.«total_slice_size», «total_slice_size», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def longest_ascending(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «longest_ascending» (call : Callee) : RubyM Value := do
  let _ ← assign "best" (← lit 0)
  let _ ← sendBlock call (← dispatch call (← var "xs") "%slice_when_e" [← procM false ["a", "b"] [] (.binop .le (.var "b") (.var "a"))]) "each" [] (blockM ["r"] ["r"] (do
    if (← binop .gt (← dispatch call (← var "r") "size" []) (← var "best")).truthy then
      assign "best" (← dispatch call (← var "r") "size" [])
    else
      pure .nil
  ))
  var "best"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «longest_ascending_eq» (call : Callee) : denote call SliceEach.«longest_ascending».body = «longest_ascending» call := by
  simp only [SliceEach.«longest_ascending», «longest_ascending», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.SliceEach.Code
