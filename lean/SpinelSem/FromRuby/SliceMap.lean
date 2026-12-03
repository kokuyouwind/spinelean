-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/slice_map.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.SliceMap

open SpinelSem

/-- `def run_lengths(xs)` -/
def «run_lengths» : MethodDef where
  name := "run_lengths"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%chunk_while_e" [(.procLit false ["a", "b"] [] (.binop .eq (.var "a") (.var "b")))]) "map" [] ["r"] ["r"] (.send (.var "r") "size" []))

/-- `def long_ascents(xs)` -/
def «long_ascents» : MethodDef where
  name := "long_ascents"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%slice_when_e" [(.procLit false ["a", "b"] [] (.binop .le (.var "b") (.var "a")))]) "select" [] ["r"] ["r"] (.binop .ge (.send (.var "r") "size" []) (.int 2)))

/-- `def repeated_runs(xs)` -/
def «repeated_runs» : MethodDef where
  name := "repeated_runs"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%chunk_while_e" [(.procLit false ["a", "b"] [] (.binop .eq (.var "a") (.var "b")))]) "reject" [] ["r"] ["r"] (.binop .lt (.send (.var "r") "size" []) (.int 2)))

/-- `def ascents_of(xs)` -/
def «ascents_of» : MethodDef where
  name := "ascents_of"
  params := ["xs"]
  body := (.seq (.assign "e" (.send (.var "xs") "%slice_when_e" [(.procLit false ["a", "b"] [] (.binop .le (.var "b") (.var "a")))])) (.send (.var "e") "to_a" []))

/-- `def repeat_counts(xs)` -/
def «repeat_counts» : MethodDef where
  name := "repeat_counts"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%chunk_while_e" [(.procLit false ["a", "b"] [] (.binop .eq (.var "a") (.var "b")))]) "filter_map" [] ["r"] ["r"] (.ite (.binop .ge (.send (.var "r") "size" []) (.int 2)) (.send (.var "r") "size" []) .nil))

/-- `tests/programs/slice_map.rb` のプログラム全体。 -/
def program : Program := [
  .defn «run_lengths»,
  .defn «long_ascents»,
  .defn «repeated_runs»,
  .defn «ascents_of»,
  .defn «repeat_counts»,
  .expr (.pOut [(.call "run_lengths" [(.arr [(.int 1), (.int 1), (.int 2), (.int 3), (.int 3), (.int 3)])])]),
  .expr (.pOut [(.call "run_lengths" [(.arr [])])]),
  .expr (.pOut [(.call "long_ascents" [(.arr [(.int 3), (.int 1), (.int 2), (.int 5), (.int 4), (.int 6), (.int 0)])])]),
  .expr (.pOut [(.call "repeated_runs" [(.arr [(.int 7), (.int 7), (.int 8), (.int 9), (.int 9), (.int 9), (.int 1)])])]),
  .expr (.pOut [(.call "ascents_of" [(.arr [(.int 5), (.int 1), (.int 2), (.int 2), (.int 3)])])]),
  .expr (.pOut [(.call "repeat_counts" [(.arr [(.int 4), (.int 4), (.int 4), (.int 5), (.int 6), (.int 6)])])]),
  .expr (.pOut [(.sendBlock (.send (.arr [(.int 1), (.int 2), (.int 3), (.int 5), (.int 6)]) "%slice_when_e" [(.procLit false ["a", "b"] [] (.binop .ne (.var "b") (.binop .add (.var "a") (.int 1))))]) "filter_map" [] ["r"] ["r"] (.ite (.binop .gt (.send (.var "r") "size" []) (.int 1)) (.send (.var "r") "first" []) .nil))]),
  .expr (.pOut [(.sendBlock (.send (.arr [(.int 1), (.int 1), (.int 2), (.int 3), (.int 3)]) "%chunk_e" [(.procLit false ["x"] [] (.send (.var "x") "odd?" []))]) "filter_map" [] ["k", "v"] ["k", "v"] (.ite (.var "k") (.send (.var "v") "size" []) .nil))])]

end SpinelSem.FromRuby.SliceMap

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.SliceMap.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def run_lengths(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «run_lengths» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%chunk_while_e" [← procM false ["a", "b"] [] (.binop .eq (.var "a") (.var "b"))]) "map" [] (blockM ["r"] ["r"] (do
    dispatch call (← var "r") "size" []
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «run_lengths_eq» (call : Callee) : denote call SliceMap.«run_lengths».body = «run_lengths» call := by
  simp only [SliceMap.«run_lengths», «run_lengths», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def long_ascents(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «long_ascents» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%slice_when_e" [← procM false ["a", "b"] [] (.binop .le (.var "b") (.var "a"))]) "select" [] (blockM ["r"] ["r"] (do
    binop .ge (← dispatch call (← var "r") "size" []) (← lit 2)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «long_ascents_eq» (call : Callee) : denote call SliceMap.«long_ascents».body = «long_ascents» call := by
  simp only [SliceMap.«long_ascents», «long_ascents», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def repeated_runs(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «repeated_runs» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%chunk_while_e" [← procM false ["a", "b"] [] (.binop .eq (.var "a") (.var "b"))]) "reject" [] (blockM ["r"] ["r"] (do
    binop .lt (← dispatch call (← var "r") "size" []) (← lit 2)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «repeated_runs_eq» (call : Callee) : denote call SliceMap.«repeated_runs».body = «repeated_runs» call := by
  simp only [SliceMap.«repeated_runs», «repeated_runs», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def ascents_of(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «ascents_of» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← var "xs") "%slice_when_e" [← procM false ["a", "b"] [] (.binop .le (.var "b") (.var "a"))])
  dispatch call (← var "e") "to_a" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ascents_of_eq» (call : Callee) : denote call SliceMap.«ascents_of».body = «ascents_of» call := by
  simp only [SliceMap.«ascents_of», «ascents_of», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def repeat_counts(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «repeat_counts» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%chunk_while_e" [← procM false ["a", "b"] [] (.binop .eq (.var "a") (.var "b"))]) "filter_map" [] (blockM ["r"] ["r"] (do
    if (← binop .ge (← dispatch call (← var "r") "size" []) (← lit 2)).truthy then
      dispatch call (← var "r") "size" []
    else
      pure .nil
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «repeat_counts_eq» (call : Callee) : denote call SliceMap.«repeat_counts».body = «repeat_counts» call := by
  simp only [SliceMap.«repeat_counts», «repeat_counts», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.SliceMap.Code
