-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/slice_index.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.SliceIndex

open SpinelSem

/-- `def show_steps(xs)` -/
def «show_steps» : MethodDef where
  name := "show_steps"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%chunk_while_e" [(.procLit false ["a", "b"] [] (.binop .eq (.var "b") (.binop .add (.var "a") (.int 1))))]) "each_with_index" [] ["r", "i"] ["r", "i"] (.puts [(.interp [(.var "i"), (.str ": "), (.send (.var "r") "first" []), (.str ".."), (.send (.var "r") "last" [])])]))

/-- `def show_rises(xs)` -/
def «show_rises» : MethodDef where
  name := "show_rises"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%slice_when_e" [(.procLit false ["a", "b"] [] (.binop .lt (.var "b") (.var "a")))]) "each_with_index" [] ["r", "i"] ["r", "i"] (.puts [(.interp [(.var "i"), (.str ": "), (.send (.var "r") "size" [])])]))

/-- `tests/programs/slice_index.rb` のプログラム全体。 -/
def program : Program := [
  .defn «show_steps»,
  .defn «show_rises»,
  .expr (.call "show_steps" [(.arr [(.int 1), (.int 2), (.int 3), (.int 5), (.int 6), (.int 9)])]),
  .expr (.call "show_steps" [(.arr [])]),
  .expr (.call "show_rises" [(.arr [(.int 1), (.int 4), (.int 2), (.int 3), (.int 5), (.int 0)])]),
  .expr (.call "show_rises" [(.arr [(.int 7)])])]

end SpinelSem.FromRuby.SliceIndex

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.SliceIndex.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def show_steps(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «show_steps» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%chunk_while_e" [← procM false ["a", "b"] [] (.binop .eq (.var "b") (.binop .add (.var "a") (.int 1)))]) "each_with_index" [] (blockM ["r", "i"] ["r", "i"] (do
    puts [← interp [← var "i", ← strLit ": ", ← dispatch call (← var "r") "first" [], ← strLit "..", ← dispatch call (← var "r") "last" []]]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «show_steps_eq» (call : Callee) : denote call SliceIndex.«show_steps».body = «show_steps» call := by
  simp only [SliceIndex.«show_steps», «show_steps», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def show_rises(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «show_rises» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%slice_when_e" [← procM false ["a", "b"] [] (.binop .lt (.var "b") (.var "a"))]) "each_with_index" [] (blockM ["r", "i"] ["r", "i"] (do
    puts [← interp [← var "i", ← strLit ": ", ← dispatch call (← var "r") "size" []]]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «show_rises_eq» (call : Callee) : denote call SliceIndex.«show_rises».body = «show_rises» call := by
  simp only [SliceIndex.«show_rises», «show_rises», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.SliceIndex.Code
