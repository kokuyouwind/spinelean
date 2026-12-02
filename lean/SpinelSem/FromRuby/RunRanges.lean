-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/run_ranges.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RunRanges

open SpinelSem

/-- `def ranges(xs)` -/
def «ranges» : MethodDef where
  name := "ranges"
  params := ["xs"]
  body := (.sendBlock (.sendBlock (.var "xs") "%chunk_while" [] ["a", "b"] ["a", "b"] (.binop .eq (.var "b") (.binop .add (.var "a") (.int 1)))) "map" [] ["c"] ["c"] (.arr [(.send (.var "c") "first" []), (.send (.var "c") "last" [])]))

/-- `def show(xs)` -/
def «show» : MethodDef where
  name := "show"
  params := ["xs"]
  body := (.send (.sendBlock (.call "ranges" [(.var "xs")]) "map" [] ["a", "b"] ["a", "b"] (.ite (.binop .eq (.var "a") (.var "b")) (.send (.var "a") "to_s" []) (.interp [(.var "a"), (.str "-"), (.var "b")]))) "join" [(.str ",")])

/-- `tests/programs/run_ranges.rb` のプログラム全体。 -/
def program : Program := [
  .defn «ranges»,
  .defn «show»,
  .expr (.puts [(.call "show" [(.arr [(.int 1), (.int 2), (.int 3), (.int 5), (.int 7), (.int 8)])])]),
  .expr (.puts [(.call "show" [(.arr [(.int 4)])])]),
  .expr (.pOut [(.call "ranges" [(.arr [(.int 10), (.int 11), (.int 13)])])]),
  .expr (.assign "words" (.arr [(.str "pear"), (.str "fig"), (.str "apple")])),
  .expr (.pOut [(.send (.var "words") "minmax" [])]),
  .expr (.puts [(.send (.send (.var "words") "sort" []) "join" [(.str " ")])])]

end SpinelSem.FromRuby.RunRanges

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RunRanges.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def ranges(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «ranges» (call : Callee) : RubyM Value := do
  sendBlock call (← sendBlock call (← var "xs") "%chunk_while" [] (blockM ["a", "b"] ["a", "b"] (do
    binop .eq (← var "b") (← binop .add (← var "a") (← lit 1))
  ))) "map" [] (blockM ["c"] ["c"] (do
    arrLit [← dispatch call (← var "c") "first" [], ← dispatch call (← var "c") "last" []]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ranges_eq» (call : Callee) : denote call RunRanges.«ranges».body = «ranges» call := by
  simp only [RunRanges.«ranges», «ranges», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def show(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «show» (call : Callee) : RubyM Value := do
  dispatch call (← sendBlock call (← call "ranges" [← var "xs"]) "map" [] (blockM ["a", "b"] ["a", "b"] (do
    if (← binop .eq (← var "a") (← var "b")).truthy then
      dispatch call (← var "a") "to_s" []
    else
      interp [← var "a", ← strLit "-", ← var "b"]
  ))) "join" [← strLit ","]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «show_eq» (call : Callee) : denote call RunRanges.«show».body = «show» call := by
  simp only [RunRanges.«show», «show», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.RunRanges.Code
