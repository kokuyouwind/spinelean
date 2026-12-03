-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/enum_with_index.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EnumWithIndex

open SpinelSem

/-- `def weighted_sum(xs)` -/
def «weighted_sum» : MethodDef where
  name := "weighted_sum"
  params := ["xs"]
  body := (.seq (.assign "e" (.send (.send (.var "xs") "each" []) "with_index" [(.int 1)])) (.seq (.assign "t" (.int 0)) (.seq (.callBlock "%loop" [] [] ["pair"] (.seq (.assign "pair" (.send (.var "e") "next" [])) (.assign "t" (.binop .add (.var "t") (.binop .mul (.send (.var "pair") "[]" [(.int 0)]) (.send (.var "pair") "[]" [(.int 1)])))))) (.var "t"))))

/-- `def char_positions(s)` -/
def «char_positions» : MethodDef where
  name := "char_positions"
  params := ["s"]
  body := (.seq (.assign "e" (.send (.send (.var "s") "each_char" []) "with_index" [])) (.seq (.assign "r" (.arr [])) (.seq (.callBlock "%loop" [] [] ["pair"] (.seq (.assign "pair" (.send (.var "e") "next" [])) (.send (.var "r") "<<" [(.send (.var "pair") "[]" [(.int 1)])]))) (.var "r"))))

/-- `tests/programs/enum_with_index.rb` のプログラム全体。 -/
def program : Program := [
  .defn «weighted_sum»,
  .defn «char_positions»,
  .expr (.pOut [(.call "weighted_sum" [(.arr [(.int 3), (.int 1), (.int 4)])])]),
  .expr (.pOut [(.call "weighted_sum" [(.arr [])])]),
  .expr (.pOut [(.call "weighted_sum" [(.arr [(.int 5), (.int (-2))])])]),
  .expr (.pOut [(.call "char_positions" [(.str "abc")])]),
  .expr (.pOut [(.call "char_positions" [(.str "")])])]

end SpinelSem.FromRuby.EnumWithIndex

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EnumWithIndex.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def weighted_sum(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «weighted_sum» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← dispatch call (← var "xs") "each" []) "with_index" [← lit 1])
  let _ ← assign "t" (← lit 0)
  let _ ← callBlockM call "%loop" [] (blockM [] ["pair"] (do
    let _ ← assign "pair" (← dispatch call (← var "e") "next" [])
    assign "t" (← binop .add (← var "t") (← binop .mul (← dispatch call (← var "pair") "[]" [← lit 0]) (← dispatch call (← var "pair") "[]" [← lit 1])))
  ))
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «weighted_sum_eq» (call : Callee) : denote call EnumWithIndex.«weighted_sum».body = «weighted_sum» call := by
  simp only [EnumWithIndex.«weighted_sum», «weighted_sum», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def char_positions(s)` を翻訳した Lean のコード（引数はローカル変数 `s`）。 -/
def «char_positions» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← dispatch call (← var "s") "each_char" []) "with_index" [])
  let _ ← assign "r" (← arrLit [])
  let _ ← callBlockM call "%loop" [] (blockM [] ["pair"] (do
    let _ ← assign "pair" (← dispatch call (← var "e") "next" [])
    dispatch call (← var "r") "<<" [← dispatch call (← var "pair") "[]" [← lit 1]]
  ))
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «char_positions_eq» (call : Callee) : denote call EnumWithIndex.«char_positions».body = «char_positions» call := by
  simp only [EnumWithIndex.«char_positions», «char_positions», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.EnumWithIndex.Code
