-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/enum_ext_sum.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EnumExtSum

open SpinelSem

/-- `def ext_sum(xs)` -/
def «ext_sum» : MethodDef where
  name := "ext_sum"
  params := ["xs"]
  body := (.seq (.assign "e" (.send (.var "xs") "each" [])) (.seq (.assign "t" (.int 0)) (.seq (.callBlock "%loop" [] [] [] (.assign "t" (.binop .add (.var "t") (.send (.var "e") "next" [])))) (.var "t"))))

/-- `tests/programs/enum_ext_sum.rb` のプログラム全体。 -/
def program : Program := [
  .defn «ext_sum»,
  .expr (.pOut [(.call "ext_sum" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)])])]),
  .expr (.pOut [(.call "ext_sum" [(.arr [])])]),
  .expr (.pOut [(.call "ext_sum" [(.arr [(.int (-7)), (.int 10)])])])]

end SpinelSem.FromRuby.EnumExtSum

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EnumExtSum.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def ext_sum(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «ext_sum» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← var "xs") "each" [])
  let _ ← assign "t" (← lit 0)
  let _ ← callBlockM call "%loop" [] (blockM [] [] (do
    assign "t" (← binop .add (← var "t") (← dispatch call (← var "e") "next" []))
  ))
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ext_sum_eq» (call : Callee) : denote call EnumExtSum.«ext_sum».body = «ext_sum» call := by
  simp only [EnumExtSum.«ext_sum», «ext_sum», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.EnumExtSum.Code
