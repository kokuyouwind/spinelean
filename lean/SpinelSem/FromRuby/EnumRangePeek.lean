-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/enum_range_peek.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EnumRangePeek

open SpinelSem

/-- `def twice_sum(lo, hi)` -/
def «twice_sum» : MethodDef where
  name := "twice_sum"
  params := ["lo", "hi"]
  body := (.seq (.assign "e" (.send (.range (.var "lo") (.var "hi") false) "each" [])) (.seq (.assign "t" (.int 0)) (.seq (.callBlock "%loop" [] [] [] (.seq (.assign "t" (.binop .add (.var "t") (.send (.var "e") "peek" []))) (.send (.var "e") "next" []))) (.seq (.send (.var "e") "rewind" []) (.seq (.callBlock "%loop" [] [] [] (.assign "t" (.binop .add (.var "t") (.send (.var "e") "next" [])))) (.var "t"))))))

/-- `tests/programs/enum_range_peek.rb` のプログラム全体。 -/
def program : Program := [
  .defn «twice_sum»,
  .expr (.pOut [(.call "twice_sum" [(.int 1), (.int 4)])]),
  .expr (.pOut [(.call "twice_sum" [(.int 5), (.int 3)])]),
  .expr (.pOut [(.call "twice_sum" [(.int (-3)), (.int 1)])])]

end SpinelSem.FromRuby.EnumRangePeek

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EnumRangePeek.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def twice_sum(lo, hi)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`）。 -/
def «twice_sum» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each" [])
  let _ ← assign "t" (← lit 0)
  let _ ← callBlockM call "%loop" [] (blockM [] [] (do
    let _ ← assign "t" (← binop .add (← var "t") (← dispatch call (← var "e") "peek" []))
    dispatch call (← var "e") "next" []
  ))
  let _ ← dispatch call (← var "e") "rewind" []
  let _ ← callBlockM call "%loop" [] (blockM [] [] (do
    assign "t" (← binop .add (← var "t") (← dispatch call (← var "e") "next" []))
  ))
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «twice_sum_eq» (call : Callee) : denote call EnumRangePeek.«twice_sum».body = «twice_sum» call := by
  simp only [EnumRangePeek.«twice_sum», «twice_sum», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.EnumRangePeek.Code
