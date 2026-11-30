-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/binary_search.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.BinarySearch

open SpinelSem

/-- `def bsearch(a, x)` -/
def «bsearch» : MethodDef where
  name := "bsearch"
  params := ["a", "x"]
  body := (.seq (.assign "lo" (.int 0)) (.seq (.assign "hi" (.send (.var "a") "size" [])) (.seq (.whileLoop (.binop .lt (.var "lo") (.var "hi")) (.seq (.assign "mid" (.binop .div (.binop .add (.var "lo") (.var "hi")) (.int 2))) (.ite (.binop .lt (.send (.var "a") "[]" [(.var "mid")]) (.var "x")) (.assign "lo" (.binop .add (.var "mid") (.int 1))) (.assign "hi" (.var "mid"))))) (.ite (.binop .lt (.var "lo") (.send (.var "a") "size" [])) (.ite (.binop .eq (.send (.var "a") "[]" [(.var "lo")]) (.var "x")) (.var "lo") (.int (-1))) (.int (-1))))))

/-- `tests/programs/binary_search.rb` のプログラム全体。 -/
def program : Program := [
  .defn «bsearch»,
  .expr (.assign "a" (.arr [(.int 1), (.int 3), (.int 5), (.int 7), (.int 7), (.int 9), (.int 11)])),
  .expr (.puts [(.call "bsearch" [(.var "a"), (.int 7)])]),
  .expr (.puts [(.call "bsearch" [(.var "a"), (.int 1)])]),
  .expr (.puts [(.call "bsearch" [(.var "a"), (.int 11)])]),
  .expr (.puts [(.call "bsearch" [(.var "a"), (.int 4)])]),
  .expr (.puts [(.call "bsearch" [(.var "a"), (.int 12)])]),
  .expr (.puts [(.call "bsearch" [(.var "a"), (.int 0)])])]

end SpinelSem.FromRuby.BinarySearch

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.BinarySearch.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def bsearch(a, x)` を翻訳した Lean のコード（引数はローカル変数 `a`, `x`）。 -/
def «bsearch» (call : Callee) : RubyM Value := do
  let _ ← assign "lo" (← lit 0)
  let _ ← assign "hi" (← dispatch call (← var "a") "size" [])
  let _ ← whileM (do binop .lt (← var "lo") (← var "hi")) (do
    let _ ← assign "mid" (← binop .div (← binop .add (← var "lo") (← var "hi")) (← lit 2))
    if (← binop .lt (← dispatch call (← var "a") "[]" [← var "mid"]) (← var "x")).truthy then
      assign "lo" (← binop .add (← var "mid") (← lit 1))
    else
      assign "hi" (← var "mid")
  )
  if (← binop .lt (← var "lo") (← dispatch call (← var "a") "size" [])).truthy then
    if (← binop .eq (← dispatch call (← var "a") "[]" [← var "lo"]) (← var "x")).truthy then
      var "lo"
    else
      lit (-1)
  else
    lit (-1)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «bsearch_eq» (call : Callee) : denote call BinarySearch.«bsearch».body = «bsearch» call := by
  simp only [BinarySearch.«bsearch», «bsearch», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.BinarySearch.Code
