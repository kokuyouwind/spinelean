-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/fizzbuzz.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.FizzBuzz

open SpinelSem

/-- `def fizzbuzz(i)` -/
def «fizzbuzz» : MethodDef where
  name := "fizzbuzz"
  params := ["i"]
  body := (.ite (.binop .eq (.binop .mod (.var "i") (.int 15)) (.int 0)) (.str "FizzBuzz") (.ite (.binop .eq (.binop .mod (.var "i") (.int 3)) (.int 0)) (.str "Fizz") (.ite (.binop .eq (.binop .mod (.var "i") (.int 5)) (.int 0)) (.str "Buzz") (.send (.var "i") "to_s" []))))

/-- `def fizzbuzz_upto(n)` -/
def «fizzbuzz_upto» : MethodDef where
  name := "fizzbuzz_upto"
  params := ["n"]
  body := (.seq (.assign "i" (.int 1)) (.whileLoop (.binop .le (.var "i") (.var "n")) (.seq (.puts [(.call "fizzbuzz" [(.var "i")])]) (.assign "i" (.binop .add (.var "i") (.int 1))))))

/-- `tests/programs/fizzbuzz.rb` のプログラム全体。 -/
def program : Program := [
  .defn «fizzbuzz»,
  .defn «fizzbuzz_upto»,
  .expr (.call "fizzbuzz_upto" [(.int 20)])]

end SpinelSem.FromRuby.FizzBuzz

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.FizzBuzz.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def fizzbuzz(i)` を翻訳した Lean のコード（引数はローカル変数 `i`）。 -/
def «fizzbuzz» (call : Callee) : RubyM Value := do
  if (← binop .eq (← binop .mod (← var "i") (← lit 15)) (← lit 0)).truthy then
    strLit "FizzBuzz"
  else
    if (← binop .eq (← binop .mod (← var "i") (← lit 3)) (← lit 0)).truthy then
      strLit "Fizz"
    else
      if (← binop .eq (← binop .mod (← var "i") (← lit 5)) (← lit 0)).truthy then
        strLit "Buzz"
      else
        dispatch call (← var "i") "to_s" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «fizzbuzz_eq» (call : Callee) : denote call FizzBuzz.«fizzbuzz».body = «fizzbuzz» call := by
  simp only [FizzBuzz.«fizzbuzz», «fizzbuzz», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def fizzbuzz_upto(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «fizzbuzz_upto» (call : Callee) : RubyM Value := do
  let _ ← assign "i" (← lit 1)
  whileM (do binop .le (← var "i") (← var "n")) (do
    let _ ← puts [← call "fizzbuzz" [← var "i"]]
    assign "i" (← binop .add (← var "i") (← lit 1))
  )

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «fizzbuzz_upto_eq» (call : Callee) : denote call FizzBuzz.«fizzbuzz_upto».body = «fizzbuzz_upto» call := by
  simp only [FizzBuzz.«fizzbuzz_upto», «fizzbuzz_upto», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.FizzBuzz.Code
