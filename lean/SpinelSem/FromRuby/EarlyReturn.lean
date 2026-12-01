-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/early_return.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EarlyReturn

open SpinelSem

/-- `def sign(x)` -/
def «sign» : MethodDef where
  name := "sign"
  params := ["x"]
  body := (.seq (.ite (.binop .lt (.var "x") (.int 0)) (.ret (.int (-1))) .nil) (.seq (.ite (.binop .eq (.var "x") (.int 0)) (.ret (.int 0)) .nil) (.int 1)))

/-- `def double_positive(x)` -/
def «double_positive» : MethodDef where
  name := "double_positive"
  params := ["x"]
  body := (.seq (.ite (.binop .gt (.var "x") (.int 0)) .nil (.ret .nil)) (.binop .mul (.var "x") (.int 2)))

/-- `def isqrt(n)` -/
def «isqrt» : MethodDef where
  name := "isqrt"
  params := ["n"]
  body := (.seq (.assign "i" (.int 0)) (.whileLoop (.bool true) (.seq (.ite (.binop .gt (.binop .mul (.binop .add (.var "i") (.int 1)) (.binop .add (.var "i") (.int 1))) (.var "n")) (.ret (.var "i")) .nil) (.assign "i" (.binop .add (.var "i") (.int 1))))))

/-- `def first_multiple(a, b, k)` -/
def «first_multiple» : MethodDef where
  name := "first_multiple"
  params := ["a", "b", "k"]
  body := (.seq (.sendBlock (.range (.var "a") (.var "b") false) "each" [] ["i"] ["i"] (.ite (.binop .eq (.binop .mod (.var "i") (.var "k")) (.int 0)) (.ret (.var "i")) .nil)) .nil)

/-- `tests/programs/early_return.rb` のプログラム全体。 -/
def program : Program := [
  .defn «sign»,
  .defn «double_positive»,
  .defn «isqrt»,
  .defn «first_multiple»,
  .expr (.puts [(.call "sign" [(.int (-5))])]),
  .expr (.puts [(.call "sign" [(.int 0)])]),
  .expr (.puts [(.call "sign" [(.int 42)])]),
  .expr (.puts [(.call "double_positive" [(.int 7)])]),
  .expr (.puts [(.call "double_positive" [(.int (-7))])]),
  .expr (.puts [(.call "isqrt" [(.int 0)])]),
  .expr (.puts [(.call "isqrt" [(.int 15)])]),
  .expr (.puts [(.call "isqrt" [(.int 16)])]),
  .expr (.puts [(.call "isqrt" [(.int 1000000)])]),
  .expr (.puts [(.call "first_multiple" [(.int 10), (.int 20), (.int 7)])]),
  .expr (.puts [(.call "first_multiple" [(.int 1), (.int 5), (.int 6)])]),
  .expr (.puts [(.call "first_multiple" [(.int (-10)), (.int (-1)), (.int 4)])])]

end SpinelSem.FromRuby.EarlyReturn

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EarlyReturn.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def sign(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «sign» (call : Callee) : RubyM Value := do
  let _ ← if (← binop .lt (← var "x") (← lit 0)).truthy then (do
      returnM (← lit (-1))
    ) else (do
      pure .nil
    )
  let _ ← if (← binop .eq (← var "x") (← lit 0)).truthy then (do
      returnM (← lit 0)
    ) else (do
      pure .nil
    )
  lit 1

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «sign_eq» (call : Callee) : denote call EarlyReturn.«sign».body = «sign» call := by
  simp only [EarlyReturn.«sign», «sign», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def double_positive(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «double_positive» (call : Callee) : RubyM Value := do
  let _ ← if (← binop .gt (← var "x") (← lit 0)).truthy then (do
      pure .nil
    ) else (do
      returnM .nil
    )
  binop .mul (← var "x") (← lit 2)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «double_positive_eq» (call : Callee) : denote call EarlyReturn.«double_positive».body = «double_positive» call := by
  simp only [EarlyReturn.«double_positive», «double_positive», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def isqrt(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «isqrt» (call : Callee) : RubyM Value := do
  let _ ← assign "i" (← lit 0)
  whileM (do pure (.bool true)) (do
    let _ ← if (← binop .gt (← binop .mul (← binop .add (← var "i") (← lit 1)) (← binop .add (← var "i") (← lit 1))) (← var "n")).truthy then (do
        returnM (← var "i")
      ) else (do
        pure .nil
      )
    assign "i" (← binop .add (← var "i") (← lit 1))
  )

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «isqrt_eq» (call : Callee) : denote call EarlyReturn.«isqrt».body = «isqrt» call := by
  simp only [EarlyReturn.«isqrt», «isqrt», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def first_multiple(a, b, k)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`, `k`）。 -/
def «first_multiple» (call : Callee) : RubyM Value := do
  let _ ← sendBlock call (← rangeM false (← var "a") (← var "b")) "each" [] (blockM ["i"] ["i"] (do
    if (← binop .eq (← binop .mod (← var "i") (← var "k")) (← lit 0)).truthy then
      returnM (← var "i")
    else
      pure .nil
  ))
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «first_multiple_eq» (call : Callee) : denote call EarlyReturn.«first_multiple».body = «first_multiple» call := by
  simp only [EarlyReturn.«first_multiple», «first_multiple», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.EarlyReturn.Code
