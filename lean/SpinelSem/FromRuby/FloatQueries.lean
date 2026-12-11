-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/float_queries.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.FloatQueries

open SpinelSem

/-- `def sign_of(x)` -/
def «sign_of» : MethodDef where
  name := "sign_of"
  params := ["x"]
  body := (.ite (.send (.var "x") "nan?" []) .nil (.ite (.send (.var "x") "positive?" []) (.int 1) (.ite (.send (.var "x") "negative?" []) (.int (-1)) (.int 0))))

/-- `def kind(x)` -/
def «kind» : MethodDef where
  name := "kind"
  params := ["x"]
  body := (.ite (.send (.var "x") "finite?" []) (.sym "finite") (.ite (.send (.var "x") "nan?" []) (.sym "nan") (.sym "infinite")))

/-- `def safe_div(x, y)` -/
def «safe_div» : MethodDef where
  name := "safe_div"
  params := ["x", "y"]
  body := (.ite (.send (.var "y") "zero?" []) .nil (.send (.var "x") "div" [(.var "y")]))

/-- `tests/programs/float_queries.rb` のプログラム全体。 -/
def program : Program := [
  .defn «sign_of»,
  .defn «kind»,
  .defn «safe_div»,
  .expr (.pOut [(.call "sign_of" [(.neg (.float 25 (-1)))])]),
  .expr (.pOut [(.call "sign_of" [(.binop .div (.float 0 (-1)) (.int 0))])]),
  .expr (.pOut [(.call "kind" [(.binop .div (.float 10 (-1)) (.int 0))])]),
  .expr (.pOut [(.call "kind" [(.neg (.float 0 (-1)))])]),
  .expr (.pOut [(.call "safe_div" [(.float 75 (-1)), (.float 20 (-1))])]),
  .expr (.pOut [(.call "safe_div" [(.float 10 (-1)), (.neg (.float 0 (-1)))])])]

end SpinelSem.FromRuby.FloatQueries

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.FloatQueries.Code

open SpinelSem

/-- `def sign_of(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «sign_of» (call : Callee) : RubyM Value := do
  if (← dispatch call (← var "x") "nan?" []).truthy then
    pure .nil
  else
    if (← dispatch call (← var "x") "positive?" []).truthy then
      lit 1
    else
      if (← dispatch call (← var "x") "negative?" []).truthy then
        lit (-1)
      else
        lit 0

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «sign_of_eq» (call : Callee) : denote call FloatQueries.«sign_of».body = «sign_of» call := by
  simp only [FloatQueries.«sign_of», «sign_of», denote_unfold] <;> rfl

/-- `def kind(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «kind» (call : Callee) : RubyM Value := do
  if (← dispatch call (← var "x") "finite?" []).truthy then
    symLit "finite"
  else
    if (← dispatch call (← var "x") "nan?" []).truthy then
      symLit "nan"
    else
      symLit "infinite"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «kind_eq» (call : Callee) : denote call FloatQueries.«kind».body = «kind» call := by
  simp only [FloatQueries.«kind», «kind», denote_unfold] <;> rfl

/-- `def safe_div(x, y)` を翻訳した Lean のコード（引数はローカル変数 `x`, `y`）。 -/
def «safe_div» (call : Callee) : RubyM Value := do
  if (← dispatch call (← var "y") "zero?" []).truthy then
    pure .nil
  else
    dispatch call (← var "x") "div" [← var "y"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «safe_div_eq» (call : Callee) : denote call FloatQueries.«safe_div».body = «safe_div» call := by
  simp only [FloatQueries.«safe_div», «safe_div», denote_unfold] <;> rfl

end SpinelSem.FromRuby.FloatQueries.Code
