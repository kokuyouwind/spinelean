-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/quadruple_copy.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.QuadrupleCopy

open SpinelSem

/-- `def __sr_dup_of(x)` -/
def «__sr_dup_of» : MethodDef where
  name := "__sr_dup_of"
  params := ["x"]
  body := (.seq (.ite (.orOp (.orOp (.orOp (.orOp (.orOp (.isA (.var "x") "NilClass") (.isA (.var "x") "TrueClass")) (.isA (.var "x") "FalseClass")) (.isA (.var "x") "Numeric")) (.isA (.var "x") "Symbol")) (.isA (.var "x") "Proc")) (.ret (.var "x")) .nil) (.send (.var "x") "dup" []))

/-- `def quadruple(x)` -/
def «quadruple» : MethodDef where
  name := "quadruple"
  params := ["x"]
  body := (.seq (.assign "double" (.procLit false ["a"] [] (.binop .mul (.var "a") (.int 2)))) (.seq (.assign "copy" (.call "__sr_dup_of" [(.var "double")])) (.seq (.ite (.andOp (.isA (.var "copy") "NilClass") (.isA (.var "double") "NilClass")) (.ret (.int 0)) .nil) (.send (.var "copy") "call" [(.send (.var "double") "call" [(.var "x")])]))))

/-- `tests/programs/quadruple_copy.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__sr_dup_of»,
  .defn «quadruple»,
  .expr (.pOut [(.call "quadruple" [(.int 5)]), (.call "quadruple" [(.int (-3))])])]

end SpinelSem.FromRuby.QuadrupleCopy

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.QuadrupleCopy.Code

open SpinelSem

/-- `def __sr_dup_of(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «__sr_dup_of» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do orM (do orM (do orM (do orM (do isAM "NilClass" (← var "x")) (do isAM "TrueClass" (← var "x"))) (do isAM "FalseClass" (← var "x"))) (do isAM "Numeric" (← var "x"))) (do isAM "Symbol" (← var "x"))) (do isAM "Proc" (← var "x"))).truthy then (do
      returnM (← var "x")
    ) else (do
      pure .nil
    )
  dispatch call (← var "x") "dup" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_dup_of_eq» (call : Callee) : denote call QuadrupleCopy.«__sr_dup_of».body = «__sr_dup_of» call := by
  simp only [QuadrupleCopy.«__sr_dup_of», «__sr_dup_of», denote_unfold] <;> rfl

/-- `def quadruple(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «quadruple» (call : Callee) : RubyM Value := do
  let _ ← assign "double" (← procM false ["a"] [] (.binop .mul (.var "a") (.int 2)))
  let _ ← assign "copy" (← call "__sr_dup_of" [← var "double"])
  let _ ← if (← andM (do isAM "NilClass" (← var "copy")) (do isAM "NilClass" (← var "double"))).truthy then (do
      returnM (← lit 0)
    ) else (do
      pure .nil
    )
  dispatch call (← var "copy") "call" [← dispatch call (← var "double") "call" [← var "x"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «quadruple_eq» (call : Callee) : denote call QuadrupleCopy.«quadruple».body = «quadruple» call := by
  simp only [QuadrupleCopy.«quadruple», «quadruple», denote_unfold] <;> rfl

end SpinelSem.FromRuby.QuadrupleCopy.Code
