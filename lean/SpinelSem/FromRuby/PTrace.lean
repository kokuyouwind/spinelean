-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/p_trace.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.PTrace

open SpinelSem

/-- `def tri(n)` -/
def «tri» : MethodDef where
  name := "tri"
  params := ["n"]
  body := (.ite (.binop .eq (.var "n") (.int 0)) (.int 0) (.pOut [(.binop .add (.var "n") (.call "tri" [(.binop .sub (.var "n") (.int 1))]))]))

/-- `tests/programs/p_trace.rb` のプログラム全体。 -/
def program : Program := [
  .defn «tri»,
  .expr (.puts [(.call "tri" [(.int 4)])]),
  .expr (.assign "pair" (.pOut [(.str "tri"), (.call "tri" [(.int 2)])])),
  .expr (.puts [(.send (.var "pair") "length" [])])]

end SpinelSem.FromRuby.PTrace

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.PTrace.Code

open SpinelSem

/-- `def tri(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «tri» (call : Callee) : RubyM Value := do
  if (← binop .eq (← var "n") (← lit 0)).truthy then
    lit 0
  else
    pM call [← binop .add (← var "n") (← call "tri" [← binop .sub (← var "n") (← lit 1)])]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «tri_eq» (call : Callee) : denote call PTrace.«tri».body = «tri» call := by
  simp only [PTrace.«tri», «tri», denote_unfold] <;> rfl

end SpinelSem.FromRuby.PTrace.Code
