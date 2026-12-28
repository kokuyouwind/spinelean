-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/parcel_postage.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ParcelPostage

open SpinelSem

/-- `def postage(grams)` -/
def «postage» : MethodDef where
  name := "postage"
  params := ["grams"]
  body := (.ite (.binop .gt (.var "grams") (.int 1000)) (.seq (.int 1000) (.raiseC "TypeError" (.str "exception class/object expected"))) (.binop .add (.binop .mul (.var "grams") (.int 3)) (.int 50)))

/-- `tests/programs/parcel_postage.rb` のプログラム全体。 -/
def program : Program := [
  .defn «postage»,
  .expr (.puts [(.call "postage" [(.int 20)])]),
  .expr (.rescue (.call "postage" [(.int 1001)]) [{ classes := ["TypeError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])])]

end SpinelSem.FromRuby.ParcelPostage

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ParcelPostage.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `def postage(grams)` を翻訳した Lean のコード（引数はローカル変数 `grams`）。 -/
def «postage» (call : Callee) : RubyM Value := do
  if (← binop .gt (← var "grams") (← lit 1000)).truthy then
    let _ ← lit 1000
    raiseCM "TypeError" (← strLit "exception class/object expected")
  else
    binop .add (← binop .mul (← var "grams") (← lit 3)) (← lit 50)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «postage_eq» (call : Callee) : denote call ParcelPostage.«postage».body = «postage» call := by
  simp only [ParcelPostage.«postage», «postage», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ParcelPostage.Code
