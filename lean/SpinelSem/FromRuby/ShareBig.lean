-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/share_big.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ShareBig

open SpinelSem

/-- `def share(total, holders)` -/
def «share» : MethodDef where
  name := "share"
  params := ["total", "holders"]
  body := (.rescue (.binop .div (.var "total") (.var "holders")) [{ classes := ["ZeroDivisionError"], var := none }] [(.int 0)])

/-- `tests/programs/share_big.rb` のプログラム全体。 -/
def program : Program := [
  .expr (.constSet "SUPPLY" (.int 18446744073709551616)),
  .defn «share»,
  .expr (.pOut [(.call "share" [(.const "SUPPLY"), (.int 4)])]),
  .expr (.pOut [(.call "share" [(.const "SUPPLY"), (.int 0)])]),
  .expr (.pOut [(.call "share" [(.int (-7)), (.int 2)])]),
  .expr (.pOut [(.call "share" [(.const "SUPPLY"), (.int 3)])])]

end SpinelSem.FromRuby.ShareBig

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ShareBig.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `def share(total, holders)` を翻訳した Lean のコード（引数はローカル変数 `total`, `holders`）。 -/
def «share» (call : Callee) : RubyM Value := do
  rescueM (do
    binop .div (← var "total") (← var "holders")
  ) [{ classes := ["ZeroDivisionError"], var := none }] [
    (do
      lit 0
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «share_eq» (call : Callee) : denote call ShareBig.«share».body = «share» call := by
  simp only [ShareBig.«share», «share», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ShareBig.Code
