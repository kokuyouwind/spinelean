-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/stdin_strip_cr.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.Input

namespace SpinelSem.FromRuby.StdinStripCr

open SpinelSem

/-- `def __sr_get_char()` -/
def «__sr_get_char» : MethodDef where
  name := "__sr_get_char"
  params := []
  body := (.seq (.assign "s" (.send (.const "STDIN") "shift" [])) (.seq (.ite (.andOp (.notOp (.isA (.var "s") "NilClass")) (.binop .gt (.send (.var "s") "size" []) (.int 1))) (.seq (.send (.const "STDIN") "unshift" [(.send (.var "s") "[]" [(.int 1), (.send (.var "s") "size" [])])]) (.assign "s" (.send (.var "s") "[]" [(.int 0), (.int 1)]))) .nil) (.var "s")))

/-- `tests/programs/stdin_strip_cr.rb` のプログラム全体。`input` は、起動したときの外の入力（引数・標準入力・環境変数）。 -/
def programWith (input : ProgramInput) : Program := [
  .defn «__sr_get_char»,
  .expr (.seq (.constSet "STDIN" (.arr ((inputLines input.stdin).map .str))) (.whileLoop (.assign "c" (.call "__sr_get_char" [])) (.ite (.binop .eq (.var "c") (.str "\x0d")) .nil (.printOut [(.var "c")]))))]

/-- `tests/programs/stdin_strip_cr.rb` を、引数も標準入力も環境変数もなしで起動したときのプログラム全体。 -/
def program : Program := programWith {}

end SpinelSem.FromRuby.StdinStripCr

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.StdinStripCr.Code

open SpinelSem

/-- `def __sr_get_char()` を翻訳した Lean のコード（引数はローカル変数 ）。 -/
def «__sr_get_char» (call : Callee) : RubyM Value := do
  let _ ← assign "s" (← dispatch call (← constM "STDIN") "shift" [])
  let _ ← if (← andM (do notM (← isAM "NilClass" (← var "s"))) (do binop .gt (← dispatch call (← var "s") "size" []) (← lit 1))).truthy then (do
      let _ ← dispatch call (← constM "STDIN") "unshift" [← dispatch call (← var "s") "[]" [← lit 1, ← dispatch call (← var "s") "size" []]]
      assign "s" (← dispatch call (← var "s") "[]" [← lit 0, ← lit 1])
    ) else (do
      pure .nil
    )
  var "s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_get_char_eq» (call : Callee) : denote call StdinStripCr.«__sr_get_char».body = «__sr_get_char» call := by
  simp only [StdinStripCr.«__sr_get_char», «__sr_get_char», denote_unfold] <;> rfl

end SpinelSem.FromRuby.StdinStripCr.Code
