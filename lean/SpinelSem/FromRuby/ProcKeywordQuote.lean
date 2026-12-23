-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/proc_keyword_quote.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ProcKeywordQuote

open SpinelSem

/-- `def quote(price, percent)` -/
def «quote» : MethodDef where
  name := "quote"
  params := ["price", "percent"]
  body := (.seq (.assign "cut" (.procLit true ["base", "__sr_1"] [] (.seq (.assign "rate" (.ite (.send (.var "__sr_1") "key?" [(.sym "rate")]) (.send (.var "__sr_1") "[]" [(.sym "rate")]) (.int 10))) (.binop .div (.binop .mul (.var "base") (.var "rate")) (.int 100))))) (.binop .sub (.binop .sub (.var "price") (.send (.var "cut") "call" [(.var "price"), (.hash [.nil])])) (.send (.var "cut") "call" [(.var "price"), (.hash [.nil, (.sym "rate"), (.var "percent")])])))

/-- `tests/programs/proc_keyword_quote.rb` のプログラム全体。 -/
def program : Program := [
  .defn «quote»,
  .expr (.pOut [(.call "quote" [(.int 500), (.int 20)])]),
  .expr (.pOut [(.call "quote" [(.int 1999), (.int 5)])])]

end SpinelSem.FromRuby.ProcKeywordQuote

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ProcKeywordQuote.Code

open SpinelSem

/-- `def quote(price, percent)` を翻訳した Lean のコード（引数はローカル変数 `price`, `percent`）。 -/
def «quote» (call : Callee) : RubyM Value := do
  let _ ← assign "cut" (← procM true ["base", "__sr_1"] [] (.seq (.assign "rate" (.ite (.send (.var "__sr_1") "key?" [(.sym "rate")]) (.send (.var "__sr_1") "[]" [(.sym "rate")]) (.int 10))) (.binop .div (.binop .mul (.var "base") (.var "rate")) (.int 100))))
  binop .sub (← binop .sub (← var "price") (← dispatch call (← var "cut") "call" [← var "price", ← hashLit [.nil]])) (← dispatch call (← var "cut") "call" [← var "price", ← hashLit [.nil, ← symLit "rate", ← var "percent"]])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «quote_eq» (call : Callee) : denote call ProcKeywordQuote.«quote».body = «quote» call := by
  simp only [ProcKeywordQuote.«quote», «quote», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ProcKeywordQuote.Code
