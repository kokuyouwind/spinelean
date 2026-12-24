-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/price_table.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.PriceTable

open SpinelSem

/-- `def prices(names, table)` -/
def «prices» : MethodDef where
  name := "prices"
  params := ["names", "table"]
  body := (.seq (.assign "%bp1r" (.var "names")) (.seq (.assign "%bp1k" (.var "table")) (.ite (.notOp (.isA (.var "%bp1k") "Proc")) (.ite (.andOp (.isA (.var "%bp1k") "Hash") (.orOp (.orOp (.orOp (.isA (.var "%bp1r") "Array") (.isA (.var "%bp1r") "Range")) (.isA (.var "%bp1r") "Integer")) (.isA (.var "%bp1r") "String"))) (.sendBlock (.var "%bp1r") "map" [] ["%bp1x0"] ["%bp1x0", "__bp_x", "__bp_y"] (.send (.var "%bp1k") "[]" [(.var "%bp1x0")])) (.ite (.andOp (.isA (.var "%bp1k") "NilClass") (.orOp (.orOp (.orOp (.orOp (.isA (.var "%bp1r") "Array") (.isA (.var "%bp1r") "Range")) (.isA (.var "%bp1r") "Integer")) (.isA (.var "%bp1r") "String")) (.isA (.var "%bp1r") "Hash"))) (.send (.var "%bp1r") "map" []) (.sendProc (.var "%bp1r") "map" [] (.var "%bp1k")))) (.ite (.orOp (.orOp (.orOp (.isA (.var "%bp1r") "Array") (.isA (.var "%bp1r") "Range")) (.isA (.var "%bp1r") "Integer")) (.isA (.var "%bp1r") "String")) (.sendBlock (.var "%bp1r") "map" [] ["%bp1x0"] ["%bp1x0"] (.send (.var "%bp1k") "call" [(.var "%bp1x0")])) (.ite (.andOp (.isA (.var "%bp1r") "Hash") (.notOp (.send (.var "%bp1k") "lambda?" []))) (.sendBlock (.var "%bp1r") "map" [] ["%bp1x0"] ["%bp1x0"] (.send (.var "%bp1k") "call" [(.var "%bp1x0")])) (.sendProc (.var "%bp1r") "map" [] (.var "%bp1k")))))))

/-- `tests/programs/price_table.rb` のプログラム全体。 -/
def program : Program := [
  .defn «prices»,
  .expr (.assign "menu" (.hash [.nil, (.str "tea"), (.int 120), (.str "milk"), (.int 80)])),
  .expr (.pOut [(.call "prices" [(.arr [(.str "milk"), (.str "tea"), (.str "milk")]), (.var "menu")])]),
  .expr (.pOut [(.call "prices" [(.arr [(.str "tea"), (.str "beer")]), (.var "menu")])]),
  .expr (.pOut [(.call "prices" [(.arr []), (.var "menu")])])]

end SpinelSem.FromRuby.PriceTable

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.PriceTable.Code

open SpinelSem

/-- `def prices(names, table)` を翻訳した Lean のコード（引数はローカル変数 `names`, `table`）。 -/
def «prices» (call : Callee) : RubyM Value := do
  let _ ← assign "%bp1r" (← var "names")
  let _ ← assign "%bp1k" (← var "table")
  if (← notM (← isAM "Proc" (← var "%bp1k"))).truthy then
    if (← andM (do isAM "Hash" (← var "%bp1k")) (do orM (do orM (do orM (do isAM "Array" (← var "%bp1r")) (do isAM "Range" (← var "%bp1r"))) (do isAM "Integer" (← var "%bp1r"))) (do isAM "String" (← var "%bp1r")))).truthy then
      sendBlock call (← var "%bp1r") "map" [] (blockM ["%bp1x0"] ["%bp1x0", "__bp_x", "__bp_y"] (do
        dispatch call (← var "%bp1k") "[]" [← var "%bp1x0"]
      ))
    else
      if (← andM (do isAM "NilClass" (← var "%bp1k")) (do orM (do orM (do orM (do orM (do isAM "Array" (← var "%bp1r")) (do isAM "Range" (← var "%bp1r"))) (do isAM "Integer" (← var "%bp1r"))) (do isAM "String" (← var "%bp1r"))) (do isAM "Hash" (← var "%bp1r")))).truthy then
        dispatch call (← var "%bp1r") "map" []
      else
        sendProcM call (← var "%bp1r") "map" [] (← var "%bp1k")
  else
    if (← orM (do orM (do orM (do isAM "Array" (← var "%bp1r")) (do isAM "Range" (← var "%bp1r"))) (do isAM "Integer" (← var "%bp1r"))) (do isAM "String" (← var "%bp1r"))).truthy then
      sendBlock call (← var "%bp1r") "map" [] (blockM ["%bp1x0"] ["%bp1x0"] (do
        dispatch call (← var "%bp1k") "call" [← var "%bp1x0"]
      ))
    else
      if (← andM (do isAM "Hash" (← var "%bp1r")) (do notM (← dispatch call (← var "%bp1k") "lambda?" []))).truthy then
        sendBlock call (← var "%bp1r") "map" [] (blockM ["%bp1x0"] ["%bp1x0"] (do
          dispatch call (← var "%bp1k") "call" [← var "%bp1x0"]
        ))
      else
        sendProcM call (← var "%bp1r") "map" [] (← var "%bp1k")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «prices_eq» (call : Callee) : denote call PriceTable.«prices».body = «prices» call := by
  simp only [PriceTable.«prices», «prices», denote_unfold] <;> rfl

end SpinelSem.FromRuby.PriceTable.Code
