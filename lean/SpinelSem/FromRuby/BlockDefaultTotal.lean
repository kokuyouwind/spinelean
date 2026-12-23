-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/block_default_total.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.BlockDefaultTotal

open SpinelSem

/-- `def total(items)` -/
def «total» : MethodDef where
  name := "total"
  params := ["items"]
  body := (.seq (.assign "sum" (.int 0)) (.seq (.sendBlock (.var "items") "each" [] ["__sr_1"] ["__sr_1", "__sr_2", "price", "count"] (.seq (.assign "__sr_2" (.ite (.isA (.var "__sr_1") "Array") (.var "__sr_1") (.arr [(.var "__sr_1")]))) (.seq (.assign "price" (.send (.var "__sr_2") "[]" [(.int 0)])) (.seq (.assign "count" (.ite (.binop .gt (.send (.var "__sr_2") "size" []) (.int 1)) (.send (.var "__sr_2") "[]" [(.int 1)]) (.int 1))) (.assign "sum" (.binop .add (.var "sum") (.binop .mul (.var "price") (.var "count")))))))) (.var "sum")))

/-- `tests/programs/block_default_total.rb` のプログラム全体。 -/
def program : Program := [
  .defn «total»,
  .expr (.pOut [(.call "total" [(.arr [(.arr [(.int 100), (.int 2)]), (.arr [(.int 50)]), (.arr [(.int 30), (.int 3)])])])]),
  .expr (.pOut [(.call "total" [(.arr [(.arr [(.int 120)])])])]),
  .expr (.pOut [(.call "total" [(.arr [])])])]

end SpinelSem.FromRuby.BlockDefaultTotal

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.BlockDefaultTotal.Code

open SpinelSem

/-- `def total(items)` を翻訳した Lean のコード（引数はローカル変数 `items`）。 -/
def «total» (call : Callee) : RubyM Value := do
  let _ ← assign "sum" (← lit 0)
  let _ ← sendBlock call (← var "items") "each" [] (blockM ["__sr_1"] ["__sr_1", "__sr_2", "price", "count"] (do
    let _ ← assign "__sr_2" (← (if (← isAM "Array" (← var "__sr_1")).truthy then (do var "__sr_1") else (do arrLit [← var "__sr_1"])))
    let _ ← assign "price" (← dispatch call (← var "__sr_2") "[]" [← lit 0])
    let _ ← assign "count" (← (if (← binop .gt (← dispatch call (← var "__sr_2") "size" []) (← lit 1)).truthy then (do dispatch call (← var "__sr_2") "[]" [← lit 1]) else (do lit 1)))
    assign "sum" (← binop .add (← var "sum") (← binop .mul (← var "price") (← var "count")))
  ))
  var "sum"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «total_eq» (call : Callee) : denote call BlockDefaultTotal.«total».body = «total» call := by
  simp only [BlockDefaultTotal.«total», «total», denote_unfold] <;> rfl

end SpinelSem.FromRuby.BlockDefaultTotal.Code
