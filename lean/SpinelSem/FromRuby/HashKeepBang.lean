-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_keep_bang.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashKeepBang

open SpinelSem

/-- `def drop_sold_out(stock)` -/
def «drop_sold_out» : MethodDef where
  name := "drop_sold_out"
  params := ["stock"]
  body := (.sendBlock (.var "stock") "reject!" [] ["name", "n"] ["name", "n"] (.binop .eq (.var "n") (.int 0)))

/-- `def within_budget(prices, budget)` -/
def «within_budget» : MethodDef where
  name := "within_budget"
  params := ["prices", "budget"]
  body := (.sendBlock (.var "prices") "keep_if" [] ["name", "price"] ["name", "price"] (.binop .le (.var "price") (.var "budget")))

/-- `tests/programs/hash_keep_bang.rb` のプログラム全体。 -/
def program : Program := [
  .defn «drop_sold_out»,
  .defn «within_budget»,
  .expr (.assign "stock" (.hash [.nil, (.sym "apple"), (.int 3), (.sym "banana"), (.int 0), (.sym "cherry"), (.int 5), (.sym "date"), (.int 0)])),
  .expr (.pOut [(.call "drop_sold_out" [(.var "stock")]), (.var "stock")]),
  .expr (.pOut [(.call "drop_sold_out" [(.var "stock")])]),
  .expr (.assign "prices" (.hash [.nil, (.sym "pen"), (.int 120), (.sym "book"), (.int 980), (.sym "eraser"), (.int 80)])),
  .expr (.pOut [(.call "within_budget" [(.var "prices"), (.int 500)]), (.var "prices")]),
  .expr (.pOut [(.sendBlock (.var "prices") "select!" [] ["name", "price"] ["name", "price"] (.binop .gt (.var "price") (.int 100))), (.var "prices")]),
  .expr (.pOut [(.sendBlock (.var "prices") "filter!" [] ["name", "price"] ["name", "price"] (.binop .gt (.var "price") (.int 100)))]),
  .expr (.assign "seen" (.arr [])),
  .expr (.assign "h" (.hash [.nil, (.sym "a"), (.int 1), (.sym "b"), (.int 2), (.sym "c"), (.int 3)])),
  .expr (.sendBlock (.var "h") "delete_if" [] ["k", "v"] ["k", "v"] (.seq (.send (.var "seen") "<<" [(.send (.var "h") "size" [])]) (.send (.var "v") "odd?" []))),
  .expr (.pOut [(.var "h"), (.var "seen")]),
  .expr (.assign "h" (.hash [.nil, (.sym "a"), (.int 1), (.sym "b"), (.int 2), (.sym "c"), (.int 3)])),
  .expr (.pOut [(.sendBlock (.var "h") "delete_if" [] ["k", "v"] ["k", "v"] (.seq (.ite (.binop .eq (.var "v") (.int 2)) (.brk (.var "k")) .nil) (.bool true))), (.var "h")]),
  .expr (.rescue (.sendBlock (.var "h") "keep_if" [] ["k", "v"] ["k", "v"] (.send (.var "h") "[]=" [(.sym "z"), (.int 0)])) [{ classes := ["RuntimeError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])]),
  .expr (.assign "n" (.int 56)),
  .expr (.pOut [(.send (.var "n") "[]" [(.int 3), (.int 3)]), (.send (.var "n") "[]" [(.range (.int 3) (.int 5) false)]), (.send (.var "n") "[]" [(.range (.int 3) (.int 5) true)]), (.send (.var "n") "[]" [(.range (.int 4) .nil false)]), (.send (.var "n") "[]" [(.range (.int 5) (.int 2) false)])])]

end SpinelSem.FromRuby.HashKeepBang

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashKeepBang.Code

open SpinelSem

/-- `def drop_sold_out(stock)` を翻訳した Lean のコード（引数はローカル変数 `stock`）。 -/
def «drop_sold_out» (call : Callee) : RubyM Value := do
  sendBlock call (← var "stock") "reject!" [] (blockM ["name", "n"] ["name", "n"] (do
    binop .eq (← var "n") (← lit 0)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «drop_sold_out_eq» (call : Callee) : denote call HashKeepBang.«drop_sold_out».body = «drop_sold_out» call := by
  simp only [HashKeepBang.«drop_sold_out», «drop_sold_out», denote_unfold] <;> rfl

/-- `def within_budget(prices, budget)` を翻訳した Lean のコード（引数はローカル変数 `prices`, `budget`）。 -/
def «within_budget» (call : Callee) : RubyM Value := do
  sendBlock call (← var "prices") "keep_if" [] (blockM ["name", "price"] ["name", "price"] (do
    binop .le (← var "price") (← var "budget")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «within_budget_eq» (call : Callee) : denote call HashKeepBang.«within_budget».body = «within_budget» call := by
  simp only [HashKeepBang.«within_budget», «within_budget», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashKeepBang.Code
