-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/ewo_two_apply.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EwoTwoApply

open SpinelSem

/-- `def ewo_count_over(xs, k)` -/
def «ewo_count_over» : MethodDef where
  name := "ewo_count_over"
  params := ["xs", "k"]
  body := (.sendBlock (.send (.var "xs") "each_with_object" [(.var "k")]) "count" [] ["x", "m"] ["x", "m"] (.binop .gt (.var "x") (.var "m")))

/-- `def ewo_any_eq(xs, k)` -/
def «ewo_any_eq» : MethodDef where
  name := "ewo_any_eq"
  params := ["xs", "k"]
  body := (.sendBlock (.send (.var "xs") "each_with_object" [(.var "k")]) "any?" [] ["x", "m"] ["x", "m"] (.binop .eq (.var "x") (.var "m")))

/-- `def range_ewo_count(lo, up, k)` -/
def «range_ewo_count» : MethodDef where
  name := "range_ewo_count"
  params := ["lo", "up", "k"]
  body := (.sendBlock (.send (.range (.var "lo") (.var "up") false) "each_with_object" [(.var "k")]) "count" [] ["x", "m"] ["x", "m"] (.binop .gt (.var "x") (.var "m")))

/-- `def ewo_div(xs, d)` -/
def «ewo_div» : MethodDef where
  name := "ewo_div"
  params := ["xs", "d"]
  body := (.rescue (.sendBlock (.send (.var "xs") "each_with_object" [(.var "d")]) "map" [] ["x", "m"] ["x", "m"] (.binop .div (.var "x") (.var "m"))) [{ classes := ["ZeroDivisionError"], var := none }] [.nil])

/-- `tests/programs/ewo_two_apply.rb` のプログラム全体。 -/
def program : Program := [
  .defn «ewo_count_over»,
  .defn «ewo_any_eq»,
  .defn «range_ewo_count»,
  .defn «ewo_div»,
  .expr (.puts [(.call "ewo_count_over" [(.arr [(.int 1), (.int 5), (.int 3), (.int 4)]), (.int 3)])]),
  .expr (.puts [(.call "ewo_count_over" [(.arr []), (.int 0)])]),
  .expr (.pOut [(.call "ewo_any_eq" [(.arr [(.int 2), (.int 9)]), (.int 9)])]),
  .expr (.pOut [(.call "ewo_any_eq" [(.arr [(.int 2), (.int 9)]), (.int 4)])]),
  .expr (.puts [(.call "range_ewo_count" [(.int 1), (.int 6), (.int 3)])]),
  .expr (.puts [(.call "range_ewo_count" [(.int 5), (.int 2), (.int 0)])]),
  .expr (.pOut [(.call "ewo_div" [(.arr [(.int 7), (.int (-7)), (.int 9)]), (.int 2)])]),
  .expr (.pOut [(.call "ewo_div" [(.arr [(.int 1), (.int 2)]), (.int 0)])])]

end SpinelSem.FromRuby.EwoTwoApply

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EwoTwoApply.Code

open SpinelSem

/-- `def ewo_count_over(xs, k)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `k`）。 -/
def «ewo_count_over» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "each_with_object" [← var "k"]) "count" [] (blockM ["x", "m"] ["x", "m"] (do
    binop .gt (← var "x") (← var "m")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ewo_count_over_eq» (call : Callee) : denote call EwoTwoApply.«ewo_count_over».body = «ewo_count_over» call := by
  simp only [EwoTwoApply.«ewo_count_over», «ewo_count_over», denote_unfold] <;> rfl

/-- `def ewo_any_eq(xs, k)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `k`）。 -/
def «ewo_any_eq» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "each_with_object" [← var "k"]) "any?" [] (blockM ["x", "m"] ["x", "m"] (do
    binop .eq (← var "x") (← var "m")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ewo_any_eq_eq» (call : Callee) : denote call EwoTwoApply.«ewo_any_eq».body = «ewo_any_eq» call := by
  simp only [EwoTwoApply.«ewo_any_eq», «ewo_any_eq», denote_unfold] <;> rfl

/-- `def range_ewo_count(lo, up, k)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `up`, `k`）。 -/
def «range_ewo_count» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← rangeM false (← var "lo") (← var "up")) "each_with_object" [← var "k"]) "count" [] (blockM ["x", "m"] ["x", "m"] (do
    binop .gt (← var "x") (← var "m")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_ewo_count_eq» (call : Callee) : denote call EwoTwoApply.«range_ewo_count».body = «range_ewo_count» call := by
  simp only [EwoTwoApply.«range_ewo_count», «range_ewo_count», denote_unfold] <;> rfl

/-- `def ewo_div(xs, d)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `d`）。 -/
def «ewo_div» (call : Callee) : RubyM Value := do
  rescueM (do
    sendBlock call (← dispatch call (← var "xs") "each_with_object" [← var "d"]) "map" [] (blockM ["x", "m"] ["x", "m"] (do
      binop .div (← var "x") (← var "m")
    ))
  ) [{ classes := ["ZeroDivisionError"], var := none }] [
    (do
      pure .nil
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ewo_div_eq» (call : Callee) : denote call EwoTwoApply.«ewo_div».body = «ewo_div» call := by
  simp only [EwoTwoApply.«ewo_div», «ewo_div», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EwoTwoApply.Code
