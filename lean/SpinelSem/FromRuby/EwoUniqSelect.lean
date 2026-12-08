-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/ewo_uniq_select.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EwoUniqSelect

open SpinelSem

/-- `def ewo_uniq_gt(xs, k)` -/
def «ewo_uniq_gt» : MethodDef where
  name := "ewo_uniq_gt"
  params := ["xs", "k"]
  body := (.send (.sendBlock (.send (.var "xs") "each_with_object" [(.var "k")]) "uniq" [] ["x", "m"] ["x", "m"] (.binop .gt (.var "x") (.var "m"))) "size" [])

/-- `def range_ewo_uniq(lo, up, k)` -/
def «range_ewo_uniq» : MethodDef where
  name := "range_ewo_uniq"
  params := ["lo", "up", "k"]
  body := (.send (.sendBlock (.send (.range (.var "lo") (.var "up") false) "each_with_object" [(.var "k")]) "uniq" [] ["x", "m"] ["x", "m"] (.binop .gt (.var "x") (.var "m"))) "size" [])

/-- `def ewo_select_gt(xs, k)` -/
def «ewo_select_gt» : MethodDef where
  name := "ewo_select_gt"
  params := ["xs", "k"]
  body := (.sendBlock (.send (.var "xs") "each_with_object" [(.var "k")]) "select" [] ["x", "m"] ["x", "m"] (.binop .gt (.var "x") (.var "m")))

/-- `def range_ewo_select(lo, up, k)` -/
def «range_ewo_select» : MethodDef where
  name := "range_ewo_select"
  params := ["lo", "up", "k"]
  body := (.sendBlock (.send (.range (.var "lo") (.var "up") false) "each_with_object" [(.var "k")]) "select" [] ["x", "m"] ["x", "m"] (.binop .gt (.var "x") (.var "m")))

/-- `def range_each_uniq(lo, up, k)` -/
def «range_each_uniq» : MethodDef where
  name := "range_each_uniq"
  params := ["lo", "up", "k"]
  body := (.send (.sendBlock (.send (.range (.var "lo") (.var "up") false) "each" []) "uniq" [] ["x"] ["x"] (.binop .gt (.var "x") (.var "k"))) "size" [])

/-- `tests/programs/ewo_uniq_select.rb` のプログラム全体。 -/
def program : Program := [
  .defn «ewo_uniq_gt»,
  .defn «range_ewo_uniq»,
  .defn «ewo_select_gt»,
  .defn «range_ewo_select»,
  .defn «range_each_uniq»,
  .expr (.puts [(.call "ewo_uniq_gt" [(.arr [(.int 1), (.int 5), (.int 3), (.int 4)]), (.int 3)])]),
  .expr (.puts [(.call "ewo_uniq_gt" [(.arr [(.int 1), (.int 2)]), (.int 3)])]),
  .expr (.puts [(.call "ewo_uniq_gt" [(.arr []), (.int 0)])]),
  .expr (.puts [(.call "range_ewo_uniq" [(.int 1), (.int 6), (.int 3)])]),
  .expr (.puts [(.call "range_ewo_uniq" [(.int 5), (.int 2), (.int 0)])]),
  .expr (.pOut [(.call "ewo_select_gt" [(.arr [(.int 1), (.int 5), (.int 3), (.int 4)]), (.int 3)])]),
  .expr (.pOut [(.call "ewo_select_gt" [(.arr []), (.int 0)])]),
  .expr (.pOut [(.call "range_ewo_select" [(.int 1), (.int 6), (.int 3)])]),
  .expr (.pOut [(.call "range_ewo_select" [(.int 1), (.int 6), (.int 9)])]),
  .expr (.puts [(.call "range_each_uniq" [(.int 1), (.int 6), (.int 3)])]),
  .expr (.puts [(.call "range_each_uniq" [(.int 1), (.int 6), (.int 9)])]),
  .expr (.puts [(.call "range_each_uniq" [(.int 5), (.int 2), (.int 0)])])]

end SpinelSem.FromRuby.EwoUniqSelect

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EwoUniqSelect.Code

open SpinelSem

/-- `def ewo_uniq_gt(xs, k)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `k`）。 -/
def «ewo_uniq_gt» (call : Callee) : RubyM Value := do
  dispatch call (← sendBlock call (← dispatch call (← var "xs") "each_with_object" [← var "k"]) "uniq" [] (blockM ["x", "m"] ["x", "m"] (do
    binop .gt (← var "x") (← var "m")
  ))) "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ewo_uniq_gt_eq» (call : Callee) : denote call EwoUniqSelect.«ewo_uniq_gt».body = «ewo_uniq_gt» call := by
  simp only [EwoUniqSelect.«ewo_uniq_gt», «ewo_uniq_gt», denote_unfold] <;> rfl

/-- `def range_ewo_uniq(lo, up, k)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `up`, `k`）。 -/
def «range_ewo_uniq» (call : Callee) : RubyM Value := do
  dispatch call (← sendBlock call (← dispatch call (← rangeM false (← var "lo") (← var "up")) "each_with_object" [← var "k"]) "uniq" [] (blockM ["x", "m"] ["x", "m"] (do
    binop .gt (← var "x") (← var "m")
  ))) "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_ewo_uniq_eq» (call : Callee) : denote call EwoUniqSelect.«range_ewo_uniq».body = «range_ewo_uniq» call := by
  simp only [EwoUniqSelect.«range_ewo_uniq», «range_ewo_uniq», denote_unfold] <;> rfl

/-- `def ewo_select_gt(xs, k)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `k`）。 -/
def «ewo_select_gt» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "each_with_object" [← var "k"]) "select" [] (blockM ["x", "m"] ["x", "m"] (do
    binop .gt (← var "x") (← var "m")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ewo_select_gt_eq» (call : Callee) : denote call EwoUniqSelect.«ewo_select_gt».body = «ewo_select_gt» call := by
  simp only [EwoUniqSelect.«ewo_select_gt», «ewo_select_gt», denote_unfold] <;> rfl

/-- `def range_ewo_select(lo, up, k)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `up`, `k`）。 -/
def «range_ewo_select» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← rangeM false (← var "lo") (← var "up")) "each_with_object" [← var "k"]) "select" [] (blockM ["x", "m"] ["x", "m"] (do
    binop .gt (← var "x") (← var "m")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_ewo_select_eq» (call : Callee) : denote call EwoUniqSelect.«range_ewo_select».body = «range_ewo_select» call := by
  simp only [EwoUniqSelect.«range_ewo_select», «range_ewo_select», denote_unfold] <;> rfl

/-- `def range_each_uniq(lo, up, k)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `up`, `k`）。 -/
def «range_each_uniq» (call : Callee) : RubyM Value := do
  dispatch call (← sendBlock call (← dispatch call (← rangeM false (← var "lo") (← var "up")) "each" []) "uniq" [] (blockM ["x"] ["x"] (do
    binop .gt (← var "x") (← var "k")
  ))) "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_each_uniq_eq» (call : Callee) : denote call EwoUniqSelect.«range_each_uniq».body = «range_each_uniq» call := by
  simp only [EwoUniqSelect.«range_each_uniq», «range_each_uniq», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EwoUniqSelect.Code
