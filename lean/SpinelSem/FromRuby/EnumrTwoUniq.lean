-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/enumr_two_uniq.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EnumrTwoUniq

open SpinelSem

/-- `def ewi_uniq_mod(xs)` -/
def «ewi_uniq_mod» : MethodDef where
  name := "ewi_uniq_mod"
  params := ["xs"]
  body := (.send (.sendBlock (.send (.var "xs") "each_with_index" []) "uniq" [] ["x", "i"] ["x", "i"] (.binop .mod (.var "x") (.int 3))) "size" [])

/-- `def ewi_uniq_first(xs)` -/
def «ewi_uniq_first» : MethodDef where
  name := "ewi_uniq_first"
  params := ["xs"]
  body := (.send (.sendBlock (.send (.var "xs") "each_with_index" []) "uniq" [] ["x"] ["x"] (.var "x")) "size" [])

/-- `def range_ewi_uniq(lo, up)` -/
def «range_ewi_uniq» : MethodDef where
  name := "range_ewi_uniq"
  params := ["lo", "up"]
  body := (.send (.sendBlock (.send (.range (.var "lo") (.var "up") false) "each_with_index" []) "uniq" [] ["x", "i"] ["x", "i"] (.binop .mod (.var "x") (.int 3))) "size" [])

/-- `tests/programs/enumr_two_uniq.rb` のプログラム全体。 -/
def program : Program := [
  .defn «ewi_uniq_mod»,
  .defn «ewi_uniq_first»,
  .defn «range_ewi_uniq»,
  .expr (.puts [(.call "ewi_uniq_mod" [(.arr [(.int 4), (.int 7), (.int 5), (.int 2), (.int 9)])])]),
  .expr (.puts [(.call "ewi_uniq_mod" [(.arr [])])]),
  .expr (.puts [(.call "ewi_uniq_first" [(.arr [(.int 3), (.int 1), (.int 3), (.int 3), (.int 1)])])]),
  .expr (.pOut [(.sendBlock (.send (.arr [(.int 5), (.int 5), (.int 7)]) "each_with_index" []) "uniq" [] ["x", "i"] ["x", "i"] (.var "x"))]),
  .expr (.pOut [(.sendBlock (.send (.arr [(.int 5), (.int 6), (.int 7)]) "each_with_index" []) "uniq" [] ["x", "i"] ["x", "i"] (.binop .mod (.var "i") (.int 2)))]),
  .expr (.puts [(.call "range_ewi_uniq" [(.int 3), (.int 9)])]),
  .expr (.puts [(.call "range_ewi_uniq" [(.int 4), (.int 4)])])]

end SpinelSem.FromRuby.EnumrTwoUniq

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EnumrTwoUniq.Code

open SpinelSem

/-- `def ewi_uniq_mod(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «ewi_uniq_mod» (call : Callee) : RubyM Value := do
  dispatch call (← sendBlock call (← dispatch call (← var "xs") "each_with_index" []) "uniq" [] (blockM ["x", "i"] ["x", "i"] (do
    binop .mod (← var "x") (← lit 3)
  ))) "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ewi_uniq_mod_eq» (call : Callee) : denote call EnumrTwoUniq.«ewi_uniq_mod».body = «ewi_uniq_mod» call := by
  simp only [EnumrTwoUniq.«ewi_uniq_mod», «ewi_uniq_mod», denote_unfold] <;> rfl

/-- `def ewi_uniq_first(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «ewi_uniq_first» (call : Callee) : RubyM Value := do
  dispatch call (← sendBlock call (← dispatch call (← var "xs") "each_with_index" []) "uniq" [] (blockM ["x"] ["x"] (do
    var "x"
  ))) "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ewi_uniq_first_eq» (call : Callee) : denote call EnumrTwoUniq.«ewi_uniq_first».body = «ewi_uniq_first» call := by
  simp only [EnumrTwoUniq.«ewi_uniq_first», «ewi_uniq_first», denote_unfold] <;> rfl

/-- `def range_ewi_uniq(lo, up)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `up`）。 -/
def «range_ewi_uniq» (call : Callee) : RubyM Value := do
  dispatch call (← sendBlock call (← dispatch call (← rangeM false (← var "lo") (← var "up")) "each_with_index" []) "uniq" [] (blockM ["x", "i"] ["x", "i"] (do
    binop .mod (← var "x") (← lit 3)
  ))) "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_ewi_uniq_eq» (call : Callee) : denote call EnumrTwoUniq.«range_ewi_uniq».body = «range_ewi_uniq» call := by
  simp only [EnumrTwoUniq.«range_ewi_uniq», «range_ewi_uniq», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EnumrTwoUniq.Code
