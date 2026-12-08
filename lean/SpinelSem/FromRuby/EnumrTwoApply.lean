-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/enumr_two_apply.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EnumrTwoApply

open SpinelSem

/-- `def wi_count_fixed(xs, o)` -/
def «wi_count_fixed» : MethodDef where
  name := "wi_count_fixed"
  params := ["xs", "o"]
  body := (.sendBlock (.send (.send (.var "xs") "each" []) "with_index" [(.var "o")]) "count" [] ["x", "i"] ["x", "i"] (.binop .eq (.var "x") (.var "i")))

/-- `def wi_any_fixed(xs, o)` -/
def «wi_any_fixed» : MethodDef where
  name := "wi_any_fixed"
  params := ["xs", "o"]
  body := (.sendBlock (.send (.send (.var "xs") "each" []) "with_index" [(.var "o")]) "any?" [] ["x", "i"] ["x", "i"] (.binop .eq (.var "x") (.var "i")))

/-- `def range_ewi_count(lo, up, k)` -/
def «range_ewi_count» : MethodDef where
  name := "range_ewi_count"
  params := ["lo", "up", "k"]
  body := (.sendBlock (.send (.range (.var "lo") (.var "up") false) "each_with_index" []) "count" [] ["x", "i"] ["x", "i"] (.binop .gt (.var "x") (.var "k")))

/-- `tests/programs/enumr_two_apply.rb` のプログラム全体。 -/
def program : Program := [
  .defn «wi_count_fixed»,
  .defn «wi_any_fixed»,
  .defn «range_ewi_count»,
  .expr (.puts [(.call "wi_count_fixed" [(.arr [(.int 1), (.int 5), (.int 3), (.int 4)]), (.int 1)])]),
  .expr (.puts [(.call "wi_count_fixed" [(.arr [(.int 0), (.int 0)]), (.int 5)])]),
  .expr (.pOut [(.call "wi_any_fixed" [(.arr [(.int 2), (.int 9)]), (.int 2)])]),
  .expr (.pOut [(.call "wi_any_fixed" [(.arr []), (.int 0)])]),
  .expr (.puts [(.call "range_ewi_count" [(.int 1), (.int 6), (.int 3)])]),
  .expr (.puts [(.call "range_ewi_count" [(.int 5), (.int 2), (.int 0)])])]

end SpinelSem.FromRuby.EnumrTwoApply

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EnumrTwoApply.Code

open SpinelSem

/-- `def wi_count_fixed(xs, o)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `o`）。 -/
def «wi_count_fixed» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "xs") "each" []) "with_index" [← var "o"]) "count" [] (blockM ["x", "i"] ["x", "i"] (do
    binop .eq (← var "x") (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «wi_count_fixed_eq» (call : Callee) : denote call EnumrTwoApply.«wi_count_fixed».body = «wi_count_fixed» call := by
  simp only [EnumrTwoApply.«wi_count_fixed», «wi_count_fixed», denote_unfold] <;> rfl

/-- `def wi_any_fixed(xs, o)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `o`）。 -/
def «wi_any_fixed» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "xs") "each" []) "with_index" [← var "o"]) "any?" [] (blockM ["x", "i"] ["x", "i"] (do
    binop .eq (← var "x") (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «wi_any_fixed_eq» (call : Callee) : denote call EnumrTwoApply.«wi_any_fixed».body = «wi_any_fixed» call := by
  simp only [EnumrTwoApply.«wi_any_fixed», «wi_any_fixed», denote_unfold] <;> rfl

/-- `def range_ewi_count(lo, up, k)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `up`, `k`）。 -/
def «range_ewi_count» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← rangeM false (← var "lo") (← var "up")) "each_with_index" []) "count" [] (blockM ["x", "i"] ["x", "i"] (do
    binop .gt (← var "x") (← var "k")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_ewi_count_eq» (call : Callee) : denote call EnumrTwoApply.«range_ewi_count».body = «range_ewi_count» call := by
  simp only [EnumrTwoApply.«range_ewi_count», «range_ewi_count», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EnumrTwoApply.Code
