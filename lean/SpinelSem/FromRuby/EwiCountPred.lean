-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/ewi_count_pred.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EwiCountPred

open SpinelSem

/-- `def ewi_count_pos(xs)` -/
def «ewi_count_pos» : MethodDef where
  name := "ewi_count_pos"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "each_with_index" []) "count" [] ["x"] ["x"] (.binop .gt (.var "x") (.int 0)))

/-- `def ewi_count_fixed(xs)` -/
def «ewi_count_fixed» : MethodDef where
  name := "ewi_count_fixed"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "each_with_index" []) "count" [] ["x", "i"] ["x", "i"] (.binop .eq (.var "x") (.var "i")))

/-- `def ewi_any_fixed(xs)` -/
def «ewi_any_fixed» : MethodDef where
  name := "ewi_any_fixed"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "each_with_index" []) "any?" [] ["x", "i"] ["x", "i"] (.binop .eq (.var "x") (.var "i")))

/-- `def ewi_all_pos(xs)` -/
def «ewi_all_pos» : MethodDef where
  name := "ewi_all_pos"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "each_with_index" []) "all?" [] ["x"] ["x"] (.binop .gt (.var "x") (.int 0)))

/-- `def ewi_none_fixed(xs)` -/
def «ewi_none_fixed» : MethodDef where
  name := "ewi_none_fixed"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "each_with_index" []) "none?" [] ["x", "i"] ["x", "i"] (.binop .eq (.var "x") (.var "i")))

/-- `tests/programs/ewi_count_pred.rb` のプログラム全体。 -/
def program : Program := [
  .defn «ewi_count_pos»,
  .defn «ewi_count_fixed»,
  .defn «ewi_any_fixed»,
  .defn «ewi_all_pos»,
  .defn «ewi_none_fixed»,
  .expr (.pOut [(.call "ewi_count_pos" [(.arr [(.int 3), (.int (-1)), (.int 4), (.int 0), (.int 5)])])]),
  .expr (.pOut [(.call "ewi_count_pos" [(.arr [])])]),
  .expr (.pOut [(.call "ewi_count_fixed" [(.arr [(.int 0), (.int 5), (.int 2), (.int 3), (.int 9)])])]),
  .expr (.pOut [(.call "ewi_count_fixed" [(.arr [(.int 1), (.int 2)])])]),
  .expr (.pOut [(.call "ewi_any_fixed" [(.arr [(.int 4), (.int 1), (.int 7)])])]),
  .expr (.pOut [(.call "ewi_any_fixed" [(.arr [(.int 1), (.int 2), (.int 3)])])]),
  .expr (.pOut [(.call "ewi_any_fixed" [(.arr [])])]),
  .expr (.pOut [(.call "ewi_all_pos" [(.arr [(.int 3), (.int 1), (.int 4)])])]),
  .expr (.pOut [(.call "ewi_all_pos" [(.arr [(.int 3), (.int 0), (.int 4)])])]),
  .expr (.pOut [(.call "ewi_all_pos" [(.arr [])])]),
  .expr (.pOut [(.call "ewi_none_fixed" [(.arr [(.int 1), (.int 2), (.int 3)])])]),
  .expr (.pOut [(.call "ewi_none_fixed" [(.arr [(.int 5), (.int 1)])])])]

end SpinelSem.FromRuby.EwiCountPred

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EwiCountPred.Code

open SpinelSem

/-- `def ewi_count_pos(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «ewi_count_pos» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "each_with_index" []) "count" [] (blockM ["x"] ["x"] (do
    binop .gt (← var "x") (← lit 0)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ewi_count_pos_eq» (call : Callee) : denote call EwiCountPred.«ewi_count_pos».body = «ewi_count_pos» call := by
  simp only [EwiCountPred.«ewi_count_pos», «ewi_count_pos», denote_unfold] <;> rfl

/-- `def ewi_count_fixed(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «ewi_count_fixed» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "each_with_index" []) "count" [] (blockM ["x", "i"] ["x", "i"] (do
    binop .eq (← var "x") (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ewi_count_fixed_eq» (call : Callee) : denote call EwiCountPred.«ewi_count_fixed».body = «ewi_count_fixed» call := by
  simp only [EwiCountPred.«ewi_count_fixed», «ewi_count_fixed», denote_unfold] <;> rfl

/-- `def ewi_any_fixed(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «ewi_any_fixed» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "each_with_index" []) "any?" [] (blockM ["x", "i"] ["x", "i"] (do
    binop .eq (← var "x") (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ewi_any_fixed_eq» (call : Callee) : denote call EwiCountPred.«ewi_any_fixed».body = «ewi_any_fixed» call := by
  simp only [EwiCountPred.«ewi_any_fixed», «ewi_any_fixed», denote_unfold] <;> rfl

/-- `def ewi_all_pos(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «ewi_all_pos» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "each_with_index" []) "all?" [] (blockM ["x"] ["x"] (do
    binop .gt (← var "x") (← lit 0)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ewi_all_pos_eq» (call : Callee) : denote call EwiCountPred.«ewi_all_pos».body = «ewi_all_pos» call := by
  simp only [EwiCountPred.«ewi_all_pos», «ewi_all_pos», denote_unfold] <;> rfl

/-- `def ewi_none_fixed(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «ewi_none_fixed» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "each_with_index" []) "none?" [] (blockM ["x", "i"] ["x", "i"] (do
    binop .eq (← var "x") (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ewi_none_fixed_eq» (call : Callee) : denote call EwiCountPred.«ewi_none_fixed».body = «ewi_none_fixed» call := by
  simp only [EwiCountPred.«ewi_none_fixed», «ewi_none_fixed», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EwiCountPred.Code
