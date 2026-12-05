-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/endless_index.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EndlessIndex

open SpinelSem

/-- `def first_index_over(a, s, lim)` -/
def «first_index_over» : MethodDef where
  name := "first_index_over"
  params := ["a", "s", "lim"]
  body := (.sendBlock (.send (.var "a") "step" [.nil, (.var "s")]) "each_with_index" [] ["v", "i"] ["v", "i"] (.ite (.binop .gt (.var "v") (.var "lim")) (.brk (.var "i")) .nil))

/-- `def first_index_over_var(a, s, lim)` -/
def «first_index_over_var» : MethodDef where
  name := "first_index_over_var"
  params := ["a", "s", "lim"]
  body := (.seq (.assign "r" (.int (-1))) (.seq (.sendBlock (.send (.var "a") "step" [.nil, (.var "s")]) "each_with_index" [] ["v", "i"] ["v", "i"] (.ite (.binop .gt (.var "v") (.var "lim")) (.seq (.assign "r" (.var "i")) (.brk .nil)) .nil)) (.var "r")))

/-- `def pair_over(a, s, lim)` -/
def «pair_over» : MethodDef where
  name := "pair_over"
  params := ["a", "s", "lim"]
  body := (.sendBlock (.send (.var "a") "step" [.nil, (.var "s")]) "each_with_index" [] ["v", "i"] ["v", "i"] (.ite (.binop .gt (.binop .mul (.var "v") (.var "v")) (.var "lim")) (.brk (.arr [(.var "i"), (.var "v")])) .nil))

/-- `def sum_until(a, s, k)` -/
def «sum_until» : MethodDef where
  name := "sum_until"
  params := ["a", "s", "k"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.sendBlock (.send (.var "a") "step" [.nil, (.var "s")]) "each_with_index" [] ["v", "i"] ["v", "i"] (.seq (.ite (.binop .eq (.var "i") (.var "k")) (.brk .nil) .nil) (.assign "t" (.binop .add (.var "t") (.var "v"))))) (.var "t")))

/-- `tests/programs/endless_index.rb` のプログラム全体。 -/
def program : Program := [
  .defn «first_index_over»,
  .defn «first_index_over_var»,
  .defn «pair_over»,
  .defn «sum_until»,
  .expr (.pOut [(.call "first_index_over" [(.int 1), (.int 3), (.int 10)])]),
  .expr (.pOut [(.call "first_index_over" [(.int 10), (.int (-2)), (.int (-1))])]),
  .expr (.pOut [(.call "first_index_over" [(.int 0), (.int 1), (.int 0)])]),
  .expr (.pOut [(.call "first_index_over_var" [(.int 1), (.int 3), (.int 10)])]),
  .expr (.pOut [(.call "first_index_over_var" [(.int (-5)), (.int 2), (.int 0)])]),
  .expr (.pOut [(.call "pair_over" [(.int 0), (.int 3), (.int 50)])]),
  .expr (.pOut [(.call "pair_over" [(.int (-4)), (.int 1), (.int 3)])]),
  .expr (.pOut [(.call "sum_until" [(.int 1), (.int 2), (.int 4)])]),
  .expr (.pOut [(.call "sum_until" [(.int 5), (.int 1), (.int 0)])])]

end SpinelSem.FromRuby.EndlessIndex

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EndlessIndex.Code

open SpinelSem

/-- `def first_index_over(a, s, lim)` を翻訳した Lean のコード（引数はローカル変数 `a`, `s`, `lim`）。 -/
def «first_index_over» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "a") "step" [.nil, ← var "s"]) "each_with_index" [] (blockM ["v", "i"] ["v", "i"] (do
    if (← binop .gt (← var "v") (← var "lim")).truthy then
      breakM (← var "i")
    else
      pure .nil
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «first_index_over_eq» (call : Callee) : denote call EndlessIndex.«first_index_over».body = «first_index_over» call := by
  simp only [EndlessIndex.«first_index_over», «first_index_over», denote_unfold] <;> rfl

/-- `def first_index_over_var(a, s, lim)` を翻訳した Lean のコード（引数はローカル変数 `a`, `s`, `lim`）。 -/
def «first_index_over_var» (call : Callee) : RubyM Value := do
  let _ ← assign "r" (← lit (-1))
  let _ ← sendBlock call (← dispatch call (← var "a") "step" [.nil, ← var "s"]) "each_with_index" [] (blockM ["v", "i"] ["v", "i"] (do
    if (← binop .gt (← var "v") (← var "lim")).truthy then
      let _ ← assign "r" (← var "i")
      breakM .nil
    else
      pure .nil
  ))
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «first_index_over_var_eq» (call : Callee) : denote call EndlessIndex.«first_index_over_var».body = «first_index_over_var» call := by
  simp only [EndlessIndex.«first_index_over_var», «first_index_over_var», denote_unfold] <;> rfl

/-- `def pair_over(a, s, lim)` を翻訳した Lean のコード（引数はローカル変数 `a`, `s`, `lim`）。 -/
def «pair_over» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "a") "step" [.nil, ← var "s"]) "each_with_index" [] (blockM ["v", "i"] ["v", "i"] (do
    if (← binop .gt (← binop .mul (← var "v") (← var "v")) (← var "lim")).truthy then
      breakM (← arrLit [← var "i", ← var "v"])
    else
      pure .nil
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «pair_over_eq» (call : Callee) : denote call EndlessIndex.«pair_over».body = «pair_over» call := by
  simp only [EndlessIndex.«pair_over», «pair_over», denote_unfold] <;> rfl

/-- `def sum_until(a, s, k)` を翻訳した Lean のコード（引数はローカル変数 `a`, `s`, `k`）。 -/
def «sum_until» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← sendBlock call (← dispatch call (← var "a") "step" [.nil, ← var "s"]) "each_with_index" [] (blockM ["v", "i"] ["v", "i"] (do
    let _ ← if (← binop .eq (← var "i") (← var "k")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    assign "t" (← binop .add (← var "t") (← var "v"))
  ))
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «sum_until_eq» (call : Callee) : denote call EndlessIndex.«sum_until».body = «sum_until» call := by
  simp only [EndlessIndex.«sum_until», «sum_until», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EndlessIndex.Code
