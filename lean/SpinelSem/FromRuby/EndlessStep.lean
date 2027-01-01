-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/endless_step.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EndlessStep

open SpinelSem

/-- `def first_over(a, s, lim)` -/
def «first_over» : MethodDef where
  name := "first_over"
  params := ["a", "s", "lim"]
  body := (.sendBlock (.var "a") "step" [.nil, (.var "s")] ["x"] ["x"] (.ite (.binop .gt (.var "x") (.var "lim")) (.brk (.var "x")) .nil))

/-- `def kw_sum(a, b, s)` -/
def «kw_sum» : MethodDef where
  name := "kw_sum"
  params := ["a", "b", "s"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.sendBlock (.var "a") "%step_kw" [(.sym "to"), (.var "b"), (.sym "by"), (.var "s")] ["x"] ["x"] (.assign "t" (.binop .add (.var "t") (.var "x")))) (.var "t")))

/-- `def odds_kw(n)` -/
def «odds_kw» : MethodDef where
  name := "odds_kw"
  params := ["n"]
  body := (.send (.send (.int 1) "%step_kw" [(.sym "by"), (.int 2), (.sym "to"), (.var "n")]) "to_a" [])

/-- `def first_k(a, s, k)` -/
def «first_k» : MethodDef where
  name := "first_k"
  params := ["a", "s", "k"]
  body := (.send (.send (.var "a") "step" [.nil, (.var "s")]) "first" [(.var "k")])

/-- `tests/programs/endless_step.rb` のプログラム全体。 -/
def program : Program := [
  .defn «first_over»,
  .defn «kw_sum»,
  .defn «odds_kw»,
  .defn «first_k»,
  .expr (.pOut [(.call "first_over" [(.int 1), (.int 3), (.int 10)])]),
  .expr (.pOut [(.call "first_over" [(.int 20), (.int 3), (.int 10)])]),
  .expr (.pOut [(.call "first_over" [(.int (-7)), (.int 5), (.int 0)])]),
  .expr (.pOut [(.call "kw_sum" [(.int 1), (.int 10), (.int 3)])]),
  .expr (.pOut [(.call "kw_sum" [(.int 10), (.int 1), (.int (-2))])]),
  .expr (.pOut [(.call "kw_sum" [(.int 1), (.int 0), (.int 1)])]),
  .expr (.pOut [(.call "odds_kw" [(.int 9)])]),
  .expr (.pOut [(.call "odds_kw" [(.int 0)])]),
  .expr (.pOut [(.call "first_k" [(.int 1), (.int 2), (.int 4)])]),
  .expr (.pOut [(.call "first_k" [(.int 5), (.int (-3)), (.int 3)])]),
  .expr (.pOut [(.call "first_k" [(.int 1), (.int 1), (.int 0)])]),
  .expr (.pOut [(.send (.send (.int 1) "step" []) "size" [])]),
  .expr (.pOut [(.send (.send (.int 1) "step" [.nil, (.int (-2))]) "size" [])]),
  .expr (.pOut [(.send (.send (.send (.int 1) "%step_kw" [(.sym "to"), (.int 9), (.sym "by"), (.int 4)]) "%aseq_form" [(.sym "step:e,by")]) "to_a" [])]),
  .expr (.pOut [(.send (.send (.int 1) "%step_kw" [(.sym "to"), (.int 3)]) "to_a" [])]),
  .expr (.pOut [(.send (.send (.float 10 (-1)) "step" []) "first" [(.int 3)])]),
  .expr (.pOut [(.send (.send (.int 2) "step" [.nil, (.float 5 (-1))]) "first" [(.int 3)])]),
  .expr (.assign "r" (.arr [])),
  .expr (.sendBlock (.int 3) "%step_kw" [(.sym "to"), (.int (-3)), (.sym "by"), (.int (-2))] ["x"] ["x"] (.send (.var "r") "<<" [(.var "x")])),
  .expr (.pOut [(.var "r")]),
  .expr (.pOut [(.sendBlock (.int 5) "step" [] ["x"] ["x"] (.ite (.binop .ge (.var "x") (.int 7)) (.brk (.binop .mul (.var "x") (.int 10))) .nil))]),
  .expr (.rescue (.sendBlock (.int 1) "step" [.nil, (.int 0)] ["x"] ["x"] (.brk (.var "x"))) [{ classes := ["ArgumentError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])]),
  .expr (.rescue (.send (.int 1) "%step_kw" [(.sym "to"), (.int 5), (.sym "by"), (.int 0)]) [{ classes := ["ArgumentError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])])]

end SpinelSem.FromRuby.EndlessStep

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EndlessStep.Code

open SpinelSem

/-- `def first_over(a, s, lim)` を翻訳した Lean のコード（引数はローカル変数 `a`, `s`, `lim`）。 -/
def «first_over» (call : Callee) : RubyM Value := do
  sendBlock call (← var "a") "step" [.nil, ← var "s"] (blockM ["x"] ["x"] (do
    if (← binop .gt (← var "x") (← var "lim")).truthy then
      breakM (← var "x")
    else
      pure .nil
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «first_over_eq» (call : Callee) : denote call EndlessStep.«first_over».body = «first_over» call := by
  simp only [EndlessStep.«first_over», «first_over», denote_unfold] <;> rfl

/-- `def kw_sum(a, b, s)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`, `s`）。 -/
def «kw_sum» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← sendBlock call (← var "a") "%step_kw" [← symLit "to", ← var "b", ← symLit "by", ← var "s"] (blockM ["x"] ["x"] (do
    assign "t" (← binop .add (← var "t") (← var "x"))
  ))
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «kw_sum_eq» (call : Callee) : denote call EndlessStep.«kw_sum».body = «kw_sum» call := by
  simp only [EndlessStep.«kw_sum», «kw_sum», denote_unfold] <;> rfl

/-- `def odds_kw(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «odds_kw» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← lit 1) "%step_kw" [← symLit "by", ← lit 2, ← symLit "to", ← var "n"]) "to_a" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «odds_kw_eq» (call : Callee) : denote call EndlessStep.«odds_kw».body = «odds_kw» call := by
  simp only [EndlessStep.«odds_kw», «odds_kw», denote_unfold] <;> rfl

/-- `def first_k(a, s, k)` を翻訳した Lean のコード（引数はローカル変数 `a`, `s`, `k`）。 -/
def «first_k» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← var "a") "step" [.nil, ← var "s"]) "first" [← var "k"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «first_k_eq» (call : Callee) : denote call EndlessStep.«first_k».body = «first_k» call := by
  simp only [EndlessStep.«first_k», «first_k», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EndlessStep.Code
