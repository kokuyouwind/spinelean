-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/inject_break.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.InjectBreak

open SpinelSem

/-- `def sum_until(xs, u)` -/
def «sum_until» : MethodDef where
  name := "sum_until"
  params := ["xs", "u"]
  body := (.sendBlock (.var "xs") "inject" [(.int 0)] ["a", "x"] ["a", "x"] (.seq (.ite (.binop .gt (.var "x") (.var "u")) (.brk (.var "a")) .nil) (.binop .add (.var "a") (.var "x"))))

/-- `def max_until_neg(xs)` -/
def «max_until_neg» : MethodDef where
  name := "max_until_neg"
  params := ["xs"]
  body := (.sendBlock (.var "xs") "inject" [] ["a", "x"] ["a", "x"] (.seq (.ite (.binop .lt (.var "x") (.int 0)) (.brk (.var "a")) .nil) (.ite (.binop .gt (.var "a") (.var "x")) (.var "a") (.var "x"))))

/-- `def tri_below(n, u)` -/
def «tri_below» : MethodDef where
  name := "tri_below"
  params := ["n", "u"]
  body := (.sendBlock (.range (.int 1) (.var "n") false) "reduce" [(.int 0)] ["a", "x"] ["a", "x"] (.seq (.ite (.binop .gt (.binop .add (.var "a") (.var "x")) (.var "u")) (.brk (.var "a")) .nil) (.binop .add (.var "a") (.var "x"))))

/-- `def first_big(xs, u)` -/
def «first_big» : MethodDef where
  name := "first_big"
  params := ["xs", "u"]
  body := (.sendBlock (.var "xs") "reduce" [(.int 0)] ["a", "x"] ["a", "x"] (.seq (.ite (.binop .gt (.var "x") (.var "u")) (.brk (.var "x")) .nil) (.var "a")))

/-- `tests/programs/inject_break.rb` のプログラム全体。 -/
def program : Program := [
  .defn «sum_until»,
  .defn «max_until_neg»,
  .defn «tri_below»,
  .defn «first_big»,
  .expr (.puts [(.call "sum_until" [(.arr [(.int 1), (.int 2), (.int 3), (.int 10), (.int 4)]), (.int 5)])]),
  .expr (.puts [(.call "sum_until" [(.arr [(.int 1), (.int 2), (.int 3)]), (.int 5)])]),
  .expr (.puts [(.call "sum_until" [(.arr []), (.int 5)])]),
  .expr (.pOut [(.call "max_until_neg" [(.arr [(.int 3), (.int 7), (.int 2), (.int (-1)), (.int 9)])])]),
  .expr (.pOut [(.call "max_until_neg" [(.arr [(.int 4)])])]),
  .expr (.pOut [(.call "max_until_neg" [(.arr [])])]),
  .expr (.puts [(.call "tri_below" [(.int 10), (.int 12)])]),
  .expr (.puts [(.call "tri_below" [(.int 3), (.int 100)])]),
  .expr (.puts [(.call "first_big" [(.arr [(.int 1), (.int 8), (.int 2), (.int 9)]), (.int 5)])]),
  .expr (.puts [(.call "first_big" [(.arr [(.int 1), (.int 2)]), (.int 5)])])]

end SpinelSem.FromRuby.InjectBreak

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.InjectBreak.Code

open SpinelSem

/-- `def sum_until(xs, u)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `u`）。 -/
def «sum_until» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "inject" [← lit 0] (blockM ["a", "x"] ["a", "x"] (do
    let _ ← if (← binop .gt (← var "x") (← var "u")).truthy then (do
        breakM (← var "a")
      ) else (do
        pure .nil
      )
    binop .add (← var "a") (← var "x")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «sum_until_eq» (call : Callee) : denote call InjectBreak.«sum_until».body = «sum_until» call := by
  simp only [InjectBreak.«sum_until», «sum_until», denote_unfold] <;> rfl

/-- `def max_until_neg(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «max_until_neg» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "inject" [] (blockM ["a", "x"] ["a", "x"] (do
    let _ ← if (← binop .lt (← var "x") (← lit 0)).truthy then (do
        breakM (← var "a")
      ) else (do
        pure .nil
      )
    if (← binop .gt (← var "a") (← var "x")).truthy then
      var "a"
    else
      var "x"
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «max_until_neg_eq» (call : Callee) : denote call InjectBreak.«max_until_neg».body = «max_until_neg» call := by
  simp only [InjectBreak.«max_until_neg», «max_until_neg», denote_unfold] <;> rfl

/-- `def tri_below(n, u)` を翻訳した Lean のコード（引数はローカル変数 `n`, `u`）。 -/
def «tri_below» (call : Callee) : RubyM Value := do
  sendBlock call (← rangeM false (← lit 1) (← var "n")) "reduce" [← lit 0] (blockM ["a", "x"] ["a", "x"] (do
    let _ ← if (← binop .gt (← binop .add (← var "a") (← var "x")) (← var "u")).truthy then (do
        breakM (← var "a")
      ) else (do
        pure .nil
      )
    binop .add (← var "a") (← var "x")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «tri_below_eq» (call : Callee) : denote call InjectBreak.«tri_below».body = «tri_below» call := by
  simp only [InjectBreak.«tri_below», «tri_below», denote_unfold] <;> rfl

/-- `def first_big(xs, u)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `u`）。 -/
def «first_big» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "reduce" [← lit 0] (blockM ["a", "x"] ["a", "x"] (do
    let _ ← if (← binop .gt (← var "x") (← var "u")).truthy then (do
        breakM (← var "x")
      ) else (do
        pure .nil
      )
    var "a"
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «first_big_eq» (call : Callee) : denote call InjectBreak.«first_big».body = «first_big» call := by
  simp only [InjectBreak.«first_big», «first_big», denote_unfold] <;> rfl

end SpinelSem.FromRuby.InjectBreak.Code
