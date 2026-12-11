-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/inject_break_read_state.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.InjectBreakReadState

open SpinelSem

/-- `def weighted_until(xs, u)` -/
def «weighted_until» : MethodDef where
  name := "weighted_until"
  params := ["xs", "u"]
  body := (.seq (.assign "n" (.int 0)) (.sendBlock (.var "xs") "inject" [(.int 0)] ["a", "x"] ["a", "x"] (.seq (.assign "n" (.binop .add (.var "n") (.int 1))) (.seq (.ite (.binop .gt (.var "x") (.var "u")) (.brk (.var "a")) .nil) (.binop .add (.var "a") (.binop .mul (.var "n") (.var "x")))))))

/-- `def prefix_total(xs, u)` -/
def «prefix_total» : MethodDef where
  name := "prefix_total"
  params := ["xs", "u"]
  body := (.seq (.assign "s" (.int 0)) (.sendBlock (.var "xs") "inject" [(.int 0)] ["a", "x"] ["a", "x"] (.seq (.assign "s" (.binop .add (.var "s") (.var "x"))) (.seq (.ite (.binop .gt (.var "s") (.var "u")) (.brk (.var "a")) .nil) (.binop .add (.var "a") (.var "s"))))))

/-- `def weighted_until_neg(xs)` -/
def «weighted_until_neg» : MethodDef where
  name := "weighted_until_neg"
  params := ["xs"]
  body := (.seq (.assign "n" (.int 1)) (.sendBlock (.var "xs") "reduce" [] ["a", "x"] ["a", "x"] (.seq (.assign "n" (.binop .add (.var "n") (.int 1))) (.seq (.ite (.binop .lt (.var "x") (.int 0)) (.brk (.var "a")) .nil) (.binop .add (.var "a") (.binop .mul (.var "n") (.var "x")))))))

/-- `tests/programs/inject_break_read_state.rb` のプログラム全体。 -/
def program : Program := [
  .defn «weighted_until»,
  .defn «prefix_total»,
  .defn «weighted_until_neg»,
  .expr (.puts [(.call "weighted_until" [(.arr [(.int 3), (.int 1), (.int 4), (.int 10), (.int 5)]), (.int 5)])]),
  .expr (.puts [(.call "weighted_until" [(.arr [(.int 1), (.int 2), (.int 3)]), (.int 5)])]),
  .expr (.puts [(.call "weighted_until" [(.arr []), (.int 5)])]),
  .expr (.puts [(.call "prefix_total" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4)]), (.int 6)])]),
  .expr (.puts [(.call "prefix_total" [(.arr [(.int 2), (.int (-1)), (.int 5)]), (.int 100)])]),
  .expr (.puts [(.call "prefix_total" [(.arr []), (.int 0)])]),
  .expr (.puts [(.call "weighted_until_neg" [(.arr [(.int 3), (.int 1), (.int 4), (.int (-1)), (.int 5)])])]),
  .expr (.puts [(.call "weighted_until_neg" [(.arr [(.int 2), (.int 5)])])]),
  .expr (.pOut [(.call "weighted_until_neg" [(.arr [])])]),
  .expr (.puts [(.call "weighted_until_neg" [(.arr [(.int (-4)), (.int 2), (.int (-1))])])])]

end SpinelSem.FromRuby.InjectBreakReadState

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.InjectBreakReadState.Code

open SpinelSem

/-- `def weighted_until(xs, u)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `u`）。 -/
def «weighted_until» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← lit 0)
  sendBlock call (← var "xs") "inject" [← lit 0] (blockM ["a", "x"] ["a", "x"] (do
    let _ ← assign "n" (← binop .add (← var "n") (← lit 1))
    let _ ← if (← binop .gt (← var "x") (← var "u")).truthy then (do
        breakM (← var "a")
      ) else (do
        pure .nil
      )
    binop .add (← var "a") (← binop .mul (← var "n") (← var "x"))
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «weighted_until_eq» (call : Callee) : denote call InjectBreakReadState.«weighted_until».body = «weighted_until» call := by
  simp only [InjectBreakReadState.«weighted_until», «weighted_until», denote_unfold] <;> rfl

/-- `def prefix_total(xs, u)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `u`）。 -/
def «prefix_total» (call : Callee) : RubyM Value := do
  let _ ← assign "s" (← lit 0)
  sendBlock call (← var "xs") "inject" [← lit 0] (blockM ["a", "x"] ["a", "x"] (do
    let _ ← assign "s" (← binop .add (← var "s") (← var "x"))
    let _ ← if (← binop .gt (← var "s") (← var "u")).truthy then (do
        breakM (← var "a")
      ) else (do
        pure .nil
      )
    binop .add (← var "a") (← var "s")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «prefix_total_eq» (call : Callee) : denote call InjectBreakReadState.«prefix_total».body = «prefix_total» call := by
  simp only [InjectBreakReadState.«prefix_total», «prefix_total», denote_unfold] <;> rfl

/-- `def weighted_until_neg(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «weighted_until_neg» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← lit 1)
  sendBlock call (← var "xs") "reduce" [] (blockM ["a", "x"] ["a", "x"] (do
    let _ ← assign "n" (← binop .add (← var "n") (← lit 1))
    let _ ← if (← binop .lt (← var "x") (← lit 0)).truthy then (do
        breakM (← var "a")
      ) else (do
        pure .nil
      )
    binop .add (← var "a") (← binop .mul (← var "n") (← var "x"))
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «weighted_until_neg_eq» (call : Callee) : denote call InjectBreakReadState.«weighted_until_neg».body = «weighted_until_neg» call := by
  simp only [InjectBreakReadState.«weighted_until_neg», «weighted_until_neg», denote_unfold] <;> rfl

end SpinelSem.FromRuby.InjectBreakReadState.Code
