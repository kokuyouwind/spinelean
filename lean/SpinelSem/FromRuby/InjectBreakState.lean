-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/inject_break_state.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.InjectBreakState

open SpinelSem

/-- `def seen_until(xs, u)` -/
def «seen_until» : MethodDef where
  name := "seen_until"
  params := ["xs", "u"]
  body := (.seq (.assign "n" (.int 0)) (.seq (.sendBlock (.var "xs") "inject" [(.int 0)] ["a", "x"] ["a", "x"] (.seq (.assign "n" (.binop .add (.var "n") (.int 1))) (.seq (.ite (.binop .gt (.var "x") (.var "u")) (.brk (.var "a")) .nil) (.binop .add (.var "a") (.var "x"))))) (.var "n")))

/-- `def push_until(k, u)` -/
def «push_until» : MethodDef where
  name := "push_until"
  params := ["k", "u"]
  body := (.seq (.assign "out" (.arr [])) (.seq (.sendBlock (.range (.int 1) (.var "k") false) "inject" [(.int 0)] ["a", "x"] ["a", "x"] (.seq (.send (.var "out") "<<" [(.var "x")]) (.seq (.ite (.binop .gt (.binop .add (.var "a") (.var "x")) (.var "u")) (.brk (.var "a")) .nil) (.binop .add (.var "a") (.var "x"))))) (.var "out")))

/-- `def compared_until_neg(xs)` -/
def «compared_until_neg» : MethodDef where
  name := "compared_until_neg"
  params := ["xs"]
  body := (.seq (.assign "n" (.int 0)) (.seq (.sendBlock (.var "xs") "reduce" [] ["a", "x"] ["a", "x"] (.seq (.assign "n" (.binop .add (.var "n") (.int 1))) (.seq (.ite (.binop .lt (.var "x") (.int 0)) (.brk (.var "a")) .nil) (.ite (.binop .gt (.var "a") (.var "x")) (.var "a") (.var "x"))))) (.var "n")))

/-- `tests/programs/inject_break_state.rb` のプログラム全体。 -/
def program : Program := [
  .defn «seen_until»,
  .defn «push_until»,
  .defn «compared_until_neg»,
  .expr (.puts [(.call "seen_until" [(.arr [(.int 1), (.int 2), (.int 3), (.int 10), (.int 4)]), (.int 5)])]),
  .expr (.puts [(.call "seen_until" [(.arr [(.int 1), (.int 2), (.int 3)]), (.int 5)])]),
  .expr (.puts [(.call "seen_until" [(.arr []), (.int 5)])]),
  .expr (.pOut [(.call "push_until" [(.int 10), (.int 12)])]),
  .expr (.pOut [(.call "push_until" [(.int 3), (.int 100)])]),
  .expr (.pOut [(.call "push_until" [(.int 0), (.int 5)])]),
  .expr (.puts [(.call "compared_until_neg" [(.arr [(.int 3), (.int 7), (.int 2), (.int (-1)), (.int 9)])])]),
  .expr (.puts [(.call "compared_until_neg" [(.arr [(.int 4)])])]),
  .expr (.puts [(.call "compared_until_neg" [(.arr [])])]),
  .expr (.puts [(.call "compared_until_neg" [(.arr [(.int (-5)), (.int (-6)), (.int 1)])])])]

end SpinelSem.FromRuby.InjectBreakState

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.InjectBreakState.Code

open SpinelSem

/-- `def seen_until(xs, u)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `u`）。 -/
def «seen_until» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← lit 0)
  let _ ← sendBlock call (← var "xs") "inject" [← lit 0] (blockM ["a", "x"] ["a", "x"] (do
    let _ ← assign "n" (← binop .add (← var "n") (← lit 1))
    let _ ← if (← binop .gt (← var "x") (← var "u")).truthy then (do
        breakM (← var "a")
      ) else (do
        pure .nil
      )
    binop .add (← var "a") (← var "x")
  ))
  var "n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «seen_until_eq» (call : Callee) : denote call InjectBreakState.«seen_until».body = «seen_until» call := by
  simp only [InjectBreakState.«seen_until», «seen_until», denote_unfold] <;> rfl

/-- `def push_until(k, u)` を翻訳した Lean のコード（引数はローカル変数 `k`, `u`）。 -/
def «push_until» (call : Callee) : RubyM Value := do
  let _ ← assign "out" (← arrLit [])
  let _ ← sendBlock call (← rangeM false (← lit 1) (← var "k")) "inject" [← lit 0] (blockM ["a", "x"] ["a", "x"] (do
    let _ ← dispatch call (← var "out") "<<" [← var "x"]
    let _ ← if (← binop .gt (← binop .add (← var "a") (← var "x")) (← var "u")).truthy then (do
        breakM (← var "a")
      ) else (do
        pure .nil
      )
    binop .add (← var "a") (← var "x")
  ))
  var "out"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «push_until_eq» (call : Callee) : denote call InjectBreakState.«push_until».body = «push_until» call := by
  simp only [InjectBreakState.«push_until», «push_until», denote_unfold] <;> rfl

/-- `def compared_until_neg(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «compared_until_neg» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← lit 0)
  let _ ← sendBlock call (← var "xs") "reduce" [] (blockM ["a", "x"] ["a", "x"] (do
    let _ ← assign "n" (← binop .add (← var "n") (← lit 1))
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
  var "n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «compared_until_neg_eq» (call : Callee) : denote call InjectBreakState.«compared_until_neg».body = «compared_until_neg» call := by
  simp only [InjectBreakState.«compared_until_neg», «compared_until_neg», denote_unfold] <;> rfl

end SpinelSem.FromRuby.InjectBreakState.Code
