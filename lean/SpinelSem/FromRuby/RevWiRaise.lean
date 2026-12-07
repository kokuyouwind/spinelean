-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/rev_wi_raise.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RevWiRaise

open SpinelSem

/-- `def rev_wraise(n, m)` -/
def «rev_wraise» : MethodDef where
  name := "rev_wraise"
  params := ["n", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.rescue (.sendBlock (.send (.send (.var "n") "times" []) "reverse_each" []) "with_index" [(.int 1)] ["x", "i"] ["x", "i"] (.seq (.ite (.binop .gt (.var "i") (.var "m")) (.raiseC "IndexError" (.str "IndexError")) .nil) (.assign "t" (.binop .add (.var "t") (.binop .mul (.var "x") (.var "i")))))) [{ classes := ["IndexError"], var := none }] [.nil]) (.var "t")))

/-- `def range_rev_wraise(lo, hi, m)` -/
def «range_rev_wraise» : MethodDef where
  name := "range_rev_wraise"
  params := ["lo", "hi", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.rescue (.sendBlock (.send (.send (.range (.var "lo") (.var "hi") false) "each" []) "reverse_each" []) "with_index" [(.int 1)] ["x", "i"] ["x", "i"] (.seq (.ite (.binop .gt (.var "i") (.var "m")) (.raiseC "IndexError" (.str "IndexError")) .nil) (.assign "t" (.binop .add (.var "t") (.binop .mul (.var "x") (.var "i")))))) [{ classes := ["IndexError"], var := none }] [.nil]) (.var "t")))

/-- `tests/programs/rev_wi_raise.rb` のプログラム全体。 -/
def program : Program := [
  .defn «rev_wraise»,
  .defn «range_rev_wraise»,
  .expr (.pOut [(.call "rev_wraise" [(.int 5), (.int 10)])]),
  .expr (.pOut [(.call "rev_wraise" [(.int 5), (.int 2)])]),
  .expr (.pOut [(.call "rev_wraise" [(.int 0), (.int 1)])]),
  .expr (.pOut [(.call "rev_wraise" [(.int 4), (.int 0)])]),
  .expr (.pOut [(.call "range_rev_wraise" [(.int 3), (.int 7), (.int 10)])]),
  .expr (.pOut [(.call "range_rev_wraise" [(.int 3), (.int 7), (.int 2)])]),
  .expr (.pOut [(.call "range_rev_wraise" [(.int 5), (.int 4), (.int 3)])]),
  .expr (.pOut [(.call "range_rev_wraise" [(.int (-2)), (.int 2), (.int 4)])])]

end SpinelSem.FromRuby.RevWiRaise

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RevWiRaise.Code

open SpinelSem

/-- `def rev_wraise(n, m)` を翻訳した Lean のコード（引数はローカル変数 `n`, `m`）。 -/
def «rev_wraise» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← rescueM (do
    sendBlock call (← dispatch call (← dispatch call (← var "n") "times" []) "reverse_each" []) "with_index" [← lit 1] (blockM ["x", "i"] ["x", "i"] (do
      let _ ← if (← binop .gt (← var "i") (← var "m")).truthy then (do
          raiseCM "IndexError" (← strLit "IndexError")
        ) else (do
          pure .nil
        )
      assign "t" (← binop .add (← var "t") (← binop .mul (← var "x") (← var "i")))
    ))
  ) [{ classes := ["IndexError"], var := none }] [
    (do
      pure .nil
    )]
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «rev_wraise_eq» (call : Callee) : denote call RevWiRaise.«rev_wraise».body = «rev_wraise» call := by
  simp only [RevWiRaise.«rev_wraise», «rev_wraise», denote_unfold] <;> rfl

/-- `def range_rev_wraise(lo, hi, m)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `m`）。 -/
def «range_rev_wraise» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← rescueM (do
    sendBlock call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each" []) "reverse_each" []) "with_index" [← lit 1] (blockM ["x", "i"] ["x", "i"] (do
      let _ ← if (← binop .gt (← var "i") (← var "m")).truthy then (do
          raiseCM "IndexError" (← strLit "IndexError")
        ) else (do
          pure .nil
        )
      assign "t" (← binop .add (← var "t") (← binop .mul (← var "x") (← var "i")))
    ))
  ) [{ classes := ["IndexError"], var := none }] [
    (do
      pure .nil
    )]
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_rev_wraise_eq» (call : Callee) : denote call RevWiRaise.«range_rev_wraise».body = «range_rev_wraise» call := by
  simp only [RevWiRaise.«range_rev_wraise», «range_rev_wraise», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RevWiRaise.Code
