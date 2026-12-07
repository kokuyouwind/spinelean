-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/rev_wi_each_raise.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RevWiEachRaise

open SpinelSem

/-- `def rev_weach(n, m)` -/
def «rev_weach» : MethodDef where
  name := "rev_weach"
  params := ["n", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.rescue (.sendBlock (.send (.send (.send (.var "n") "times" []) "reverse_each" []) "with_index" [(.int 1)]) "each" [] ["x", "i"] ["x", "i"] (.seq (.ite (.binop .gt (.var "i") (.var "m")) (.raiseC "IndexError" (.str "IndexError")) .nil) (.assign "t" (.binop .add (.var "t") (.binop .mul (.var "x") (.var "i")))))) [{ classes := ["IndexError"], var := none }] [.nil]) (.var "t")))

/-- `def range_rev_weach(lo, hi, m)` -/
def «range_rev_weach» : MethodDef where
  name := "range_rev_weach"
  params := ["lo", "hi", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.rescue (.sendBlock (.send (.send (.send (.range (.var "lo") (.var "hi") false) "each" []) "reverse_each" []) "with_index" [(.int 1)]) "each" [] ["x", "i"] ["x", "i"] (.seq (.ite (.binop .gt (.var "i") (.var "m")) (.raiseC "IndexError" (.str "IndexError")) .nil) (.assign "t" (.binop .add (.var "t") (.binop .mul (.var "x") (.var "i")))))) [{ classes := ["IndexError"], var := none }] [.nil]) (.var "t")))

/-- `tests/programs/rev_wi_each_raise.rb` のプログラム全体。 -/
def program : Program := [
  .defn «rev_weach»,
  .defn «range_rev_weach»,
  .expr (.pOut [(.call "rev_weach" [(.int 5), (.int 10)])]),
  .expr (.pOut [(.call "rev_weach" [(.int 5), (.int 2)])]),
  .expr (.pOut [(.call "rev_weach" [(.int 0), (.int 1)])]),
  .expr (.pOut [(.call "rev_weach" [(.int 4), (.int 0)])]),
  .expr (.pOut [(.call "range_rev_weach" [(.int 3), (.int 7), (.int 10)])]),
  .expr (.pOut [(.call "range_rev_weach" [(.int 3), (.int 7), (.int 2)])]),
  .expr (.pOut [(.call "range_rev_weach" [(.int 5), (.int 4), (.int 3)])]),
  .expr (.pOut [(.call "range_rev_weach" [(.int (-2)), (.int 2), (.int 4)])])]

end SpinelSem.FromRuby.RevWiEachRaise

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RevWiEachRaise.Code

open SpinelSem

/-- `def rev_weach(n, m)` を翻訳した Lean のコード（引数はローカル変数 `n`, `m`）。 -/
def «rev_weach» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← rescueM (do
    sendBlock call (← dispatch call (← dispatch call (← dispatch call (← var "n") "times" []) "reverse_each" []) "with_index" [← lit 1]) "each" [] (blockM ["x", "i"] ["x", "i"] (do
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
theorem «rev_weach_eq» (call : Callee) : denote call RevWiEachRaise.«rev_weach».body = «rev_weach» call := by
  simp only [RevWiEachRaise.«rev_weach», «rev_weach», denote_unfold] <;> rfl

/-- `def range_rev_weach(lo, hi, m)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `m`）。 -/
def «range_rev_weach» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← rescueM (do
    sendBlock call (← dispatch call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each" []) "reverse_each" []) "with_index" [← lit 1]) "each" [] (blockM ["x", "i"] ["x", "i"] (do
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
theorem «range_rev_weach_eq» (call : Callee) : denote call RevWiEachRaise.«range_rev_weach».body = «range_rev_weach» call := by
  simp only [RevWiEachRaise.«range_rev_weach», «range_rev_weach», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RevWiEachRaise.Code
