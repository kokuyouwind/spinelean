-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/rev_ewi_raise.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RevEwiRaise

open SpinelSem

/-- `def rev_ewi_raise(lo, hi, m)` -/
def «rev_ewi_raise» : MethodDef where
  name := "rev_ewi_raise"
  params := ["lo", "hi", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.rescue (.sendBlock (.send (.send (.range (.var "lo") (.var "hi") false) "each" []) "reverse_each" []) "each_with_index" [] ["x", "i"] ["x", "i"] (.seq (.ite (.binop .ge (.var "i") (.var "m")) (.raiseC "IndexError" (.str "IndexError")) .nil) (.assign "t" (.binop .add (.var "t") (.binop .mul (.var "x") (.var "i")))))) [{ classes := ["IndexError"], var := none }] [.nil]) (.var "t")))

/-- `def times_ewi_raise(n, m)` -/
def «times_ewi_raise» : MethodDef where
  name := "times_ewi_raise"
  params := ["n", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.rescue (.sendBlock (.send (.var "n") "times" []) "each_with_index" [] ["x", "i"] ["x", "i"] (.seq (.ite (.binop .ge (.var "i") (.var "m")) (.raiseC "IndexError" (.str "IndexError")) .nil) (.assign "t" (.binop .add (.var "t") (.binop .mul (.var "x") (.var "i")))))) [{ classes := ["IndexError"], var := none }] [.nil]) (.var "t")))

/-- `tests/programs/rev_ewi_raise.rb` のプログラム全体。 -/
def program : Program := [
  .defn «rev_ewi_raise»,
  .defn «times_ewi_raise»,
  .expr (.pOut [(.call "rev_ewi_raise" [(.int 1), (.int 5), (.int 2)]), (.call "rev_ewi_raise" [(.int 1), (.int 5), (.int 10)]), (.call "rev_ewi_raise" [(.int 3), (.int 1), (.int 1)]), (.call "rev_ewi_raise" [(.int (-2)), (.int 2), (.int 0)])]),
  .expr (.pOut [(.call "times_ewi_raise" [(.int 5), (.int 3)]), (.call "times_ewi_raise" [(.int 4), (.int 10)]), (.call "times_ewi_raise" [(.int 0), (.int 2)]), (.call "times_ewi_raise" [(.int 3), (.int (-1))])])]

end SpinelSem.FromRuby.RevEwiRaise

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RevEwiRaise.Code

open SpinelSem

/-- `def rev_ewi_raise(lo, hi, m)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `m`）。 -/
def «rev_ewi_raise» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← rescueM (do
    sendBlock call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each" []) "reverse_each" []) "each_with_index" [] (blockM ["x", "i"] ["x", "i"] (do
      let _ ← if (← binop .ge (← var "i") (← var "m")).truthy then (do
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
theorem «rev_ewi_raise_eq» (call : Callee) : denote call RevEwiRaise.«rev_ewi_raise».body = «rev_ewi_raise» call := by
  simp only [RevEwiRaise.«rev_ewi_raise», «rev_ewi_raise», denote_unfold] <;> rfl

/-- `def times_ewi_raise(n, m)` を翻訳した Lean のコード（引数はローカル変数 `n`, `m`）。 -/
def «times_ewi_raise» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← rescueM (do
    sendBlock call (← dispatch call (← var "n") "times" []) "each_with_index" [] (blockM ["x", "i"] ["x", "i"] (do
      let _ ← if (← binop .ge (← var "i") (← var "m")).truthy then (do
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
theorem «times_ewi_raise_eq» (call : Callee) : denote call RevEwiRaise.«times_ewi_raise».body = «times_ewi_raise» call := by
  simp only [RevEwiRaise.«times_ewi_raise», «times_ewi_raise», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RevEwiRaise.Code
