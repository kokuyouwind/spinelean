-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/rev_wi_rev_src.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RevWiRevSrc

open SpinelSem

/-- `def rev_wi_rev_down(xs, m)` -/
def «rev_wi_rev_down» : MethodDef where
  name := "rev_wi_rev_down"
  params := ["xs", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.rescue (.sendBlock (.send (.send (.send (.var "xs") "each" []) "reverse_each" []) "with_index" [(.int 1)]) "reverse_each" [] ["x", "i"] ["x", "i"] (.seq (.ite (.binop .lt (.var "i") (.var "m")) (.raiseC "IndexError" (.str "IndexError")) .nil) (.assign "t" (.binop .add (.var "t") (.binop .mul (.var "x") (.var "i")))))) [{ classes := ["IndexError"], var := none }] [.nil]) (.var "t")))

/-- `def range_rev_wi_rev(lo, up, m)` -/
def «range_rev_wi_rev» : MethodDef where
  name := "range_rev_wi_rev"
  params := ["lo", "up", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.sendBlock (.send (.send (.send (.range (.var "lo") (.var "up") false) "each" []) "reverse_each" []) "with_index" [(.int 1)]) "reverse_each" [] ["x", "i"] ["x", "i"] (.seq (.ite (.binop .gt (.var "x") (.var "m")) (.brk .nil) .nil) (.assign "t" (.binop .add (.var "t") (.binop .mul (.var "x") (.var "i")))))) (.var "t")))

/-- `tests/programs/rev_wi_rev_src.rb` のプログラム全体。 -/
def program : Program := [
  .defn «rev_wi_rev_down»,
  .defn «range_rev_wi_rev»,
  .expr (.pOut [(.call "rev_wi_rev_down" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)]), (.int 0)])]),
  .expr (.pOut [(.call "rev_wi_rev_down" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)]), (.int 3)])]),
  .expr (.pOut [(.call "rev_wi_rev_down" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)]), (.int 6)])]),
  .expr (.pOut [(.call "rev_wi_rev_down" [(.arr []), (.int 1)])]),
  .expr (.pOut [(.call "rev_wi_rev_down" [(.arr [(.int 2), (.int 7)]), (.int (-5))])]),
  .expr (.pOut [(.call "rev_wi_rev_down" [(.arr [(.int 2), (.int 7)]), (.int 2)])]),
  .expr (.pOut [(.call "range_rev_wi_rev" [(.int 1), (.int 5), (.int 3)])]),
  .expr (.pOut [(.call "range_rev_wi_rev" [(.int 1), (.int 5), (.int 9)])]),
  .expr (.pOut [(.call "range_rev_wi_rev" [(.int 1), (.int 5), (.int 0)])]),
  .expr (.pOut [(.call "range_rev_wi_rev" [(.int 5), (.int 1), (.int 0)])]),
  .expr (.pOut [(.call "range_rev_wi_rev" [(.int (-2)), (.int 2), (.int 1)])])]

end SpinelSem.FromRuby.RevWiRevSrc

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RevWiRevSrc.Code

open SpinelSem

/-- `def rev_wi_rev_down(xs, m)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `m`）。 -/
def «rev_wi_rev_down» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← rescueM (do
    sendBlock call (← dispatch call (← dispatch call (← dispatch call (← var "xs") "each" []) "reverse_each" []) "with_index" [← lit 1]) "reverse_each" [] (blockM ["x", "i"] ["x", "i"] (do
      let _ ← if (← binop .lt (← var "i") (← var "m")).truthy then (do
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
theorem «rev_wi_rev_down_eq» (call : Callee) : denote call RevWiRevSrc.«rev_wi_rev_down».body = «rev_wi_rev_down» call := by
  simp only [RevWiRevSrc.«rev_wi_rev_down», «rev_wi_rev_down», denote_unfold] <;> rfl

/-- `def range_rev_wi_rev(lo, up, m)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `up`, `m`）。 -/
def «range_rev_wi_rev» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← sendBlock call (← dispatch call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "up")) "each" []) "reverse_each" []) "with_index" [← lit 1]) "reverse_each" [] (blockM ["x", "i"] ["x", "i"] (do
    let _ ← if (← binop .gt (← var "x") (← var "m")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    assign "t" (← binop .add (← var "t") (← binop .mul (← var "x") (← var "i")))
  ))
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_rev_wi_rev_eq» (call : Callee) : denote call RevWiRevSrc.«range_rev_wi_rev».body = «range_rev_wi_rev» call := by
  simp only [RevWiRevSrc.«range_rev_wi_rev», «range_rev_wi_rev», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RevWiRevSrc.Code
