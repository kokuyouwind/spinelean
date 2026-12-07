-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/rev_wi_rev_each.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.WiRevEach

open SpinelSem

/-- `def wi_rev_down(xs, m)` -/
def «wi_rev_down» : MethodDef where
  name := "wi_rev_down"
  params := ["xs", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.rescue (.sendBlock (.send (.send (.var "xs") "each" []) "with_index" [(.int 1)]) "reverse_each" [] ["x", "i"] ["x", "i"] (.seq (.ite (.binop .lt (.var "i") (.var "m")) (.raiseC "IndexError" (.str "IndexError")) .nil) (.assign "t" (.binop .add (.var "t") (.binop .mul (.var "x") (.var "i")))))) [{ classes := ["IndexError"], var := none }] [.nil]) (.var "t")))

/-- `tests/programs/rev_wi_rev_each.rb` のプログラム全体。 -/
def program : Program := [
  .defn «wi_rev_down»,
  .expr (.pOut [(.call "wi_rev_down" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)]), (.int 0)])]),
  .expr (.pOut [(.call "wi_rev_down" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)]), (.int 3)])]),
  .expr (.pOut [(.call "wi_rev_down" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)]), (.int 6)])]),
  .expr (.pOut [(.call "wi_rev_down" [(.arr []), (.int 1)])]),
  .expr (.pOut [(.call "wi_rev_down" [(.arr [(.int 2), (.int 7)]), (.int (-5))])]),
  .expr (.pOut [(.call "wi_rev_down" [(.arr [(.int 2), (.int 7)]), (.int 2)])])]

end SpinelSem.FromRuby.WiRevEach

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.WiRevEach.Code

open SpinelSem

/-- `def wi_rev_down(xs, m)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `m`）。 -/
def «wi_rev_down» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← rescueM (do
    sendBlock call (← dispatch call (← dispatch call (← var "xs") "each" []) "with_index" [← lit 1]) "reverse_each" [] (blockM ["x", "i"] ["x", "i"] (do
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
theorem «wi_rev_down_eq» (call : Callee) : denote call WiRevEach.«wi_rev_down».body = «wi_rev_down» call := by
  simp only [WiRevEach.«wi_rev_down», «wi_rev_down», denote_unfold] <;> rfl

end SpinelSem.FromRuby.WiRevEach.Code
