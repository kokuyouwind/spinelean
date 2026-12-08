-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/slice_wi_rev_each.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.SliceWiRevEach

open SpinelSem

/-- `def slice_wi_rev(n, k, m)` -/
def «slice_wi_rev» : MethodDef where
  name := "slice_wi_rev"
  params := ["n", "k", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.rescue (.sendBlock (.send (.send (.send (.var "n") "times" []) "each_slice" [(.var "k")]) "with_index" [(.int 1)]) "reverse_each" [] ["s", "i"] ["s", "i"] (.seq (.ite (.binop .lt (.var "i") (.var "m")) (.raiseC "IndexError" (.str "IndexError")) .nil) (.assign "t" (.binop .add (.var "t") (.send (.var "s") "length" []))))) [{ classes := ["IndexError"], var := none }] [.nil]) (.var "t")))

/-- `def cons_wi_rev(n, k, m)` -/
def «cons_wi_rev» : MethodDef where
  name := "cons_wi_rev"
  params := ["n", "k", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.sendBlock (.send (.send (.send (.var "n") "times" []) "each_cons" [(.var "k")]) "with_index" [(.int 1)]) "reverse_each" [] ["w", "i"] ["w", "i"] (.seq (.ite (.binop .lt (.var "i") (.var "m")) (.brk .nil) .nil) (.assign "t" (.binop .add (.var "t") (.send (.var "w") "length" []))))) (.var "t")))

/-- `tests/programs/slice_wi_rev_each.rb` のプログラム全体。 -/
def program : Program := [
  .defn «slice_wi_rev»,
  .defn «cons_wi_rev»,
  .expr (.pOut [(.call "slice_wi_rev" [(.int 7), (.int 2), (.int 3)]), (.call "slice_wi_rev" [(.int 7), (.int 3), (.int 0)]), (.call "slice_wi_rev" [(.int 0), (.int 2), (.int 1)]), (.call "slice_wi_rev" [(.int 5), (.int 2), (.int 9)]), (.call "slice_wi_rev" [(.int 6), (.int 2), (.int 2)])]),
  .expr (.pOut [(.call "cons_wi_rev" [(.int 7), (.int 3), (.int 3)]), (.call "cons_wi_rev" [(.int 7), (.int 3), (.int 0)]), (.call "cons_wi_rev" [(.int 2), (.int 3), (.int 1)]), (.call "cons_wi_rev" [(.int 5), (.int 2), (.int 9)]), (.call "cons_wi_rev" [(.int 5), (.int 1), (.int 5)])])]

end SpinelSem.FromRuby.SliceWiRevEach

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.SliceWiRevEach.Code

open SpinelSem

/-- `def slice_wi_rev(n, k, m)` を翻訳した Lean のコード（引数はローカル変数 `n`, `k`, `m`）。 -/
def «slice_wi_rev» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← rescueM (do
    sendBlock call (← dispatch call (← dispatch call (← dispatch call (← var "n") "times" []) "each_slice" [← var "k"]) "with_index" [← lit 1]) "reverse_each" [] (blockM ["s", "i"] ["s", "i"] (do
      let _ ← if (← binop .lt (← var "i") (← var "m")).truthy then (do
          raiseCM "IndexError" (← strLit "IndexError")
        ) else (do
          pure .nil
        )
      assign "t" (← binop .add (← var "t") (← dispatch call (← var "s") "length" []))
    ))
  ) [{ classes := ["IndexError"], var := none }] [
    (do
      pure .nil
    )]
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «slice_wi_rev_eq» (call : Callee) : denote call SliceWiRevEach.«slice_wi_rev».body = «slice_wi_rev» call := by
  simp only [SliceWiRevEach.«slice_wi_rev», «slice_wi_rev», denote_unfold] <;> rfl

/-- `def cons_wi_rev(n, k, m)` を翻訳した Lean のコード（引数はローカル変数 `n`, `k`, `m`）。 -/
def «cons_wi_rev» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← sendBlock call (← dispatch call (← dispatch call (← dispatch call (← var "n") "times" []) "each_cons" [← var "k"]) "with_index" [← lit 1]) "reverse_each" [] (blockM ["w", "i"] ["w", "i"] (do
    let _ ← if (← binop .lt (← var "i") (← var "m")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    assign "t" (← binop .add (← var "t") (← dispatch call (← var "w") "length" []))
  ))
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «cons_wi_rev_eq» (call : Callee) : denote call SliceWiRevEach.«cons_wi_rev».body = «cons_wi_rev» call := by
  simp only [SliceWiRevEach.«cons_wi_rev», «cons_wi_rev», denote_unfold] <;> rfl

end SpinelSem.FromRuby.SliceWiRevEach.Code
