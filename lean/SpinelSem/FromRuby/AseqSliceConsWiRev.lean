-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/aseq_slice_cons_wi_rev.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.AseqSliceConsWiRev

open SpinelSem

/-- `def aseq_slice_wi_rev(lo, up, sp, k, m)` -/
def «aseq_slice_wi_rev» : MethodDef where
  name := "aseq_slice_wi_rev"
  params := ["lo", "up", "sp", "k", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.rescue (.sendBlock (.send (.send (.send (.var "lo") "step" [(.var "up"), (.var "sp")]) "each_slice" [(.var "k")]) "with_index" [(.int 1)]) "reverse_each" [] ["s", "i"] ["s", "i"] (.seq (.ite (.binop .lt (.var "i") (.var "m")) (.raiseC "IndexError" (.str "IndexError")) .nil) (.assign "t" (.binop .add (.var "t") (.send (.var "s") "length" []))))) [{ classes := ["IndexError"], var := none }] [.nil]) (.var "t")))

/-- `def aseq_cons_wi_rev(lo, up, sp, k, m)` -/
def «aseq_cons_wi_rev» : MethodDef where
  name := "aseq_cons_wi_rev"
  params := ["lo", "up", "sp", "k", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.sendBlock (.send (.send (.send (.var "lo") "step" [(.var "up"), (.var "sp")]) "each_cons" [(.var "k")]) "with_index" [(.int 1)]) "reverse_each" [] ["w", "i"] ["w", "i"] (.seq (.ite (.binop .lt (.var "i") (.var "m")) (.brk .nil) .nil) (.assign "t" (.binop .add (.var "t") (.send (.var "w") "length" []))))) (.var "t")))

/-- `tests/programs/aseq_slice_cons_wi_rev.rb` のプログラム全体。 -/
def program : Program := [
  .defn «aseq_slice_wi_rev»,
  .defn «aseq_cons_wi_rev»,
  .expr (.pOut [(.call "aseq_slice_wi_rev" [(.int 1), (.int 10), (.int 3), (.int 2), (.int 2)]), (.call "aseq_slice_wi_rev" [(.int 10), (.int 1), (.int (-3)), (.int 3), (.int 0)]), (.call "aseq_slice_wi_rev" [(.int 5), (.int 4), (.int 1), (.int 2), (.int 1)])]),
  .expr (.pOut [(.call "aseq_slice_wi_rev" [(.int 0), (.int 20), (.int 2), (.int 4), (.int 2)]), (.call "aseq_slice_wi_rev" [(.int 1), (.int 3), (.int 1), (.int 1), (.int 9)])]),
  .expr (.pOut [(.call "aseq_cons_wi_rev" [(.int 1), (.int 10), (.int 3), (.int 2), (.int 2)]), (.call "aseq_cons_wi_rev" [(.int 10), (.int 1), (.int (-3)), (.int 3), (.int 0)]), (.call "aseq_cons_wi_rev" [(.int 5), (.int 4), (.int 1), (.int 2), (.int 1)])]),
  .expr (.pOut [(.call "aseq_cons_wi_rev" [(.int 0), (.int 20), (.int 5), (.int 3), (.int 3)]), (.call "aseq_cons_wi_rev" [(.int 2), (.int 3), (.int 1), (.int 3), (.int 1)])])]

end SpinelSem.FromRuby.AseqSliceConsWiRev

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.AseqSliceConsWiRev.Code

open SpinelSem

/-- `def aseq_slice_wi_rev(lo, up, sp, k, m)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `up`, `sp`, `k`, `m`）。 -/
def «aseq_slice_wi_rev» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← rescueM (do
    sendBlock call (← dispatch call (← dispatch call (← dispatch call (← var "lo") "step" [← var "up", ← var "sp"]) "each_slice" [← var "k"]) "with_index" [← lit 1]) "reverse_each" [] (blockM ["s", "i"] ["s", "i"] (do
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
theorem «aseq_slice_wi_rev_eq» (call : Callee) : denote call AseqSliceConsWiRev.«aseq_slice_wi_rev».body = «aseq_slice_wi_rev» call := by
  simp only [AseqSliceConsWiRev.«aseq_slice_wi_rev», «aseq_slice_wi_rev», denote_unfold] <;> rfl

/-- `def aseq_cons_wi_rev(lo, up, sp, k, m)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `up`, `sp`, `k`, `m`）。 -/
def «aseq_cons_wi_rev» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← sendBlock call (← dispatch call (← dispatch call (← dispatch call (← var "lo") "step" [← var "up", ← var "sp"]) "each_cons" [← var "k"]) "with_index" [← lit 1]) "reverse_each" [] (blockM ["w", "i"] ["w", "i"] (do
    let _ ← if (← binop .lt (← var "i") (← var "m")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    assign "t" (← binop .add (← var "t") (← dispatch call (← var "w") "length" []))
  ))
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «aseq_cons_wi_rev_eq» (call : Callee) : denote call AseqSliceConsWiRev.«aseq_cons_wi_rev».body = «aseq_cons_wi_rev» call := by
  simp only [AseqSliceConsWiRev.«aseq_cons_wi_rev», «aseq_cons_wi_rev», denote_unfold] <;> rfl

end SpinelSem.FromRuby.AseqSliceConsWiRev.Code
