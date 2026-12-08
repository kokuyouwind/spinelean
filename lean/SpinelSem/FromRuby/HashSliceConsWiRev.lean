-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_slice_cons_wi_rev.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashSliceConsWiRev

open SpinelSem

/-- `def hash_slice_wi_rev(h, k, m)` -/
def «hash_slice_wi_rev» : MethodDef where
  name := "hash_slice_wi_rev"
  params := ["h", "k", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.rescue (.sendBlock (.send (.send (.var "h") "each_slice" [(.var "k")]) "with_index" [(.int 1)]) "reverse_each" [] ["s", "i"] ["s", "i"] (.seq (.ite (.binop .lt (.var "i") (.var "m")) (.raiseC "IndexError" (.str "IndexError")) .nil) (.assign "t" (.binop .add (.var "t") (.send (.var "s") "length" []))))) [{ classes := ["IndexError"], var := none }] [.nil]) (.var "t")))

/-- `def hash_cons_wi_rev(h, k, m)` -/
def «hash_cons_wi_rev» : MethodDef where
  name := "hash_cons_wi_rev"
  params := ["h", "k", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.sendBlock (.send (.send (.var "h") "each_cons" [(.var "k")]) "with_index" [(.int 1)]) "reverse_each" [] ["w", "i"] ["w", "i"] (.seq (.ite (.binop .lt (.var "i") (.var "m")) (.brk .nil) .nil) (.assign "t" (.binop .add (.var "t") (.send (.var "w") "length" []))))) (.var "t")))

/-- `tests/programs/hash_slice_cons_wi_rev.rb` のプログラム全体。 -/
def program : Program := [
  .defn «hash_slice_wi_rev»,
  .defn «hash_cons_wi_rev»,
  .expr (.pOut [(.call "hash_slice_wi_rev" [(.hash [.nil, (.int 1), (.int 2), (.int 3), (.int 4), (.int 5), (.int 6), (.int 7), (.int 8), (.int 9), (.int 10)]), (.int 2), (.int 2)]), (.call "hash_slice_wi_rev" [(.hash [.nil, (.int 1), (.int 2), (.int 3), (.int 4), (.int 5), (.int 6)]), (.int 2), (.int 0)])]),
  .expr (.pOut [(.call "hash_slice_wi_rev" [(.hash [.nil]), (.int 3), (.int 1)]), (.call "hash_slice_wi_rev" [(.hash [.nil, (.int 1), (.int 1), (.int 2), (.int 2), (.int 3), (.int 3), (.int 4), (.int 4)]), (.int 3), (.int 3)])]),
  .expr (.pOut [(.call "hash_cons_wi_rev" [(.hash [.nil, (.int 1), (.int 2), (.int 3), (.int 4), (.int 5), (.int 6), (.int 7), (.int 8), (.int 9), (.int 10)]), (.int 2), (.int 2)]), (.call "hash_cons_wi_rev" [(.hash [.nil, (.int 1), (.int 2), (.int 3), (.int 4), (.int 5), (.int 6)]), (.int 2), (.int 0)])]),
  .expr (.pOut [(.call "hash_cons_wi_rev" [(.hash [.nil, (.int 1), (.int 2)]), (.int 2), (.int 1)]), (.call "hash_cons_wi_rev" [(.hash [.nil, (.int 1), (.int 1), (.int 2), (.int 2), (.int 3), (.int 3), (.int 4), (.int 4)]), (.int 1), (.int 5)])])]

end SpinelSem.FromRuby.HashSliceConsWiRev

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashSliceConsWiRev.Code

open SpinelSem

/-- `def hash_slice_wi_rev(h, k, m)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `m`）。 -/
def «hash_slice_wi_rev» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← rescueM (do
    sendBlock call (← dispatch call (← dispatch call (← var "h") "each_slice" [← var "k"]) "with_index" [← lit 1]) "reverse_each" [] (blockM ["s", "i"] ["s", "i"] (do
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
theorem «hash_slice_wi_rev_eq» (call : Callee) : denote call HashSliceConsWiRev.«hash_slice_wi_rev».body = «hash_slice_wi_rev» call := by
  simp only [HashSliceConsWiRev.«hash_slice_wi_rev», «hash_slice_wi_rev», denote_unfold] <;> rfl

/-- `def hash_cons_wi_rev(h, k, m)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `m`）。 -/
def «hash_cons_wi_rev» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← sendBlock call (← dispatch call (← dispatch call (← var "h") "each_cons" [← var "k"]) "with_index" [← lit 1]) "reverse_each" [] (blockM ["w", "i"] ["w", "i"] (do
    let _ ← if (← binop .lt (← var "i") (← var "m")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    assign "t" (← binop .add (← var "t") (← dispatch call (← var "w") "length" []))
  ))
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_cons_wi_rev_eq» (call : Callee) : denote call HashSliceConsWiRev.«hash_cons_wi_rev».body = «hash_cons_wi_rev» call := by
  simp only [HashSliceConsWiRev.«hash_cons_wi_rev», «hash_cons_wi_rev», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashSliceConsWiRev.Code
