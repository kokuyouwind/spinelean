-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_slice_cons_contents.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashSliceConsContents

open SpinelSem

/-- `def hash_slice_first_vals(h, k, m)` -/
def «hash_slice_first_vals» : MethodDef where
  name := "hash_slice_first_vals"
  params := ["h", "k", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.rescue (.sendBlock (.send (.send (.var "h") "each_slice" [(.var "k")]) "with_index" [(.int 1)]) "reverse_each" [] ["s", "i"] ["s", "i"] (.seq (.ite (.binop .lt (.var "i") (.var "m")) (.raiseC "IndexError" (.str "IndexError")) .nil) (.assign "t" (.binop .add (.var "t") (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]))))) [{ classes := ["IndexError"], var := none }] [.nil]) (.var "t")))

/-- `def hash_cons_first_keys(h, k, m)` -/
def «hash_cons_first_keys» : MethodDef where
  name := "hash_cons_first_keys"
  params := ["h", "k", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.sendBlock (.send (.send (.var "h") "each_cons" [(.var "k")]) "with_index" [(.int 1)]) "reverse_each" [] ["w", "i"] ["w", "i"] (.seq (.ite (.binop .lt (.var "i") (.var "m")) (.brk .nil) .nil) (.assign "t" (.binop .add (.var "t") (.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 0)]))))) (.var "t")))

/-- `def hash_cons_vals_into(h, k, m)` -/
def «hash_cons_vals_into» : MethodDef where
  name := "hash_cons_vals_into"
  params := ["h", "k", "m"]
  body := (.seq (.assign "e" (.send (.send (.var "h") "each_cons" [(.var "k")]) "with_index" [(.int 1)])) (.seq (.assign "r" (.arr [])) (.seq (.sendBlock (.var "e") "reverse_each" [] ["w", "i"] ["w", "i"] (.seq (.ite (.binop .lt (.var "i") (.var "m")) (.brk .nil) .nil) (.send (.var "r") "<<" [(.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 1)])]))) (.var "r"))))

/-- `tests/programs/hash_slice_cons_contents.rb` のプログラム全体。 -/
def program : Program := [
  .defn «hash_slice_first_vals»,
  .defn «hash_cons_first_keys»,
  .defn «hash_cons_vals_into»,
  .expr (.pOut [(.call "hash_slice_first_vals" [(.hash [.nil, (.int 1), (.int 2), (.int 3), (.int 4), (.int 5), (.int 6), (.int 7), (.int 8), (.int 9), (.int 10)]), (.int 2), (.int 2)]), (.call "hash_slice_first_vals" [(.hash [.nil, (.int 1), (.int 2), (.int 3), (.int 4), (.int 5), (.int 6)]), (.int 2), (.int 0)])]),
  .expr (.pOut [(.call "hash_slice_first_vals" [(.hash [.nil]), (.int 3), (.int 1)]), (.call "hash_slice_first_vals" [(.hash [.nil, (.int 1), (.int 1), (.int 2), (.int 20), (.int 3), (.int 300), (.int 4), (.int 4000)]), (.int 3), (.int 3)])]),
  .expr (.pOut [(.call "hash_cons_first_keys" [(.hash [.nil, (.int 1), (.int 2), (.int 3), (.int 4), (.int 5), (.int 6), (.int 7), (.int 8), (.int 9), (.int 10)]), (.int 2), (.int 2)]), (.call "hash_cons_first_keys" [(.hash [.nil, (.int 1), (.int 2), (.int 3), (.int 4), (.int 5), (.int 6)]), (.int 2), (.int 0)])]),
  .expr (.pOut [(.call "hash_cons_first_keys" [(.hash [.nil, (.int 1), (.int 2)]), (.int 2), (.int 1)]), (.call "hash_cons_first_keys" [(.hash [.nil, (.int 10), (.int 1), (.int 20), (.int 2), (.int 30), (.int 3), (.int 40), (.int 4)]), (.int 1), (.int 2)])]),
  .expr (.pOut [(.call "hash_cons_vals_into" [(.hash [.nil, (.int 1), (.int 2), (.int 3), (.int 4), (.int 5), (.int 6), (.int 7), (.int 8), (.int 9), (.int 10)]), (.int 2), (.int 2)]), (.call "hash_cons_vals_into" [(.hash [.nil, (.int 1), (.int 2)]), (.int 2), (.int 1)])]),
  .expr (.pOut [(.call "hash_cons_vals_into" [(.hash [.nil, (.int 1), (.int 10), (.int 2), (.int 20), (.int 3), (.int 30)]), (.int 1), (.int 0)])])]

end SpinelSem.FromRuby.HashSliceConsContents

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashSliceConsContents.Code

open SpinelSem

/-- `def hash_slice_first_vals(h, k, m)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `m`）。 -/
def «hash_slice_first_vals» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← rescueM (do
    sendBlock call (← dispatch call (← dispatch call (← var "h") "each_slice" [← var "k"]) "with_index" [← lit 1]) "reverse_each" [] (blockM ["s", "i"] ["s", "i"] (do
      let _ ← if (← binop .lt (← var "i") (← var "m")).truthy then (do
          raiseCM "IndexError" (← strLit "IndexError")
        ) else (do
          pure .nil
        )
      assign "t" (← binop .add (← var "t") (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]))
    ))
  ) [{ classes := ["IndexError"], var := none }] [
    (do
      pure .nil
    )]
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_slice_first_vals_eq» (call : Callee) : denote call HashSliceConsContents.«hash_slice_first_vals».body = «hash_slice_first_vals» call := by
  simp only [HashSliceConsContents.«hash_slice_first_vals», «hash_slice_first_vals», denote_unfold] <;> rfl

/-- `def hash_cons_first_keys(h, k, m)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `m`）。 -/
def «hash_cons_first_keys» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← sendBlock call (← dispatch call (← dispatch call (← var "h") "each_cons" [← var "k"]) "with_index" [← lit 1]) "reverse_each" [] (blockM ["w", "i"] ["w", "i"] (do
    let _ ← if (← binop .lt (← var "i") (← var "m")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    assign "t" (← binop .add (← var "t") (← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "[]" [← lit 0]))
  ))
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_cons_first_keys_eq» (call : Callee) : denote call HashSliceConsContents.«hash_cons_first_keys».body = «hash_cons_first_keys» call := by
  simp only [HashSliceConsContents.«hash_cons_first_keys», «hash_cons_first_keys», denote_unfold] <;> rfl

/-- `def hash_cons_vals_into(h, k, m)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `m`）。 -/
def «hash_cons_vals_into» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← dispatch call (← var "h") "each_cons" [← var "k"]) "with_index" [← lit 1])
  let _ ← assign "r" (← arrLit [])
  let _ ← sendBlock call (← var "e") "reverse_each" [] (blockM ["w", "i"] ["w", "i"] (do
    let _ ← if (← binop .lt (← var "i") (← var "m")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    dispatch call (← var "r") "<<" [← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "[]" [← lit 1]]
  ))
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_cons_vals_into_eq» (call : Callee) : denote call HashSliceConsContents.«hash_cons_vals_into».body = «hash_cons_vals_into» call := by
  simp only [HashSliceConsContents.«hash_cons_vals_into», «hash_cons_vals_into», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashSliceConsContents.Code
