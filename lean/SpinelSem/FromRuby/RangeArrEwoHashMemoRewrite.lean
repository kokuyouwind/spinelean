-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/range_arr_ewo_hash_memo_rewrite.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RangeArrEwoHashMemoRewrite

open SpinelSem

/-- `def range_mod_until(lo, up, k, t)` -/
def «range_mod_until» : MethodDef where
  name := "range_mod_until"
  params := ["lo", "up", "k", "t"]
  body := (.seq (.assign "m" (.hash [.nil])) (.seq (.sendBlock (.send (.range (.var "lo") (.var "up") false) "each_with_object" [(.var "m")]) "any?" [] ["x", "w"] ["x", "w"] (.seq (.ite (.binop .lt (.var "x") (.int 0)) (.brk .nil) .nil) (.seq (.send (.var "w") "[]=" [(.binop .mod (.var "x") (.var "k")), (.var "x")]) (.binop .gt (.var "x") (.var "t"))))) (.send (.var "m") "size" [])))

/-- `def parity_seen_count(xs)` -/
def «parity_seen_count» : MethodDef where
  name := "parity_seen_count"
  params := ["xs"]
  body := (.seq (.assign "m" (.hash [(.int 0)])) (.sendBlock (.send (.var "xs") "each_with_object" [(.var "m")]) "count" [] ["x", "w"] ["x", "w", "r"] (.seq (.ite (.binop .lt (.var "x") (.int 0)) (.brk (.int (-1))) .nil) (.seq (.assign "r" (.binop .mod (.var "x") (.int 2))) (.seq (.send (.var "w") "[]=" [(.var "r"), (.binop .add (.send (.var "w") "[]" [(.var "r")]) (.int 1))]) (.binop .gt (.send (.var "w") "[]" [(.var "r")]) (.int 1)))))))

/-- `def all_residues_index(xs)` -/
def «all_residues_index» : MethodDef where
  name := "all_residues_index"
  params := ["xs"]
  body := (.seq (.assign "m" (.hash [.nil])) (.sendBlock (.send (.var "xs") "each_with_object" [(.var "m")]) "find_index" [] ["x", "w"] ["x", "w"] (.seq (.ite (.binop .lt (.var "x") (.int 0)) (.brk .nil) .nil) (.seq (.send (.var "w") "[]=" [(.binop .mod (.var "x") (.int 3)), (.var "x")]) (.binop .eq (.send (.var "w") "size" []) (.int 3))))))

/-- `def parity_last_find(xs, t)` -/
def «parity_last_find» : MethodDef where
  name := "parity_last_find"
  params := ["xs", "t"]
  body := (.seq (.assign "m" (.hash [.nil])) (.sendBlock (.send (.var "xs") "each_with_object" [(.var "m")]) "find" [] ["x", "w"] ["x", "w"] (.seq (.ite (.binop .lt (.var "x") (.int 0)) (.brk .nil) .nil) (.seq (.send (.var "w") "[]=" [(.binop .mod (.var "x") (.int 2)), (.var "x")]) (.binop .gt (.var "x") (.var "t"))))))

/-- `tests/programs/range_arr_ewo_hash_memo_rewrite.rb` のプログラム全体。 -/
def program : Program := [
  .defn «range_mod_until»,
  .defn «parity_seen_count»,
  .defn «all_residues_index»,
  .defn «parity_last_find»,
  .expr (.pOut [(.call "range_mod_until" [(.int 1), (.int 9), (.int 3), (.int 20)])]),
  .expr (.pOut [(.call "range_mod_until" [(.int 1), (.int 9), (.int 4), (.int 2)])]),
  .expr (.pOut [(.call "range_mod_until" [(.int (-1)), (.int 5), (.int 3), (.int 2)])]),
  .expr (.pOut [(.call "range_mod_until" [(.int 5), (.int 1), (.int 3), (.int 0)])]),
  .expr (.pOut [(.call "parity_seen_count" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 6)])])]),
  .expr (.pOut [(.call "parity_seen_count" [(.arr [(.int 3), (.int 9), (.int (-1)), (.int 7)])])]),
  .expr (.pOut [(.call "parity_seen_count" [(.arr [])])]),
  .expr (.pOut [(.call "all_residues_index" [(.arr [(.int 3), (.int 6), (.int 1), (.int 4), (.int 2)])])]),
  .expr (.pOut [(.call "all_residues_index" [(.arr [(.int 3), (.int 6), (.int 9)])])]),
  .expr (.pOut [(.call "all_residues_index" [(.arr [(.int 1), (.int (-2)), (.int 3)])])]),
  .expr (.pOut [(.call "parity_last_find" [(.arr [(.int 1), (.int 3), (.int 2), (.int 4), (.int 9)]), (.int 5)])]),
  .expr (.pOut [(.call "parity_last_find" [(.arr [(.int 1), (.int 3)]), (.int 5)])]),
  .expr (.pOut [(.call "parity_last_find" [(.arr [(.int 1), (.int (-2)), (.int 8)]), (.int 5)])]),
  .expr (.pOut [(.call "parity_last_find" [(.arr []), (.int 5)])])]

end SpinelSem.FromRuby.RangeArrEwoHashMemoRewrite

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RangeArrEwoHashMemoRewrite.Code

open SpinelSem

/-- `def range_mod_until(lo, up, k, t)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `up`, `k`, `t`）。 -/
def «range_mod_until» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← hashLit [.nil])
  let _ ← sendBlock call (← dispatch call (← rangeM false (← var "lo") (← var "up")) "each_with_object" [← var "m"]) "any?" [] (blockM ["x", "w"] ["x", "w"] (do
    let _ ← if (← binop .lt (← var "x") (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "w") "[]=" [← binop .mod (← var "x") (← var "k"), ← var "x"]
    binop .gt (← var "x") (← var "t")
  ))
  dispatch call (← var "m") "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_mod_until_eq» (call : Callee) : denote call RangeArrEwoHashMemoRewrite.«range_mod_until».body = «range_mod_until» call := by
  simp only [RangeArrEwoHashMemoRewrite.«range_mod_until», «range_mod_until», denote_unfold] <;> rfl

/-- `def parity_seen_count(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «parity_seen_count» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← hashLit [← lit 0])
  sendBlock call (← dispatch call (← var "xs") "each_with_object" [← var "m"]) "count" [] (blockM ["x", "w"] ["x", "w", "r"] (do
    let _ ← if (← binop .lt (← var "x") (← lit 0)).truthy then (do
        breakM (← lit (-1))
      ) else (do
        pure .nil
      )
    let _ ← assign "r" (← binop .mod (← var "x") (← lit 2))
    let _ ← dispatch call (← var "w") "[]=" [← var "r", ← binop .add (← dispatch call (← var "w") "[]" [← var "r"]) (← lit 1)]
    binop .gt (← dispatch call (← var "w") "[]" [← var "r"]) (← lit 1)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «parity_seen_count_eq» (call : Callee) : denote call RangeArrEwoHashMemoRewrite.«parity_seen_count».body = «parity_seen_count» call := by
  simp only [RangeArrEwoHashMemoRewrite.«parity_seen_count», «parity_seen_count», denote_unfold] <;> rfl

/-- `def all_residues_index(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «all_residues_index» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← hashLit [.nil])
  sendBlock call (← dispatch call (← var "xs") "each_with_object" [← var "m"]) "find_index" [] (blockM ["x", "w"] ["x", "w"] (do
    let _ ← if (← binop .lt (← var "x") (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "w") "[]=" [← binop .mod (← var "x") (← lit 3), ← var "x"]
    binop .eq (← dispatch call (← var "w") "size" []) (← lit 3)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «all_residues_index_eq» (call : Callee) : denote call RangeArrEwoHashMemoRewrite.«all_residues_index».body = «all_residues_index» call := by
  simp only [RangeArrEwoHashMemoRewrite.«all_residues_index», «all_residues_index», denote_unfold] <;> rfl

/-- `def parity_last_find(xs, t)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `t`）。 -/
def «parity_last_find» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← hashLit [.nil])
  sendBlock call (← dispatch call (← var "xs") "each_with_object" [← var "m"]) "find" [] (blockM ["x", "w"] ["x", "w"] (do
    let _ ← if (← binop .lt (← var "x") (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "w") "[]=" [← binop .mod (← var "x") (← lit 2), ← var "x"]
    binop .gt (← var "x") (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «parity_last_find_eq» (call : Callee) : denote call RangeArrEwoHashMemoRewrite.«parity_last_find».body = «parity_last_find» call := by
  simp only [RangeArrEwoHashMemoRewrite.«parity_last_find», «parity_last_find», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RangeArrEwoHashMemoRewrite.Code
