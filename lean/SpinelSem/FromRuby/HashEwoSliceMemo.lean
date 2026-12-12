-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_ewo_slice_memo.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashEwoSliceMemo

open SpinelSem

/-- `def hash_ewo_slice_collect_until(h, k, t)` -/
def «hash_ewo_slice_collect_until» : MethodDef where
  name := "hash_ewo_slice_collect_until"
  params := ["h", "k", "t"]
  body := (.seq (.assign "m" (.arr [])) (.seq (.sendBlock (.send (.send (.var "h") "each_with_object" [(.var "m")]) "each_slice" [(.var "k")]) "any?" [] ["s"] ["s"] (.seq (.ite (.binop .lt (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.int 0)) (.brk .nil) .nil) (.seq (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) "<<" [(.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 1)])]) (.binop .gt (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.var "t"))))) (.send (.var "m") "size" [])))

/-- `def hash_ewo_slice_count_over_first(h, k)` -/
def «hash_ewo_slice_count_over_first» : MethodDef where
  name := "hash_ewo_slice_count_over_first"
  params := ["h", "k"]
  body := (.seq (.assign "m" (.arr [])) (.sendBlock (.send (.send (.var "h") "each_with_object" [(.var "m")]) "each_slice" [(.var "k")]) "count" [] ["s"] ["s"] (.seq (.ite (.binop .lt (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.int 0)) (.brk (.int (-1))) .nil) (.seq (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) "<<" [(.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 1)])]) (.binop .gt (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) "[]" [(.int 0)]))))))

/-- `def hash_ewo_slice_collect_index(h, k, u, t)` -/
def «hash_ewo_slice_collect_index» : MethodDef where
  name := "hash_ewo_slice_collect_index"
  params := ["h", "k", "u", "t"]
  body := (.seq (.assign "m" (.arr [])) (.seq (.sendBlock (.send (.send (.var "h") "each_with_object" [(.var "m")]) "each_slice" [(.var "k")]) "find_index" [] ["s"] ["s"] (.seq (.ite (.binop .gt (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.var "t")) (.brk .nil) .nil) (.seq (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) "<<" [(.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 1)])]) (.binop .eq (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.var "u"))))) (.send (.var "m") "size" [])))

/-- `def hash_ewo_slice_find(h, k, t)` -/
def «hash_ewo_slice_find» : MethodDef where
  name := "hash_ewo_slice_find"
  params := ["h", "k", "t"]
  body := (.seq (.assign "m" (.arr [])) (.sendBlock (.send (.send (.var "h") "each_with_object" [(.var "m")]) "each_slice" [(.var "k")]) "find" [] ["s"] ["s"] (.seq (.ite (.binop .lt (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.int 0)) (.brk .nil) .nil) (.seq (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) "<<" [(.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 1)])]) (.binop .gt (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.var "t"))))))

/-- `tests/programs/hash_ewo_slice_memo.rb` のプログラム全体。 -/
def program : Program := [
  .defn «hash_ewo_slice_collect_until»,
  .defn «hash_ewo_slice_count_over_first»,
  .defn «hash_ewo_slice_collect_index»,
  .defn «hash_ewo_slice_find»,
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 3), (.int 2), (.int 1), (.int 3), (.int 4), (.int 4), (.int 1), (.int 5), (.int 5)])),
  .expr (.assign "g" (.hash [.nil, (.int 1), (.int 3), (.int 2), (.int 9), (.int 3), (.int (-1)), (.int 4), (.int 7)])),
  .expr (.pOut [(.call "hash_ewo_slice_collect_until" [(.var "h"), (.int 2), (.int 9)])]),
  .expr (.pOut [(.call "hash_ewo_slice_collect_until" [(.var "h"), (.int 2), (.int 3)])]),
  .expr (.pOut [(.call "hash_ewo_slice_collect_until" [(.var "g"), (.int 2), (.int 99)])]),
  .expr (.pOut [(.call "hash_ewo_slice_count_over_first" [(.var "h"), (.int 2)])]),
  .expr (.pOut [(.call "hash_ewo_slice_count_over_first" [(.var "g"), (.int 2)])]),
  .expr (.pOut [(.call "hash_ewo_slice_collect_index" [(.var "h"), (.int 2), (.int 4), (.int 9)])]),
  .expr (.pOut [(.call "hash_ewo_slice_collect_index" [(.var "h"), (.int 2), (.int 4), (.int 3)])]),
  .expr (.pOut [(.call "hash_ewo_slice_find" [(.var "h"), (.int 2), (.int 3)])]),
  .expr (.pOut [(.call "hash_ewo_slice_find" [(.var "h"), (.int 2), (.int 4)])]),
  .expr (.pOut [(.call "hash_ewo_slice_find" [(.var "g"), (.int 2), (.int 99)])])]

end SpinelSem.FromRuby.HashEwoSliceMemo

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashEwoSliceMemo.Code

open SpinelSem

/-- `def hash_ewo_slice_collect_until(h, k, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `t`）。 -/
def «hash_ewo_slice_collect_until» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← arrLit [])
  let _ ← sendBlock call (← dispatch call (← dispatch call (← var "h") "each_with_object" [← var "m"]) "each_slice" [← var "k"]) "any?" [] (blockM ["s"] ["s"] (do
    let _ ← if (← binop .lt (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 1]) (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) "<<" [← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 1]]
    binop .gt (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 1]) (← var "t")
  ))
  dispatch call (← var "m") "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_ewo_slice_collect_until_eq» (call : Callee) : denote call HashEwoSliceMemo.«hash_ewo_slice_collect_until».body = «hash_ewo_slice_collect_until» call := by
  simp only [HashEwoSliceMemo.«hash_ewo_slice_collect_until», «hash_ewo_slice_collect_until», denote_unfold] <;> rfl

/-- `def hash_ewo_slice_count_over_first(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «hash_ewo_slice_count_over_first» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← arrLit [])
  sendBlock call (← dispatch call (← dispatch call (← var "h") "each_with_object" [← var "m"]) "each_slice" [← var "k"]) "count" [] (blockM ["s"] ["s"] (do
    let _ ← if (← binop .lt (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 1]) (← lit 0)).truthy then (do
        breakM (← lit (-1))
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) "<<" [← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 1]]
    binop .gt (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 1]) (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) "[]" [← lit 0])
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_ewo_slice_count_over_first_eq» (call : Callee) : denote call HashEwoSliceMemo.«hash_ewo_slice_count_over_first».body = «hash_ewo_slice_count_over_first» call := by
  simp only [HashEwoSliceMemo.«hash_ewo_slice_count_over_first», «hash_ewo_slice_count_over_first», denote_unfold] <;> rfl

/-- `def hash_ewo_slice_collect_index(h, k, u, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `u`, `t`）。 -/
def «hash_ewo_slice_collect_index» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← arrLit [])
  let _ ← sendBlock call (← dispatch call (← dispatch call (← var "h") "each_with_object" [← var "m"]) "each_slice" [← var "k"]) "find_index" [] (blockM ["s"] ["s"] (do
    let _ ← if (← binop .gt (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 1]) (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) "<<" [← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 1]]
    binop .eq (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 1]) (← var "u")
  ))
  dispatch call (← var "m") "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_ewo_slice_collect_index_eq» (call : Callee) : denote call HashEwoSliceMemo.«hash_ewo_slice_collect_index».body = «hash_ewo_slice_collect_index» call := by
  simp only [HashEwoSliceMemo.«hash_ewo_slice_collect_index», «hash_ewo_slice_collect_index», denote_unfold] <;> rfl

/-- `def hash_ewo_slice_find(h, k, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `t`）。 -/
def «hash_ewo_slice_find» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← arrLit [])
  sendBlock call (← dispatch call (← dispatch call (← var "h") "each_with_object" [← var "m"]) "each_slice" [← var "k"]) "find" [] (blockM ["s"] ["s"] (do
    let _ ← if (← binop .lt (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 1]) (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) "<<" [← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 1]]
    binop .gt (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 1]) (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_ewo_slice_find_eq» (call : Callee) : denote call HashEwoSliceMemo.«hash_ewo_slice_find».body = «hash_ewo_slice_find» call := by
  simp only [HashEwoSliceMemo.«hash_ewo_slice_find», «hash_ewo_slice_find», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashEwoSliceMemo.Code
