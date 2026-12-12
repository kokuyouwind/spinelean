-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_ewi_slice_cons.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashEwiSliceCons

open SpinelSem

/-- `def hash_ewi_slice_any(h, k, t)` -/
def «hash_ewi_slice_any» : MethodDef where
  name := "hash_ewi_slice_any"
  params := ["h", "k", "t"]
  body := (.sendBlock (.send (.send (.var "h") "each_with_index" []) "each_slice" [(.var "k")]) "any?" [] ["s"] ["s"] (.seq (.ite (.binop .lt (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.var "t")) (.brk .nil) .nil) (.binop .gt (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]))))

/-- `def hash_ewi_slice_find(h, k, t)` -/
def «hash_ewi_slice_find» : MethodDef where
  name := "hash_ewi_slice_find"
  params := ["h", "k", "t"]
  body := (.sendBlock (.send (.send (.var "h") "each_with_index" []) "each_slice" [(.var "k")]) "find" [] ["s"] ["s"] (.seq (.ite (.binop .lt (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.int 0)) (.brk .nil) .nil) (.binop .gt (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.var "t"))))

/-- `def hash_ewi_cons_count_up(h, k)` -/
def «hash_ewi_cons_count_up» : MethodDef where
  name := "hash_ewi_cons_count_up"
  params := ["h", "k"]
  body := (.sendBlock (.send (.send (.var "h") "each_with_index" []) "each_cons" [(.var "k")]) "count" [] ["s"] ["s"] (.seq (.ite (.binop .lt (.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.int 0)) (.brk (.int (-1))) .nil) (.binop .lt (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]" [(.int 1)]))))

/-- `def hash_ewi_cons_index(h, k, u, t)` -/
def «hash_ewi_cons_index» : MethodDef where
  name := "hash_ewi_cons_index"
  params := ["h", "k", "u", "t"]
  body := (.sendBlock (.send (.send (.var "h") "each_with_index" []) "each_cons" [(.var "k")]) "find_index" [] ["s"] ["s"] (.seq (.ite (.binop .gt (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 1)]) (.var "t")) (.brk .nil) .nil) (.binop .eq (.send (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.var "u"))))

/-- `tests/programs/hash_ewi_slice_cons.rb` のプログラム全体。 -/
def program : Program := [
  .defn «hash_ewi_slice_any»,
  .defn «hash_ewi_slice_find»,
  .defn «hash_ewi_cons_count_up»,
  .defn «hash_ewi_cons_index»,
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 3), (.int 2), (.int 1), (.int 3), (.int 4), (.int 4), (.int 1), (.int 5), (.int 5)])),
  .expr (.assign "g" (.hash [.nil, (.int 1), (.int 3), (.int 2), (.int 9), (.int 3), (.int (-1)), (.int 4), (.int 7)])),
  .expr (.assign "f" (.hash [.nil, (.int 1), (.int 0), (.int 2), (.int 5), (.int 3), (.int 1), (.int 4), (.int 5)])),
  .expr (.pOut [(.call "hash_ewi_slice_any" [(.var "h"), (.int 2), (.int 0)])]),
  .expr (.pOut [(.call "hash_ewi_slice_any" [(.var "f"), (.int 2), (.int 0)])]),
  .expr (.pOut [(.call "hash_ewi_slice_any" [(.var "f"), (.int 2), (.int 1)])]),
  .expr (.pOut [(.call "hash_ewi_slice_find" [(.var "h"), (.int 2), (.int 3)])]),
  .expr (.pOut [(.call "hash_ewi_slice_find" [(.var "g"), (.int 2), (.int 99)])]),
  .expr (.pOut [(.call "hash_ewi_cons_count_up" [(.var "h"), (.int 2)])]),
  .expr (.pOut [(.call "hash_ewi_cons_count_up" [(.var "g"), (.int 3)])]),
  .expr (.pOut [(.call "hash_ewi_cons_index" [(.var "h"), (.int 2), (.int 4), (.int 9)])]),
  .expr (.pOut [(.call "hash_ewi_cons_index" [(.var "h"), (.int 3), (.int 5), (.int 2)])])]

end SpinelSem.FromRuby.HashEwiSliceCons

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashEwiSliceCons.Code

open SpinelSem

/-- `def hash_ewi_slice_any(h, k, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `t`）。 -/
def «hash_ewi_slice_any» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "h") "each_with_index" []) "each_slice" [← var "k"]) "any?" [] (blockM ["s"] ["s"] (do
    let _ ← if (← binop .lt (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 1]) (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .gt (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 1]) (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1])
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_ewi_slice_any_eq» (call : Callee) : denote call HashEwiSliceCons.«hash_ewi_slice_any».body = «hash_ewi_slice_any» call := by
  simp only [HashEwiSliceCons.«hash_ewi_slice_any», «hash_ewi_slice_any», denote_unfold] <;> rfl

/-- `def hash_ewi_slice_find(h, k, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `t`）。 -/
def «hash_ewi_slice_find» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "h") "each_with_index" []) "each_slice" [← var "k"]) "find" [] (blockM ["s"] ["s"] (do
    let _ ← if (← binop .lt (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 1]) (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .gt (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 1]) (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_ewi_slice_find_eq» (call : Callee) : denote call HashEwiSliceCons.«hash_ewi_slice_find».body = «hash_ewi_slice_find» call := by
  simp only [HashEwiSliceCons.«hash_ewi_slice_find», «hash_ewi_slice_find», denote_unfold] <;> rfl

/-- `def hash_ewi_cons_count_up(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «hash_ewi_cons_count_up» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "h") "each_with_index" []) "each_cons" [← var "k"]) "count" [] (blockM ["s"] ["s"] (do
    let _ ← if (← binop .lt (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]" [← lit 1]) (← lit 0)).truthy then (do
        breakM (← lit (-1))
      ) else (do
        pure .nil
      )
    binop .lt (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 1]) (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]" [← lit 1])
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_ewi_cons_count_up_eq» (call : Callee) : denote call HashEwiSliceCons.«hash_ewi_cons_count_up».body = «hash_ewi_cons_count_up» call := by
  simp only [HashEwiSliceCons.«hash_ewi_cons_count_up», «hash_ewi_cons_count_up», denote_unfold] <;> rfl

/-- `def hash_ewi_cons_index(h, k, u, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `u`, `t`）。 -/
def «hash_ewi_cons_index» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "h") "each_with_index" []) "each_cons" [← var "k"]) "find_index" [] (blockM ["s"] ["s"] (do
    let _ ← if (← binop .gt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 1]) (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .eq (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 0]) "[]" [← lit 1]) (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_ewi_cons_index_eq» (call : Callee) : denote call HashEwiSliceCons.«hash_ewi_cons_index».body = «hash_ewi_cons_index» call := by
  simp only [HashEwiSliceCons.«hash_ewi_cons_index», «hash_ewi_cons_index», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashEwiSliceCons.Code
