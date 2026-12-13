-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/ewi_cons_head_mutate.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EwiConsHeadMutate

open SpinelSem

/-- `def arr_ewi_cons_head_any(xs, k, t)` -/
def «arr_ewi_cons_head_any» : MethodDef where
  name := "arr_ewi_cons_head_any"
  params := ["xs", "k", "t"]
  body := (.sendBlock (.send (.send (.var "xs") "each_with_index" []) "each_cons" [(.var "k")]) "any?" [] ["s"] ["s"] (.seq (.ite (.binop .lt (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) (.int 0)) (.brk .nil) .nil) (.seq (.send (.send (.var "s") "[]" [(.int 0)]) "[]=" [(.int 0), (.send (.send (.var "s") "last" []) "[]" [(.int 0)])]) (.binop .gt (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) (.var "t")))))

/-- `def range_ewi_cons_head_count(lo, up, k, t)` -/
def «range_ewi_cons_head_count» : MethodDef where
  name := "range_ewi_cons_head_count"
  params := ["lo", "up", "k", "t"]
  body := (.sendBlock (.send (.send (.range (.var "lo") (.var "up") false) "each_with_index" []) "each_cons" [(.var "k")]) "count" [] ["s"] ["s"] (.seq (.send (.send (.var "s") "[]" [(.int 0)]) "[]=" [(.int 0), (.send (.send (.var "s") "last" []) "[]" [(.int 0)])]) (.binop .gt (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) (.var "t"))))

/-- `def hash_ewi_cons_head_index(h, k, u, t)` -/
def «hash_ewi_cons_head_index» : MethodDef where
  name := "hash_ewi_cons_head_index"
  params := ["h", "k", "u", "t"]
  body := (.sendBlock (.send (.send (.var "h") "each_with_index" []) "each_cons" [(.var "k")]) "find_index" [] ["s"] ["s"] (.seq (.ite (.binop .gt (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) (.var "t")) (.brk .nil) .nil) (.seq (.send (.send (.var "s") "[]" [(.int 0)]) "[]=" [(.int 0), (.send (.send (.var "s") "last" []) "[]" [(.int 0)])]) (.binop .eq (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.var "u")))))

/-- `def hash_ewi_cons_head_count(h, k, t)` -/
def «hash_ewi_cons_head_count» : MethodDef where
  name := "hash_ewi_cons_head_count"
  params := ["h", "k", "t"]
  body := (.sendBlock (.send (.send (.var "h") "each_with_index" []) "each_cons" [(.var "k")]) "count" [] ["s"] ["s"] (.seq (.send (.send (.var "s") "[]" [(.int 0)]) "[]=" [(.int 0), (.send (.send (.var "s") "last" []) "[]" [(.int 0)])]) (.binop .gt (.send (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)]) "[]" [(.int 1)]) (.var "t"))))

/-- `tests/programs/ewi_cons_head_mutate.rb` のプログラム全体。 -/
def program : Program := [
  .defn «arr_ewi_cons_head_any»,
  .defn «range_ewi_cons_head_count»,
  .defn «hash_ewi_cons_head_index»,
  .defn «hash_ewi_cons_head_count»,
  .expr (.assign "xs" (.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)])),
  .expr (.assign "ys" (.arr [(.int 3), (.int 9), (.int (-1)), (.int 7)])),
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 8), (.int 3), (.int 2), (.int 4), (.int 9)])),
  .expr (.pOut [(.call "arr_ewi_cons_head_any" [(.var "xs"), (.int 2), (.int 4)])]),
  .expr (.pOut [(.call "arr_ewi_cons_head_any" [(.var "xs"), (.int 3), (.int 5)])]),
  .expr (.pOut [(.call "arr_ewi_cons_head_any" [(.var "ys"), (.int 2), (.int 99)])]),
  .expr (.pOut [(.call "range_ewi_cons_head_count" [(.int 1), (.int 6), (.int 2), (.int 3)])]),
  .expr (.pOut [(.call "range_ewi_cons_head_count" [(.int 5), (.int 9), (.int 3), (.int 6)])]),
  .expr (.pOut [(.call "hash_ewi_cons_head_index" [(.var "h"), (.int 2), (.int 9), (.int 5)])]),
  .expr (.pOut [(.call "hash_ewi_cons_head_index" [(.var "h"), (.int 2), (.int 9), (.int 1)])]),
  .expr (.pOut [(.call "hash_ewi_cons_head_count" [(.var "h"), (.int 2), (.int 4)])]),
  .expr (.pOut [(.call "hash_ewi_cons_head_count" [(.var "h"), (.int 3), (.int 4)])]),
  .expr (.pOut [(.var "xs")]),
  .expr (.pOut [(.var "h")])]

end SpinelSem.FromRuby.EwiConsHeadMutate

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EwiConsHeadMutate.Code

open SpinelSem

/-- `def arr_ewi_cons_head_any(xs, k, t)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `k`, `t`）。 -/
def «arr_ewi_cons_head_any» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "xs") "each_with_index" []) "each_cons" [← var "k"]) "any?" [] (blockM ["s"] ["s"] (do
    let _ ← if (← binop .lt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]=" [← lit 0, ← dispatch call (← dispatch call (← var "s") "last" []) "[]" [← lit 0]]
    binop .gt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_ewi_cons_head_any_eq» (call : Callee) : denote call EwiConsHeadMutate.«arr_ewi_cons_head_any».body = «arr_ewi_cons_head_any» call := by
  simp only [EwiConsHeadMutate.«arr_ewi_cons_head_any», «arr_ewi_cons_head_any», denote_unfold] <;> rfl

/-- `def range_ewi_cons_head_count(lo, up, k, t)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `up`, `k`, `t`）。 -/
def «range_ewi_cons_head_count» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← rangeM false (← var "lo") (← var "up")) "each_with_index" []) "each_cons" [← var "k"]) "count" [] (blockM ["s"] ["s"] (do
    let _ ← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]=" [← lit 0, ← dispatch call (← dispatch call (← var "s") "last" []) "[]" [← lit 0]]
    binop .gt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_ewi_cons_head_count_eq» (call : Callee) : denote call EwiConsHeadMutate.«range_ewi_cons_head_count».body = «range_ewi_cons_head_count» call := by
  simp only [EwiConsHeadMutate.«range_ewi_cons_head_count», «range_ewi_cons_head_count», denote_unfold] <;> rfl

/-- `def hash_ewi_cons_head_index(h, k, u, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `u`, `t`）。 -/
def «hash_ewi_cons_head_index» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "h") "each_with_index" []) "each_cons" [← var "k"]) "find_index" [] (blockM ["s"] ["s"] (do
    let _ ← if (← binop .gt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]=" [← lit 0, ← dispatch call (← dispatch call (← var "s") "last" []) "[]" [← lit 0]]
    binop .eq (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 1]) (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_ewi_cons_head_index_eq» (call : Callee) : denote call EwiConsHeadMutate.«hash_ewi_cons_head_index».body = «hash_ewi_cons_head_index» call := by
  simp only [EwiConsHeadMutate.«hash_ewi_cons_head_index», «hash_ewi_cons_head_index», denote_unfold] <;> rfl

/-- `def hash_ewi_cons_head_count(h, k, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `t`）。 -/
def «hash_ewi_cons_head_count» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "h") "each_with_index" []) "each_cons" [← var "k"]) "count" [] (blockM ["s"] ["s"] (do
    let _ ← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]=" [← lit 0, ← dispatch call (← dispatch call (← var "s") "last" []) "[]" [← lit 0]]
    binop .gt (← dispatch call (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]) "[]" [← lit 1]) (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_ewi_cons_head_count_eq» (call : Callee) : denote call EwiConsHeadMutate.«hash_ewi_cons_head_count».body = «hash_ewi_cons_head_count» call := by
  simp only [EwiConsHeadMutate.«hash_ewi_cons_head_count», «hash_ewi_cons_head_count», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EwiConsHeadMutate.Code
