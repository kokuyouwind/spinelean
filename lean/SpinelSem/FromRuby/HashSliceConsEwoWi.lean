-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_slice_cons_ewo_wi.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashSliceConsEwoWi

open SpinelSem

/-- `def hash_slice_wi_collect(h, k, t)` -/
def «hash_slice_wi_collect» : MethodDef where
  name := "hash_slice_wi_collect"
  params := ["h", "k", "t"]
  body := (.seq (.assign "m" (.arr [])) (.seq (.sendBlock (.send (.send (.send (.var "h") "each_slice" [(.var "k")]) "each_with_object" [(.var "m")]) "with_index" [(.int 1)]) "any?" [] ["%d0", "i"] ["s", "w", "i", "%d0"] (.seq (.masgn [(.var "s"), (.var "w")] [(.var "%d0")]) (.seq (.ite (.binop .lt (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) (.int 0)) (.brk .nil) .nil) (.seq (.send (.var "w") "<<" [(.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)])]) (.binop .gt (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) (.binop .add (.var "t") (.var "i"))))))) (.send (.var "m") "size" [])))

/-- `def hash_cons_ewi_count_up(h)` -/
def «hash_cons_ewi_count_up» : MethodDef where
  name := "hash_cons_ewi_count_up"
  params := ["h"]
  body := (.seq (.assign "m" (.arr [])) (.sendBlock (.send (.send (.send (.var "h") "each_cons" [(.int 2)]) "each_with_object" [(.var "m")]) "each_with_index" []) "count" [] ["%d0", "i"] ["s", "w", "i", "%d0"] (.seq (.masgn [(.var "s"), (.var "w")] [(.var "%d0")]) (.seq (.ite (.binop .lt (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) (.int 0)) (.brk (.int (-1))) .nil) (.seq (.send (.var "w") "<<" [(.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)])]) (.binop .gt (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 1)]) (.send (.var "w") "[]" [(.var "i")])))))))

/-- `def hash_slice_wio_ewo_index(h, k, o, u, t)` -/
def «hash_slice_wio_ewo_index» : MethodDef where
  name := "hash_slice_wio_ewo_index"
  params := ["h", "k", "o", "u", "t"]
  body := (.seq (.assign "m" (.arr [])) (.seq (.sendBlock (.send (.send (.send (.var "h") "each_slice" [(.var "k")]) "with_index" [(.var "o")]) "each_with_object" [(.var "m")]) "find_index" [] ["%d0", "w"] ["s", "i", "w", "%d0"] (.seq (.masgn [(.var "s"), (.var "i")] [(.var "%d0")]) (.seq (.ite (.binop .gt (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) (.var "t")) (.brk .nil) .nil) (.seq (.send (.var "w") "<<" [(.var "i")]) (.binop .eq (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) (.var "u")))))) (.send (.var "m") "size" [])))

/-- `def hash_cons_wi_ewo_find(h, t)` -/
def «hash_cons_wi_ewo_find» : MethodDef where
  name := "hash_cons_wi_ewo_find"
  params := ["h", "t"]
  body := (.seq (.assign "m" (.arr [])) (.sendBlock (.send (.send (.send (.var "h") "each_cons" [(.int 2)]) "with_index" [(.int 1)]) "each_with_object" [(.var "m")]) "find" [] ["%d0", "w"] ["s", "i", "w", "%d0"] (.seq (.masgn [(.var "s"), (.var "i")] [(.var "%d0")]) (.seq (.ite (.binop .lt (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) (.int 0)) (.brk .nil) .nil) (.seq (.send (.var "w") "<<" [(.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 1)])]) (.binop .gt (.send (.send (.var "s") "[]" [(.int 1)]) "[]" [(.int 1)]) (.var "t")))))))

/-- `tests/programs/hash_slice_cons_ewo_wi.rb` のプログラム全体。 -/
def program : Program := [
  .defn «hash_slice_wi_collect»,
  .defn «hash_cons_ewi_count_up»,
  .defn «hash_slice_wio_ewo_index»,
  .defn «hash_cons_wi_ewo_find»,
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 3), (.int 2), (.int 1), (.int 3), (.int 4), (.int 4), (.int 1), (.int 5), (.int 5)])),
  .expr (.assign "g" (.hash [.nil, (.int 1), (.int 3), (.int 2), (.int 9), (.int 3), (.int (-1)), (.int 4), (.int 7)])),
  .expr (.pOut [(.call "hash_slice_wi_collect" [(.var "h"), (.int 2), (.int 0)])]),
  .expr (.pOut [(.call "hash_slice_wi_collect" [(.var "h"), (.int 2), (.int 9)])]),
  .expr (.pOut [(.call "hash_slice_wi_collect" [(.var "g"), (.int 2), (.int 99)])]),
  .expr (.pOut [(.call "hash_cons_ewi_count_up" [(.var "h")])]),
  .expr (.pOut [(.call "hash_cons_ewi_count_up" [(.var "g")])]),
  .expr (.pOut [(.call "hash_slice_wio_ewo_index" [(.var "h"), (.int 2), (.int 10), (.int 5), (.int 9)])]),
  .expr (.pOut [(.call "hash_slice_wio_ewo_index" [(.var "h"), (.int 2), (.int 0), (.int 5), (.int 3)])]),
  .expr (.pOut [(.call "hash_cons_wi_ewo_find" [(.var "h"), (.int 3)])]),
  .expr (.pOut [(.call "hash_cons_wi_ewo_find" [(.var "h"), (.int 9)])]),
  .expr (.pOut [(.call "hash_cons_wi_ewo_find" [(.var "g"), (.int 99)])])]

end SpinelSem.FromRuby.HashSliceConsEwoWi

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashSliceConsEwoWi.Code

open SpinelSem

/-- `def hash_slice_wi_collect(h, k, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `t`）。 -/
def «hash_slice_wi_collect» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← arrLit [])
  let _ ← sendBlock call (← dispatch call (← dispatch call (← dispatch call (← var "h") "each_slice" [← var "k"]) "each_with_object" [← var "m"]) "with_index" [← lit 1]) "any?" [] (blockM ["%d0", "i"] ["s", "w", "i", "%d0"] (do
    let _ ← masgnM [(.var "s"), (.var "w")] [← var "%d0"]
    let _ ← if (← binop .lt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "w") "<<" [← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]]
    binop .gt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) (← binop .add (← var "t") (← var "i"))
  ))
  dispatch call (← var "m") "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_slice_wi_collect_eq» (call : Callee) : denote call HashSliceConsEwoWi.«hash_slice_wi_collect».body = «hash_slice_wi_collect» call := by
  simp only [HashSliceConsEwoWi.«hash_slice_wi_collect», «hash_slice_wi_collect», denote_unfold] <;> rfl

/-- `def hash_cons_ewi_count_up(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «hash_cons_ewi_count_up» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← arrLit [])
  sendBlock call (← dispatch call (← dispatch call (← dispatch call (← var "h") "each_cons" [← lit 2]) "each_with_object" [← var "m"]) "each_with_index" []) "count" [] (blockM ["%d0", "i"] ["s", "w", "i", "%d0"] (do
    let _ ← masgnM [(.var "s"), (.var "w")] [← var "%d0"]
    let _ ← if (← binop .lt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) (← lit 0)).truthy then (do
        breakM (← lit (-1))
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "w") "<<" [← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]]
    binop .gt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 1]) (← dispatch call (← var "w") "[]" [← var "i"])
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_cons_ewi_count_up_eq» (call : Callee) : denote call HashSliceConsEwoWi.«hash_cons_ewi_count_up».body = «hash_cons_ewi_count_up» call := by
  simp only [HashSliceConsEwoWi.«hash_cons_ewi_count_up», «hash_cons_ewi_count_up», denote_unfold] <;> rfl

/-- `def hash_slice_wio_ewo_index(h, k, o, u, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `o`, `u`, `t`）。 -/
def «hash_slice_wio_ewo_index» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← arrLit [])
  let _ ← sendBlock call (← dispatch call (← dispatch call (← dispatch call (← var "h") "each_slice" [← var "k"]) "with_index" [← var "o"]) "each_with_object" [← var "m"]) "find_index" [] (blockM ["%d0", "w"] ["s", "i", "w", "%d0"] (do
    let _ ← masgnM [(.var "s"), (.var "i")] [← var "%d0"]
    let _ ← if (← binop .gt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "w") "<<" [← var "i"]
    binop .eq (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) (← var "u")
  ))
  dispatch call (← var "m") "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_slice_wio_ewo_index_eq» (call : Callee) : denote call HashSliceConsEwoWi.«hash_slice_wio_ewo_index».body = «hash_slice_wio_ewo_index» call := by
  simp only [HashSliceConsEwoWi.«hash_slice_wio_ewo_index», «hash_slice_wio_ewo_index», denote_unfold] <;> rfl

/-- `def hash_cons_wi_ewo_find(h, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `t`）。 -/
def «hash_cons_wi_ewo_find» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← arrLit [])
  sendBlock call (← dispatch call (← dispatch call (← dispatch call (← var "h") "each_cons" [← lit 2]) "with_index" [← lit 1]) "each_with_object" [← var "m"]) "find" [] (blockM ["%d0", "w"] ["s", "i", "w", "%d0"] (do
    let _ ← masgnM [(.var "s"), (.var "i")] [← var "%d0"]
    let _ ← if (← binop .lt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "w") "<<" [← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 1]]
    binop .gt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 1]) "[]" [← lit 1]) (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_cons_wi_ewo_find_eq» (call : Callee) : denote call HashSliceConsEwoWi.«hash_cons_wi_ewo_find».body = «hash_cons_wi_ewo_find» call := by
  simp only [HashSliceConsEwoWi.«hash_cons_wi_ewo_find», «hash_cons_wi_ewo_find», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashSliceConsEwoWi.Code
