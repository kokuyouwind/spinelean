-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_ewo_ewi_wi.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashEwoEwiWi

open SpinelSem

/-- `def hash_ewo_wi_collect(h, t)` -/
def «hash_ewo_wi_collect» : MethodDef where
  name := "hash_ewo_wi_collect"
  params := ["h", "t"]
  body := (.seq (.assign "m" (.arr [])) (.seq (.sendBlock (.send (.send (.var "h") "each_with_object" [(.var "m")]) "with_index" [(.int 1)]) "any?" [] ["%d0", "i"] ["kv", "w", "i", "%d0"] (.seq (.masgn [(.var "kv"), (.var "w")] [(.var "%d0")]) (.seq (.ite (.binop .lt (.send (.var "kv") "[]" [(.int 1)]) (.int 0)) (.brk .nil) .nil) (.seq (.send (.var "w") "<<" [(.send (.var "kv") "[]" [(.int 1)])]) (.binop .gt (.send (.var "kv") "[]" [(.int 1)]) (.binop .add (.var "t") (.var "i"))))))) (.send (.var "m") "size" [])))

/-- `def hash_ewi_ewo_count(h)` -/
def «hash_ewi_ewo_count» : MethodDef where
  name := "hash_ewi_ewo_count"
  params := ["h"]
  body := (.seq (.assign "m" (.arr [])) (.sendBlock (.send (.send (.var "h") "each_with_index" []) "each_with_object" [(.var "m")]) "count" [] ["%d0", "w"] ["kv", "i", "w", "%d0"] (.seq (.masgn [(.var "kv"), (.var "i")] [(.var "%d0")]) (.seq (.ite (.binop .lt (.send (.var "kv") "[]" [(.int 1)]) (.int 0)) (.brk (.int (-1))) .nil) (.seq (.send (.var "w") "<<" [(.send (.var "kv") "[]" [(.int 1)])]) (.binop .gt (.send (.var "kv") "[]" [(.int 1)]) (.send (.var "w") "[]" [(.int 0)])))))))

/-- `def hash_wi_ewo_index(h, o, u, t)` -/
def «hash_wi_ewo_index» : MethodDef where
  name := "hash_wi_ewo_index"
  params := ["h", "o", "u", "t"]
  body := (.seq (.assign "m" (.arr [])) (.seq (.sendBlock (.send (.send (.send (.var "h") "each" []) "with_index" [(.var "o")]) "each_with_object" [(.var "m")]) "find_index" [] ["%d0", "w"] ["kv", "i", "w", "%d0"] (.seq (.masgn [(.var "kv"), (.var "i")] [(.var "%d0")]) (.seq (.ite (.binop .gt (.send (.var "kv") "[]" [(.int 1)]) (.var "t")) (.brk .nil) .nil) (.seq (.send (.var "w") "<<" [(.var "i")]) (.binop .eq (.send (.var "kv") "[]" [(.int 1)]) (.var "u")))))) (.send (.var "m") "size" [])))

/-- `def hash_ewo_ewi_find(h, t)` -/
def «hash_ewo_ewi_find» : MethodDef where
  name := "hash_ewo_ewi_find"
  params := ["h", "t"]
  body := (.seq (.assign "m" (.arr [])) (.sendBlock (.send (.send (.var "h") "each_with_object" [(.var "m")]) "each_with_index" []) "find" [] ["%d0", "i"] ["kv", "w", "i", "%d0"] (.seq (.masgn [(.var "kv"), (.var "w")] [(.var "%d0")]) (.seq (.ite (.binop .lt (.send (.var "kv") "[]" [(.int 1)]) (.int 0)) (.brk .nil) .nil) (.seq (.send (.var "w") "<<" [(.send (.var "kv") "[]" [(.int 1)])]) (.binop .gt (.send (.var "kv") "[]" [(.int 1)]) (.var "t")))))))

/-- `tests/programs/hash_ewo_ewi_wi.rb` のプログラム全体。 -/
def program : Program := [
  .defn «hash_ewo_wi_collect»,
  .defn «hash_ewi_ewo_count»,
  .defn «hash_wi_ewo_index»,
  .defn «hash_ewo_ewi_find»,
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 3), (.int 2), (.int 1), (.int 3), (.int 4), (.int 4), (.int 1), (.int 5), (.int 5)])),
  .expr (.assign "g" (.hash [.nil, (.int 1), (.int 3), (.int 2), (.int 9), (.int 3), (.int (-1)), (.int 4), (.int 7)])),
  .expr (.pOut [(.call "hash_ewo_wi_collect" [(.var "h"), (.int 0)])]),
  .expr (.pOut [(.call "hash_ewo_wi_collect" [(.var "h"), (.int 9)])]),
  .expr (.pOut [(.call "hash_ewo_wi_collect" [(.var "g"), (.int 99)])]),
  .expr (.pOut [(.call "hash_ewi_ewo_count" [(.var "h")])]),
  .expr (.pOut [(.call "hash_ewi_ewo_count" [(.var "g")])]),
  .expr (.pOut [(.call "hash_wi_ewo_index" [(.var "h"), (.int 10), (.int 5), (.int 9)])]),
  .expr (.pOut [(.call "hash_wi_ewo_index" [(.var "h"), (.int 0), (.int 5), (.int 3)])]),
  .expr (.pOut [(.call "hash_ewo_ewi_find" [(.var "h"), (.int 3)])]),
  .expr (.pOut [(.call "hash_ewo_ewi_find" [(.var "h"), (.int 9)])]),
  .expr (.pOut [(.call "hash_ewo_ewi_find" [(.var "g"), (.int 99)])])]

end SpinelSem.FromRuby.HashEwoEwiWi

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashEwoEwiWi.Code

open SpinelSem

/-- `def hash_ewo_wi_collect(h, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `t`）。 -/
def «hash_ewo_wi_collect» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← arrLit [])
  let _ ← sendBlock call (← dispatch call (← dispatch call (← var "h") "each_with_object" [← var "m"]) "with_index" [← lit 1]) "any?" [] (blockM ["%d0", "i"] ["kv", "w", "i", "%d0"] (do
    let _ ← masgnM [(.var "kv"), (.var "w")] [← var "%d0"]
    let _ ← if (← binop .lt (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "w") "<<" [← dispatch call (← var "kv") "[]" [← lit 1]]
    binop .gt (← dispatch call (← var "kv") "[]" [← lit 1]) (← binop .add (← var "t") (← var "i"))
  ))
  dispatch call (← var "m") "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_ewo_wi_collect_eq» (call : Callee) : denote call HashEwoEwiWi.«hash_ewo_wi_collect».body = «hash_ewo_wi_collect» call := by
  simp only [HashEwoEwiWi.«hash_ewo_wi_collect», «hash_ewo_wi_collect», denote_unfold] <;> rfl

/-- `def hash_ewi_ewo_count(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «hash_ewi_ewo_count» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← arrLit [])
  sendBlock call (← dispatch call (← dispatch call (← var "h") "each_with_index" []) "each_with_object" [← var "m"]) "count" [] (blockM ["%d0", "w"] ["kv", "i", "w", "%d0"] (do
    let _ ← masgnM [(.var "kv"), (.var "i")] [← var "%d0"]
    let _ ← if (← binop .lt (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 0)).truthy then (do
        breakM (← lit (-1))
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "w") "<<" [← dispatch call (← var "kv") "[]" [← lit 1]]
    binop .gt (← dispatch call (← var "kv") "[]" [← lit 1]) (← dispatch call (← var "w") "[]" [← lit 0])
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_ewi_ewo_count_eq» (call : Callee) : denote call HashEwoEwiWi.«hash_ewi_ewo_count».body = «hash_ewi_ewo_count» call := by
  simp only [HashEwoEwiWi.«hash_ewi_ewo_count», «hash_ewi_ewo_count», denote_unfold] <;> rfl

/-- `def hash_wi_ewo_index(h, o, u, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `o`, `u`, `t`）。 -/
def «hash_wi_ewo_index» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← arrLit [])
  let _ ← sendBlock call (← dispatch call (← dispatch call (← dispatch call (← var "h") "each" []) "with_index" [← var "o"]) "each_with_object" [← var "m"]) "find_index" [] (blockM ["%d0", "w"] ["kv", "i", "w", "%d0"] (do
    let _ ← masgnM [(.var "kv"), (.var "i")] [← var "%d0"]
    let _ ← if (← binop .gt (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "w") "<<" [← var "i"]
    binop .eq (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "u")
  ))
  dispatch call (← var "m") "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_wi_ewo_index_eq» (call : Callee) : denote call HashEwoEwiWi.«hash_wi_ewo_index».body = «hash_wi_ewo_index» call := by
  simp only [HashEwoEwiWi.«hash_wi_ewo_index», «hash_wi_ewo_index», denote_unfold] <;> rfl

/-- `def hash_ewo_ewi_find(h, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `t`）。 -/
def «hash_ewo_ewi_find» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← arrLit [])
  sendBlock call (← dispatch call (← dispatch call (← var "h") "each_with_object" [← var "m"]) "each_with_index" []) "find" [] (blockM ["%d0", "i"] ["kv", "w", "i", "%d0"] (do
    let _ ← masgnM [(.var "kv"), (.var "w")] [← var "%d0"]
    let _ ← if (← binop .lt (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "w") "<<" [← dispatch call (← var "kv") "[]" [← lit 1]]
    binop .gt (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_ewo_ewi_find_eq» (call : Callee) : denote call HashEwoEwiWi.«hash_ewo_ewi_find».body = «hash_ewo_ewi_find» call := by
  simp only [HashEwoEwiWi.«hash_ewo_ewi_find», «hash_ewo_ewi_find», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashEwoEwiWi.Code
