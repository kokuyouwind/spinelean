-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_ewo_break_restore.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashEwoBreakRestore

open SpinelSem

/-- `def map_then_add(h, k)` -/
def «map_then_add» : MethodDef where
  name := "map_then_add"
  params := ["h", "k"]
  body := (.seq (.assign "r" (.sendBlock (.send (.var "h") "each_with_object" [(.var "k")]) "map" [] ["kv", "m"] ["kv", "m"] (.seq (.ite (.binop .gt (.send (.var "kv") "[]" [(.int 1)]) (.var "m")) (.brk .nil) .nil) (.send (.var "kv") "[]" [(.int 1)])))) (.seq (.send (.var "h") "[]=" [(.var "k"), (.int 0)]) (.var "r")))

/-- `def count_then_add(h, k)` -/
def «count_then_add» : MethodDef where
  name := "count_then_add"
  params := ["h", "k"]
  body := (.seq (.assign "c" (.sendBlock (.send (.var "h") "each_with_object" [(.var "k")]) "count" [] ["kv", "m"] ["kv", "m"] (.seq (.ite (.binop .gt (.send (.var "kv") "[]" [(.int 1)]) (.var "m")) (.brk (.int (-1))) .nil) (.binop .gt (.send (.var "kv") "[]" [(.int 1)]) (.int 0))))) (.seq (.send (.var "h") "[]=" [(.var "k"), (.int 0)]) (.var "c")))

/-- `tests/programs/hash_ewo_break_restore.rb` のプログラム全体。 -/
def program : Program := [
  .defn «map_then_add»,
  .defn «count_then_add»,
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 1), (.int 3), (.int 7)])),
  .expr (.pOut [(.call "map_then_add" [(.var "h"), (.int 6)])]),
  .expr (.pOut [(.send (.var "h") "size" [])]),
  .expr (.pOut [(.call "map_then_add" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int (-1))]), (.int 6)])]),
  .expr (.pOut [(.call "map_then_add" [(.hash [.nil]), (.int 0)])]),
  .expr (.assign "g" (.hash [.nil, (.int 1), (.int 5), (.int 2), (.int (-1)), (.int 3), (.int 7)])),
  .expr (.pOut [(.call "count_then_add" [(.var "g"), (.int 6)])]),
  .expr (.pOut [(.send (.var "g") "size" [])]),
  .expr (.pOut [(.call "count_then_add" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int (-1))]), (.int 6)])])]

end SpinelSem.FromRuby.HashEwoBreakRestore

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashEwoBreakRestore.Code

open SpinelSem

/-- `def map_then_add(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «map_then_add» (call : Callee) : RubyM Value := do
  let _ ← assign "r" (← sendBlock call (← dispatch call (← var "h") "each_with_object" [← var "k"]) "map" [] (blockM ["kv", "m"] ["kv", "m"] (do
    let _ ← if (← binop .gt (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "m")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    dispatch call (← var "kv") "[]" [← lit 1]
  )))
  let _ ← dispatch call (← var "h") "[]=" [← var "k", ← lit 0]
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «map_then_add_eq» (call : Callee) : denote call HashEwoBreakRestore.«map_then_add».body = «map_then_add» call := by
  simp only [HashEwoBreakRestore.«map_then_add», «map_then_add», denote_unfold] <;> rfl

/-- `def count_then_add(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «count_then_add» (call : Callee) : RubyM Value := do
  let _ ← assign "c" (← sendBlock call (← dispatch call (← var "h") "each_with_object" [← var "k"]) "count" [] (blockM ["kv", "m"] ["kv", "m"] (do
    let _ ← if (← binop .gt (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "m")).truthy then (do
        breakM (← lit (-1))
      ) else (do
        pure .nil
      )
    binop .gt (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 0)
  )))
  let _ ← dispatch call (← var "h") "[]=" [← var "k", ← lit 0]
  var "c"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «count_then_add_eq» (call : Callee) : denote call HashEwoBreakRestore.«count_then_add».body = «count_then_add» call := by
  simp only [HashEwoBreakRestore.«count_then_add», «count_then_add», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashEwoBreakRestore.Code
