-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_ewo_two.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashEwoTwo

open SpinelSem

/-- `def hash_ewo_count(h, k)` -/
def «hash_ewo_count» : MethodDef where
  name := "hash_ewo_count"
  params := ["h", "k"]
  body := (.sendBlock (.send (.var "h") "each_with_object" [(.var "k")]) "count" [] ["kv", "m"] ["kv", "m"] (.binop .gt (.send (.var "kv") "[]" [(.int 1)]) (.var "m")))

/-- `def hash_ewo_uniq(h, k)` -/
def «hash_ewo_uniq» : MethodDef where
  name := "hash_ewo_uniq"
  params := ["h", "k"]
  body := (.send (.sendBlock (.send (.var "h") "each_with_object" [(.var "k")]) "uniq" [] ["kv", "m"] ["kv", "m"] (.binop .gt (.send (.var "kv") "[]" [(.int 0)]) (.var "m"))) "size" [])

/-- `def hash_ewo_select(h, k)` -/
def «hash_ewo_select» : MethodDef where
  name := "hash_ewo_select"
  params := ["h", "k"]
  body := (.sendBlock (.send (.var "h") "each_with_object" [(.var "k")]) "select" [] ["kv", "m"] ["kv", "m"] (.binop .gt (.send (.var "kv") "[]" [(.int 1)]) (.var "m")))

/-- `tests/programs/hash_ewo_two.rb` のプログラム全体。 -/
def program : Program := [
  .defn «hash_ewo_count»,
  .defn «hash_ewo_uniq»,
  .defn «hash_ewo_select»,
  .expr (.puts [(.call "hash_ewo_count" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 1), (.int 3), (.int 7)]), (.int 3)])]),
  .expr (.puts [(.call "hash_ewo_count" [(.hash [.nil]), (.int 0)])]),
  .expr (.puts [(.call "hash_ewo_uniq" [(.hash [.nil, (.int 1), (.int 5), (.int 4), (.int 1), (.int 3), (.int 7)]), (.int 2)])]),
  .expr (.puts [(.call "hash_ewo_uniq" [(.hash [.nil, (.int 1), (.int 5)]), (.int 2)])]),
  .expr (.puts [(.call "hash_ewo_uniq" [(.hash [.nil]), (.int 2)])]),
  .expr (.pOut [(.call "hash_ewo_select" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 1), (.int 3), (.int 7)]), (.int 3)])]),
  .expr (.pOut [(.call "hash_ewo_select" [(.hash [.nil, (.int 1), (.int 5)]), (.int 9)])])]

end SpinelSem.FromRuby.HashEwoTwo

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashEwoTwo.Code

open SpinelSem

/-- `def hash_ewo_count(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «hash_ewo_count» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "h") "each_with_object" [← var "k"]) "count" [] (blockM ["kv", "m"] ["kv", "m"] (do
    binop .gt (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "m")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_ewo_count_eq» (call : Callee) : denote call HashEwoTwo.«hash_ewo_count».body = «hash_ewo_count» call := by
  simp only [HashEwoTwo.«hash_ewo_count», «hash_ewo_count», denote_unfold] <;> rfl

/-- `def hash_ewo_uniq(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «hash_ewo_uniq» (call : Callee) : RubyM Value := do
  dispatch call (← sendBlock call (← dispatch call (← var "h") "each_with_object" [← var "k"]) "uniq" [] (blockM ["kv", "m"] ["kv", "m"] (do
    binop .gt (← dispatch call (← var "kv") "[]" [← lit 0]) (← var "m")
  ))) "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_ewo_uniq_eq» (call : Callee) : denote call HashEwoTwo.«hash_ewo_uniq».body = «hash_ewo_uniq» call := by
  simp only [HashEwoTwo.«hash_ewo_uniq», «hash_ewo_uniq», denote_unfold] <;> rfl

/-- `def hash_ewo_select(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «hash_ewo_select» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "h") "each_with_object" [← var "k"]) "select" [] (blockM ["kv", "m"] ["kv", "m"] (do
    binop .gt (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "m")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_ewo_select_eq» (call : Callee) : denote call HashEwoTwo.«hash_ewo_select».body = «hash_ewo_select» call := by
  simp only [HashEwoTwo.«hash_ewo_select», «hash_ewo_select», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashEwoTwo.Code
