-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_ewo_map_pred.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashEwoMapPred

open SpinelSem

/-- `def hash_ewo_map(h, k)` -/
def «hash_ewo_map» : MethodDef where
  name := "hash_ewo_map"
  params := ["h", "k"]
  body := (.sendBlock (.send (.var "h") "each_with_object" [(.var "k")]) "map" [] ["kv", "m"] ["kv", "m"] (.binop .add (.send (.var "kv") "[]" [(.int 1)]) (.var "m")))

/-- `def hash_ewo_any(h, k)` -/
def «hash_ewo_any» : MethodDef where
  name := "hash_ewo_any"
  params := ["h", "k"]
  body := (.sendBlock (.send (.var "h") "each_with_object" [(.var "k")]) "any?" [] ["kv", "m"] ["kv", "m"] (.binop .gt (.send (.var "kv") "[]" [(.int 1)]) (.var "m")))

/-- `def hash_ewo_all(h, k)` -/
def «hash_ewo_all» : MethodDef where
  name := "hash_ewo_all"
  params := ["h", "k"]
  body := (.sendBlock (.send (.var "h") "each_with_object" [(.var "k")]) "all?" [] ["kv", "m"] ["kv", "m"] (.binop .gt (.send (.var "kv") "[]" [(.int 1)]) (.var "m")))

/-- `def hash_ewo_none(h, k)` -/
def «hash_ewo_none» : MethodDef where
  name := "hash_ewo_none"
  params := ["h", "k"]
  body := (.sendBlock (.send (.var "h") "each_with_object" [(.var "k")]) "none?" [] ["kv", "m"] ["kv", "m"] (.binop .gt (.send (.var "kv") "[]" [(.int 1)]) (.var "m")))

/-- `tests/programs/hash_ewo_map_pred.rb` のプログラム全体。 -/
def program : Program := [
  .defn «hash_ewo_map»,
  .defn «hash_ewo_any»,
  .defn «hash_ewo_all»,
  .defn «hash_ewo_none»,
  .expr (.pOut [(.call "hash_ewo_map" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 1), (.int 3), (.int 7)]), (.int 3)])]),
  .expr (.pOut [(.call "hash_ewo_map" [(.hash [.nil]), (.int 3)])]),
  .expr (.pOut [(.call "hash_ewo_any" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 1), (.int 3), (.int 7)]), (.int 6)])]),
  .expr (.pOut [(.call "hash_ewo_any" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 1)]), (.int 6)])]),
  .expr (.pOut [(.call "hash_ewo_all" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 1), (.int 3), (.int 7)]), (.int 0)])]),
  .expr (.pOut [(.call "hash_ewo_all" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 1), (.int 3), (.int 7)]), (.int 3)])]),
  .expr (.pOut [(.call "hash_ewo_none" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 1)]), (.int 6)])]),
  .expr (.pOut [(.call "hash_ewo_none" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 1), (.int 3), (.int 7)]), (.int 6)])])]

end SpinelSem.FromRuby.HashEwoMapPred

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashEwoMapPred.Code

open SpinelSem

/-- `def hash_ewo_map(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «hash_ewo_map» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "h") "each_with_object" [← var "k"]) "map" [] (blockM ["kv", "m"] ["kv", "m"] (do
    binop .add (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "m")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_ewo_map_eq» (call : Callee) : denote call HashEwoMapPred.«hash_ewo_map».body = «hash_ewo_map» call := by
  simp only [HashEwoMapPred.«hash_ewo_map», «hash_ewo_map», denote_unfold] <;> rfl

/-- `def hash_ewo_any(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «hash_ewo_any» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "h") "each_with_object" [← var "k"]) "any?" [] (blockM ["kv", "m"] ["kv", "m"] (do
    binop .gt (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "m")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_ewo_any_eq» (call : Callee) : denote call HashEwoMapPred.«hash_ewo_any».body = «hash_ewo_any» call := by
  simp only [HashEwoMapPred.«hash_ewo_any», «hash_ewo_any», denote_unfold] <;> rfl

/-- `def hash_ewo_all(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «hash_ewo_all» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "h") "each_with_object" [← var "k"]) "all?" [] (blockM ["kv", "m"] ["kv", "m"] (do
    binop .gt (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "m")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_ewo_all_eq» (call : Callee) : denote call HashEwoMapPred.«hash_ewo_all».body = «hash_ewo_all» call := by
  simp only [HashEwoMapPred.«hash_ewo_all», «hash_ewo_all», denote_unfold] <;> rfl

/-- `def hash_ewo_none(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «hash_ewo_none» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "h") "each_with_object" [← var "k"]) "none?" [] (blockM ["kv", "m"] ["kv", "m"] (do
    binop .gt (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "m")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_ewo_none_eq» (call : Callee) : denote call HashEwoMapPred.«hash_ewo_none».body = «hash_ewo_none» call := by
  simp only [HashEwoMapPred.«hash_ewo_none», «hash_ewo_none», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashEwoMapPred.Code
