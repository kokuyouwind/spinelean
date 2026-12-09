-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_enumr_lookup_map.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashEnumrLookupMap

open SpinelSem

/-- `def each_map_lookup(h)` -/
def «each_map_lookup» : MethodDef where
  name := "each_map_lookup"
  params := ["h"]
  body := (.sendBlock (.send (.var "h") "each" []) "map" [] ["kv"] ["kv"] (.send (.var "h") "[]" [(.send (.var "kv") "[]" [(.int 0)])]))

/-- `def slice_map_lookup(h, n)` -/
def «slice_map_lookup» : MethodDef where
  name := "slice_map_lookup"
  params := ["h", "n"]
  body := (.sendBlock (.send (.var "h") "each_slice" [(.var "n")]) "map" [] ["s"] ["s"] (.send (.var "h") "[]" [(.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)])]))

/-- `def ewo_map_lookup(h, o)` -/
def «ewo_map_lookup» : MethodDef where
  name := "ewo_map_lookup"
  params := ["h", "o"]
  body := (.sendBlock (.send (.var "h") "each_with_object" [(.var "o")]) "map" [] ["kv", "m"] ["kv", "m"] (.binop .gt (.send (.var "h") "[]" [(.send (.var "kv") "[]" [(.int 0)])]) (.var "m")))

/-- `tests/programs/hash_enumr_lookup_map.rb` のプログラム全体。 -/
def program : Program := [
  .defn «each_map_lookup»,
  .defn «slice_map_lookup»,
  .defn «ewo_map_lookup»,
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 5), (.int 2), (.int (-1)), (.int 3), (.int 7)])),
  .expr (.pOut [(.call "each_map_lookup" [(.var "h")])]),
  .expr (.pOut [(.call "each_map_lookup" [(.hash [.nil])])]),
  .expr (.pOut [(.call "slice_map_lookup" [(.var "h"), (.int 2)])]),
  .expr (.pOut [(.call "slice_map_lookup" [(.hash [.nil, (.int 4), (.int 8), (.int 5), (.int 9), (.int 6), (.int 1), (.int 7), (.int 0)]), (.int 3)])]),
  .expr (.pOut [(.call "ewo_map_lookup" [(.var "h"), (.int 4)])]),
  .expr (.pOut [(.call "ewo_map_lookup" [(.hash [.nil]), (.int 1)])])]

end SpinelSem.FromRuby.HashEnumrLookupMap

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashEnumrLookupMap.Code

open SpinelSem

/-- `def each_map_lookup(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «each_map_lookup» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "h") "each" []) "map" [] (blockM ["kv"] ["kv"] (do
    dispatch call (← var "h") "[]" [← dispatch call (← var "kv") "[]" [← lit 0]]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «each_map_lookup_eq» (call : Callee) : denote call HashEnumrLookupMap.«each_map_lookup».body = «each_map_lookup» call := by
  simp only [HashEnumrLookupMap.«each_map_lookup», «each_map_lookup», denote_unfold] <;> rfl

/-- `def slice_map_lookup(h, n)` を翻訳した Lean のコード（引数はローカル変数 `h`, `n`）。 -/
def «slice_map_lookup» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "h") "each_slice" [← var "n"]) "map" [] (blockM ["s"] ["s"] (do
    dispatch call (← var "h") "[]" [← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «slice_map_lookup_eq» (call : Callee) : denote call HashEnumrLookupMap.«slice_map_lookup».body = «slice_map_lookup» call := by
  simp only [HashEnumrLookupMap.«slice_map_lookup», «slice_map_lookup», denote_unfold] <;> rfl

/-- `def ewo_map_lookup(h, o)` を翻訳した Lean のコード（引数はローカル変数 `h`, `o`）。 -/
def «ewo_map_lookup» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "h") "each_with_object" [← var "o"]) "map" [] (blockM ["kv", "m"] ["kv", "m"] (do
    binop .gt (← dispatch call (← var "h") "[]" [← dispatch call (← var "kv") "[]" [← lit 0]]) (← var "m")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ewo_map_lookup_eq» (call : Callee) : denote call HashEnumrLookupMap.«ewo_map_lookup».body = «ewo_map_lookup» call := by
  simp only [HashEnumrLookupMap.«ewo_map_lookup», «ewo_map_lookup», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashEnumrLookupMap.Code
