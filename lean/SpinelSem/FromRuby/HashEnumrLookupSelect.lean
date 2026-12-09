-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_enumr_lookup_select.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashEnumrLookupSelect

open SpinelSem

/-- `def each_select_lookup(h)` -/
def «each_select_lookup» : MethodDef where
  name := "each_select_lookup"
  params := ["h"]
  body := (.sendBlock (.send (.var "h") "each" []) "select" [] ["kv"] ["kv"] (.binop .gt (.send (.var "h") "[]" [(.send (.var "kv") "[]" [(.int 0)])]) (.int 0)))

/-- `def slice_count_lookup(h, n)` -/
def «slice_count_lookup» : MethodDef where
  name := "slice_count_lookup"
  params := ["h", "n"]
  body := (.sendBlock (.send (.var "h") "each_slice" [(.var "n")]) "count" [] ["s"] ["s"] (.binop .gt (.send (.var "h") "[]" [(.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 0)])]) (.int 0)))

/-- `def ewo_count_lookup(h, o)` -/
def «ewo_count_lookup» : MethodDef where
  name := "ewo_count_lookup"
  params := ["h", "o"]
  body := (.sendBlock (.send (.var "h") "each_with_object" [(.var "o")]) "count" [] ["kv", "m"] ["kv", "m"] (.binop .gt (.send (.var "h") "[]" [(.send (.var "kv") "[]" [(.int 0)])]) (.var "m")))

/-- `tests/programs/hash_enumr_lookup_select.rb` のプログラム全体。 -/
def program : Program := [
  .defn «each_select_lookup»,
  .defn «slice_count_lookup»,
  .defn «ewo_count_lookup»,
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 5), (.int 2), (.int (-1)), (.int 3), (.int 7)])),
  .expr (.pOut [(.call "each_select_lookup" [(.var "h")])]),
  .expr (.pOut [(.call "each_select_lookup" [(.hash [.nil])])]),
  .expr (.puts [(.call "slice_count_lookup" [(.var "h"), (.int 2)])]),
  .expr (.puts [(.call "slice_count_lookup" [(.hash [.nil, (.int 4), (.int (-8)), (.int 5), (.int 9), (.int 6), (.int 1), (.int 7), (.int 0)]), (.int 1)])]),
  .expr (.puts [(.call "ewo_count_lookup" [(.var "h"), (.int 4)])]),
  .expr (.puts [(.call "ewo_count_lookup" [(.hash [.nil]), (.int 1)])])]

end SpinelSem.FromRuby.HashEnumrLookupSelect

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashEnumrLookupSelect.Code

open SpinelSem

/-- `def each_select_lookup(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «each_select_lookup» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "h") "each" []) "select" [] (blockM ["kv"] ["kv"] (do
    binop .gt (← dispatch call (← var "h") "[]" [← dispatch call (← var "kv") "[]" [← lit 0]]) (← lit 0)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «each_select_lookup_eq» (call : Callee) : denote call HashEnumrLookupSelect.«each_select_lookup».body = «each_select_lookup» call := by
  simp only [HashEnumrLookupSelect.«each_select_lookup», «each_select_lookup», denote_unfold] <;> rfl

/-- `def slice_count_lookup(h, n)` を翻訳した Lean のコード（引数はローカル変数 `h`, `n`）。 -/
def «slice_count_lookup» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "h") "each_slice" [← var "n"]) "count" [] (blockM ["s"] ["s"] (do
    binop .gt (← dispatch call (← var "h") "[]" [← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 0]]) (← lit 0)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «slice_count_lookup_eq» (call : Callee) : denote call HashEnumrLookupSelect.«slice_count_lookup».body = «slice_count_lookup» call := by
  simp only [HashEnumrLookupSelect.«slice_count_lookup», «slice_count_lookup», denote_unfold] <;> rfl

/-- `def ewo_count_lookup(h, o)` を翻訳した Lean のコード（引数はローカル変数 `h`, `o`）。 -/
def «ewo_count_lookup» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "h") "each_with_object" [← var "o"]) "count" [] (blockM ["kv", "m"] ["kv", "m"] (do
    binop .gt (← dispatch call (← var "h") "[]" [← dispatch call (← var "kv") "[]" [← lit 0]]) (← var "m")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ewo_count_lookup_eq» (call : Callee) : denote call HashEnumrLookupSelect.«ewo_count_lookup».body = «ewo_count_lookup» call := by
  simp only [HashEnumrLookupSelect.«ewo_count_lookup», «ewo_count_lookup», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashEnumrLookupSelect.Code
