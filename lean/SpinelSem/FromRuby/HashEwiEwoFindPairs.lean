-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_ewi_ewo_find_pairs.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashEwiEwoFindPairs

open SpinelSem

/-- `def ewo_find(h, k)` -/
def «ewo_find» : MethodDef where
  name := "ewo_find"
  params := ["h", "k"]
  body := (.sendBlock (.send (.var "h") "each_with_object" [(.var "k")]) "find" [] ["kv", "m"] ["kv", "m"] (.binop .gt (.send (.var "kv") "[]" [(.int 1)]) (.var "m")))

/-- `def ewi_find(h)` -/
def «ewi_find» : MethodDef where
  name := "ewi_find"
  params := ["h"]
  body := (.sendBlock (.send (.var "h") "each_with_index" []) "find" [] ["kv", "i"] ["kv", "i"] (.binop .gt (.send (.var "kv") "[]" [(.int 1)]) (.var "i")))

/-- `def wi_find(h, o)` -/
def «wi_find» : MethodDef where
  name := "wi_find"
  params := ["h", "o"]
  body := (.sendBlock (.send (.send (.var "h") "each" []) "with_index" [(.var "o")]) "find" [] ["kv", "i"] ["kv", "i"] (.binop .eq (.send (.var "kv") "[]" [(.int 1)]) (.var "i")))

/-- `tests/programs/hash_ewi_ewo_find_pairs.rb` のプログラム全体。 -/
def program : Program := [
  .defn «ewo_find»,
  .defn «ewi_find»,
  .defn «wi_find»,
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int (-1)), (.int 3), (.int 1), (.int 2), (.int 9)])),
  .expr (.pOut [(.call "ewo_find" [(.var "h"), (.int 2)])]),
  .expr (.pOut [(.call "ewo_find" [(.var "h"), (.int 9)])]),
  .expr (.pOut [(.call "ewo_find" [(.hash [.nil]), (.int 0)])]),
  .expr (.pOut [(.call "ewi_find" [(.var "h")])]),
  .expr (.pOut [(.call "ewi_find" [(.hash [.nil, (.int 5), (.int 0), (.int 6), (.int 1)])])]),
  .expr (.pOut [(.call "wi_find" [(.var "h"), (.int 1)])]),
  .expr (.pOut [(.call "wi_find" [(.hash [.nil, (.int 4), (.int 3), (.int 5), (.int 4)]), (.int 3)])]),
  .expr (.pOut [(.call "wi_find" [(.var "h"), (.int (-1))])]),
  .expr (.pOut [(.var "h")])]

end SpinelSem.FromRuby.HashEwiEwoFindPairs

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashEwiEwoFindPairs.Code

open SpinelSem

/-- `def ewo_find(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «ewo_find» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "h") "each_with_object" [← var "k"]) "find" [] (blockM ["kv", "m"] ["kv", "m"] (do
    binop .gt (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "m")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ewo_find_eq» (call : Callee) : denote call HashEwiEwoFindPairs.«ewo_find».body = «ewo_find» call := by
  simp only [HashEwiEwoFindPairs.«ewo_find», «ewo_find», denote_unfold] <;> rfl

/-- `def ewi_find(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «ewi_find» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "h") "each_with_index" []) "find" [] (blockM ["kv", "i"] ["kv", "i"] (do
    binop .gt (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ewi_find_eq» (call : Callee) : denote call HashEwiEwoFindPairs.«ewi_find».body = «ewi_find» call := by
  simp only [HashEwiEwoFindPairs.«ewi_find», «ewi_find», denote_unfold] <;> rfl

/-- `def wi_find(h, o)` を翻訳した Lean のコード（引数はローカル変数 `h`, `o`）。 -/
def «wi_find» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "h") "each" []) "with_index" [← var "o"]) "find" [] (blockM ["kv", "i"] ["kv", "i"] (do
    binop .eq (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «wi_find_eq» (call : Callee) : denote call HashEwiEwoFindPairs.«wi_find».body = «wi_find» call := by
  simp only [HashEwiEwoFindPairs.«wi_find», «wi_find», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashEwiEwoFindPairs.Code
