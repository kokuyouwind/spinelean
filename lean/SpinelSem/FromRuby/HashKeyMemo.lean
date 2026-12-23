-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_key_memo.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashKeyMemo

open SpinelSem

/-- `def remember(memo, x, y, v)` -/
def «remember» : MethodDef where
  name := "remember"
  params := ["memo", "x", "y", "v"]
  body := (.seq (.send (.var "memo") "store" [(.hash [.nil, (.sym "x"), (.var "x"), (.sym "y"), (.var "y")]), (.var "v")]) (.send (.var "memo") "[]" [(.hash [.nil, (.sym "y"), (.var "y"), (.sym "x"), (.var "x")])]))

/-- `tests/programs/hash_key_memo.rb` のプログラム全体。 -/
def program : Program := [
  .defn «remember»,
  .expr (.assign "memo" (.hash [.nil])),
  .expr (.puts [(.call "remember" [(.var "memo"), (.int 1), (.int 2), (.str "a")])]),
  .expr (.puts [(.call "remember" [(.var "memo"), (.int 2), (.int 1), (.str "b")])]),
  .expr (.puts [(.call "remember" [(.var "memo"), (.int 1), (.int 2), (.str "c")])]),
  .expr (.pOut [(.var "memo")])]

end SpinelSem.FromRuby.HashKeyMemo

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashKeyMemo.Code

open SpinelSem

/-- `def remember(memo, x, y, v)` を翻訳した Lean のコード（引数はローカル変数 `memo`, `x`, `y`, `v`）。 -/
def «remember» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← var "memo") "store" [← hashLit [.nil, ← symLit "x", ← var "x", ← symLit "y", ← var "y"], ← var "v"]
  dispatch call (← var "memo") "[]" [← hashLit [.nil, ← symLit "y", ← var "y", ← symLit "x", ← var "x"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «remember_eq» (call : Callee) : denote call HashKeyMemo.«remember».body = «remember» call := by
  simp only [HashKeyMemo.«remember», «remember», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashKeyMemo.Code
