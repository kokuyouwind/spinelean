-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/int64_index.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.Int64Index

open SpinelSem

/-- `def pick(xs, i)` -/
def «pick» : MethodDef where
  name := "pick"
  params := ["xs", "i"]
  body := (.send (.var "xs") "[]" [(.var "i")])

/-- `def letter(s, i)` -/
def «letter» : MethodDef where
  name := "letter"
  params := ["s", "i"]
  body := (.send (.var "s") "[]" [(.var "i")])

/-- `tests/programs/int64_index.rb` のプログラム全体。 -/
def program : Program := [
  .defn «pick»,
  .defn «letter»,
  .expr (.assign "xs" (.arr [(.int 10), (.int 20), (.int 30)])),
  .expr (.pOut [(.call "pick" [(.var "xs"), (.int 2)])]),
  .expr (.pOut [(.call "pick" [(.var "xs"), (.int (-3))])]),
  .expr (.pOut [(.call "pick" [(.var "xs"), (.int 3)])]),
  .expr (.pOut [(.call "pick" [(.var "xs"), (.int 9223372036854775807)])]),
  .expr (.pOut [(.call "pick" [(.var "xs"), (.binop .sub (.int (-9223372036854775807)) (.int 1))])]),
  .expr (.pOut [(.call "letter" [(.str "abc"), (.int 1)])]),
  .expr (.pOut [(.call "letter" [(.str "abc"), (.int 9223372036854775807)])])]

end SpinelSem.FromRuby.Int64Index

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.Int64Index.Code

open SpinelSem

/-- `def pick(xs, i)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `i`）。 -/
def «pick» (call : Callee) : RubyM Value := do
  dispatch call (← var "xs") "[]" [← var "i"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «pick_eq» (call : Callee) : denote call Int64Index.«pick».body = «pick» call := by
  simp only [Int64Index.«pick», «pick», denote_unfold] <;> rfl

/-- `def letter(s, i)` を翻訳した Lean のコード（引数はローカル変数 `s`, `i`）。 -/
def «letter» (call : Callee) : RubyM Value := do
  dispatch call (← var "s") "[]" [← var "i"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «letter_eq» (call : Callee) : denote call Int64Index.«letter».body = «letter» call := by
  simp only [Int64Index.«letter», «letter», denote_unfold] <;> rfl

end SpinelSem.FromRuby.Int64Index.Code
