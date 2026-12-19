-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/marshal_deep_copy.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.MarshalDeepCopy

open SpinelSem

/-- `def deep_copy(xs)` -/
def «deep_copy» : MethodDef where
  name := "deep_copy"
  params := ["xs"]
  body := (.send .nil "%conv" [(.str "%marshal_load"), (.send .nil "%conv" [(.str "%marshal_dump"), (.var "xs")])])

/-- `tests/programs/marshal_deep_copy.rb` のプログラム全体。 -/
def program : Program := [
  .defn «deep_copy»,
  .expr (.assign "a" (.arr [(.int 3), (.int (-1)), (.int 200), (.int 70000)])),
  .expr (.assign "b" (.call "deep_copy" [(.var "a")])),
  .expr (.send (.var "b") "<<" [(.int 5)]),
  .expr (.pOut [(.var "a")]),
  .expr (.pOut [(.var "b")]),
  .expr (.pOut [(.binop .eq (.var "b") (.binop .add (.var "a") (.arr [(.int 5)])))]),
  .expr (.assign "m" (.arr [(.arr [(.int 1), (.int 2)]), (.arr [(.int 3)])])),
  .expr (.assign "n" (.call "deep_copy" [(.var "m")])),
  .expr (.send (.send (.var "n") "[]" [(.int 0)]) "<<" [(.int 9)]),
  .expr (.pOut [(.var "m")]),
  .expr (.pOut [(.var "n")])]

end SpinelSem.FromRuby.MarshalDeepCopy

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.MarshalDeepCopy.Code

open SpinelSem

/-- `def deep_copy(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «deep_copy» (call : Callee) : RubyM Value := do
  dispatch call .nil "%conv" [← strLit "%marshal_load", ← dispatch call .nil "%conv" [← strLit "%marshal_dump", ← var "xs"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «deep_copy_eq» (call : Callee) : denote call MarshalDeepCopy.«deep_copy».body = «deep_copy» call := by
  simp only [MarshalDeepCopy.«deep_copy», «deep_copy», denote_unfold] <;> rfl

end SpinelSem.FromRuby.MarshalDeepCopy.Code
