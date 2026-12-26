-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/checked_add.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.CheckedAdd

open SpinelSem

/-- `def checked_add(a, b)` -/
def «checked_add» : MethodDef where
  name := "checked_add"
  params := ["a", "b"]
  body := (.rescue (.binop .add (.var "a") (.var "b")) [{ classes := ["RangeError"], var := none }] [.nil])

/-- `tests/programs/checked_add.rb` のプログラム全体。 -/
def program : Program := [
  .defn «checked_add»,
  .expr (.pOut [(.call "checked_add" [(.int 2), (.int 3)])]),
  .expr (.pOut [(.call "checked_add" [(.int 9223372036854775806), (.int 1)])]),
  .expr (.pOut [(.call "checked_add" [(.int 9223372036854775807), (.int 1)])]),
  .expr (.pOut [(.call "checked_add" [(.int (-9223372036854775807)), (.int (-2))])])]

end SpinelSem.FromRuby.CheckedAdd

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.CheckedAdd.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `def checked_add(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «checked_add» (call : Callee) : RubyM Value := do
  rescueM (do
    binop .add (← var "a") (← var "b")
  ) [{ classes := ["RangeError"], var := none }] [
    (do
      pure .nil
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «checked_add_eq» (call : Callee) : denote call CheckedAdd.«checked_add».body = «checked_add» call := by
  simp only [CheckedAdd.«checked_add», «checked_add», denote_unfold] <;> rfl

end SpinelSem.FromRuby.CheckedAdd.Code
