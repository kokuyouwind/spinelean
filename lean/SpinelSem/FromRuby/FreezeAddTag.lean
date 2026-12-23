-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/freeze_add_tag.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.FreezeAddTag

open SpinelSem

/-- `def add_tag(tags, t)` -/
def «add_tag» : MethodDef where
  name := "add_tag"
  params := ["tags", "t"]
  body := (.send (.var "tags") "<<" [(.var "t")])

/-- `tests/programs/freeze_add_tag.rb` のプログラム全体。 -/
def program : Program := [
  .defn «add_tag»,
  .expr (.assign "tags" (.arr [(.int 1), (.int 2)])),
  .expr (.call "add_tag" [(.var "tags"), (.int 3)]),
  .expr (.send .nil "%conv" [(.str "%freeze"), (.var "tags")]),
  .expr (.rescue (.call "add_tag" [(.var "tags"), (.int 4)]) [{ classes := ["FrozenError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])]),
  .expr (.pOut [(.var "tags")])]

end SpinelSem.FromRuby.FreezeAddTag

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.FreezeAddTag.Code

open SpinelSem

/-- `def add_tag(tags, t)` を翻訳した Lean のコード（引数はローカル変数 `tags`, `t`）。 -/
def «add_tag» (call : Callee) : RubyM Value := do
  dispatch call (← var "tags") "<<" [← var "t"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «add_tag_eq» (call : Callee) : denote call FreezeAddTag.«add_tag».body = «add_tag» call := by
  simp only [FreezeAddTag.«add_tag», «add_tag», denote_unfold] <;> rfl

end SpinelSem.FromRuby.FreezeAddTag.Code
