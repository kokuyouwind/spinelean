-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/string_misc_specs.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.StringMiscSpecs

open SpinelSem

/-- `def literal(s)` -/
def «literal» : MethodDef where
  name := "literal"
  params := ["s"]
  body := (.send (.var "s") "dump" [])

/-- `tests/programs/string_misc_specs.rb` のプログラム全体。 -/
def program : Program := [
  .defn «literal»,
  .expr (.pOut [(.call "literal" [(.str "hello world")])]),
  .expr (.pOut [(.call "literal" [(.str "a\tb\"c")])]),
  .expr (.pOut [(.call "literal" [(.str "1 #{x}")])])]

end SpinelSem.FromRuby.StringMiscSpecs

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.StringMiscSpecs.Code

open SpinelSem

/-- `def literal(s)` を翻訳した Lean のコード（引数はローカル変数 `s`）。 -/
def «literal» (call : Callee) : RubyM Value := do
  dispatch call (← var "s") "dump" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «literal_eq» (call : Callee) : denote call StringMiscSpecs.«literal».body = «literal» call := by
  simp only [StringMiscSpecs.«literal», «literal», denote_unfold] <;> rfl

end SpinelSem.FromRuby.StringMiscSpecs.Code
