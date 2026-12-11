-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_settings.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashSettings

open SpinelSem

/-- `def with_defaults(user)` -/
def «with_defaults» : MethodDef where
  name := "with_defaults"
  params := ["user"]
  body := (.send (.hash [.nil, (.sym "width"), (.int 80), (.sym "height"), (.int 24), (.sym "color"), (.int 1)]) "merge" [(.var "user")])

/-- `def size_of(conf)` -/
def «size_of» : MethodDef where
  name := "size_of"
  params := ["conf"]
  body := (.send (.var "conf") "values_at" [(.sym "width"), (.sym "height")])

/-- `def name_of(conf, v)` -/
def «name_of» : MethodDef where
  name := "name_of"
  params := ["conf", "v"]
  body := (.send (.var "conf") "key" [(.var "v")])

/-- `tests/programs/hash_settings.rb` のプログラム全体。 -/
def program : Program := [
  .defn «with_defaults»,
  .defn «size_of»,
  .defn «name_of»,
  .expr (.assign "conf" (.call "with_defaults" [(.hash [.nil, (.sym "height"), (.int 40)])])),
  .expr (.pOut [(.var "conf")]),
  .expr (.pOut [(.call "size_of" [(.var "conf")])]),
  .expr (.pOut [(.call "name_of" [(.var "conf"), (.int 1)])]),
  .expr (.pOut [(.send (.var "conf") "invert" [])]),
  .expr (.pOut [(.send (.var "conf") "slice" [(.sym "color"), (.sym "width")])]),
  .expr (.pOut [(.send (.var "conf") "except" [(.sym "color")])]),
  .expr (.send (.var "conf") "store" [(.sym "depth"), (.int 3)]),
  .expr (.pOut [(.var "conf")]),
  .expr (.pOut [(.send .nil "|" [(.send (.var "conf") "key?" [(.sym "depth")])]), (.send (.bool true) "&" [(.send (.var "conf") "key?" [(.sym "none")])])])]

end SpinelSem.FromRuby.HashSettings

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashSettings.Code

open SpinelSem

/-- `def with_defaults(user)` を翻訳した Lean のコード（引数はローカル変数 `user`）。 -/
def «with_defaults» (call : Callee) : RubyM Value := do
  dispatch call (← hashLit [.nil, ← symLit "width", ← lit 80, ← symLit "height", ← lit 24, ← symLit "color", ← lit 1]) "merge" [← var "user"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «with_defaults_eq» (call : Callee) : denote call HashSettings.«with_defaults».body = «with_defaults» call := by
  simp only [HashSettings.«with_defaults», «with_defaults», denote_unfold] <;> rfl

/-- `def size_of(conf)` を翻訳した Lean のコード（引数はローカル変数 `conf`）。 -/
def «size_of» (call : Callee) : RubyM Value := do
  dispatch call (← var "conf") "values_at" [← symLit "width", ← symLit "height"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «size_of_eq» (call : Callee) : denote call HashSettings.«size_of».body = «size_of» call := by
  simp only [HashSettings.«size_of», «size_of», denote_unfold] <;> rfl

/-- `def name_of(conf, v)` を翻訳した Lean のコード（引数はローカル変数 `conf`, `v`）。 -/
def «name_of» (call : Callee) : RubyM Value := do
  dispatch call (← var "conf") "key" [← var "v"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «name_of_eq» (call : Callee) : denote call HashSettings.«name_of».body = «name_of» call := by
  simp only [HashSettings.«name_of», «name_of», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashSettings.Code
