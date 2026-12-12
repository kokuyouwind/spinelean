-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/dig_paths.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.DigPaths

open SpinelSem

/-- `def setting(config, section, key)` -/
def «setting» : MethodDef where
  name := "setting"
  params := ["config", "section", "key"]
  body := (.send (.var "config") "dig" [(.var "section"), (.var "key")])

/-- `tests/programs/dig_paths.rb` のプログラム全体。 -/
def program : Program := [
  .defn «setting»,
  .expr (.assign "config" (.hash [.nil, (.sym "db"), (.hash [.nil, (.sym "host"), (.str "localhost"), (.sym "ports"), (.arr [(.int 5432), (.int 5433)])]), (.sym "cache"), (.hash [.nil, (.sym "ttl"), (.int 60)])])),
  .expr (.pOut [(.call "setting" [(.var "config"), (.sym "db"), (.sym "host")]), (.call "setting" [(.var "config"), (.sym "cache"), (.sym "ttl")]), (.call "setting" [(.var "config"), (.sym "log"), (.sym "level")])]),
  .expr (.pOut [(.send (.var "config") "dig" [(.sym "db"), (.sym "ports"), (.int 1)]), (.send (.var "config") "dig" [(.sym "db"), (.sym "ports"), (.int 5)])]),
  .expr (.assign "grid" (.arr [(.arr [(.int 1), (.int 2), (.int 3)]), (.arr [(.int 4), (.int 5), (.int 6)])])),
  .expr (.pOut [(.send (.var "grid") "dig" [(.int 1), (.int 2)]), (.send (.var "grid") "dig" [(.int 0), (.int (-1))]), (.send (.var "grid") "dig" [(.int 2), (.int 0)])]),
  .expr (.assign "rows" (.arr [(.hash [.nil, (.sym "name"), (.str "a"), (.sym "tags"), (.arr [(.sym "x"), (.sym "y")])]), (.hash [.nil, (.sym "name"), (.str "b"), (.sym "tags"), (.arr [])])])),
  .expr (.pOut [(.send (.var "rows") "dig" [(.int 0), (.sym "tags"), (.int 1)]), (.send (.var "rows") "dig" [(.int 1), (.sym "tags"), (.int 0)])]),
  .expr (.rescue (.pOut [(.send (.hash [.nil, (.sym "flag"), (.bool true)]) "dig" [(.sym "flag"), (.int 0)])]) [{ classes := ["TypeError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])])]

end SpinelSem.FromRuby.DigPaths

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.DigPaths.Code

open SpinelSem

/-- `def setting(config, section, key)` を翻訳した Lean のコード（引数はローカル変数 `config`, `section`, `key`）。 -/
def «setting» (call : Callee) : RubyM Value := do
  dispatch call (← var "config") "dig" [← var "section", ← var "key"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «setting_eq» (call : Callee) : denote call DigPaths.«setting».body = «setting» call := by
  simp only [DigPaths.«setting», «setting», denote_unfold] <;> rfl

end SpinelSem.FromRuby.DigPaths.Code
