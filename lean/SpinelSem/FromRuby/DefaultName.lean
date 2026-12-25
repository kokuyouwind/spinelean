-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/default_name.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.DefaultName

open SpinelSem

/-- `def guest_name?(name)` -/
def «guest_name?» : MethodDef where
  name := "guest_name?"
  params := ["name"]
  body := (.seq (.assign "shown" (.orOp (.var "name") (.send .nil "%conv" [(.str "%freeze"), (.send (.str "guest") "%str_new" [])]))) (.send .nil "%conv" [(.str "%frozen?"), (.var "shown")]))

/-- `def pick(flag, s)` -/
def «pick» : MethodDef where
  name := "pick"
  params := ["flag", "s"]
  body := (.ite (.var "flag") (.var "s") (.send (.interp [(.var "s"), (.str "!")]) "%str_new" []))

/-- `tests/programs/default_name.rb` のプログラム全体。 -/
def program : Program := [
  .defn «guest_name?»,
  .expr (.pOut [(.call "guest_name?" [.nil])]),
  .expr (.pOut [(.call "guest_name?" [(.send (.interp [(.str "user "), (.int 1)]) "%str_new" [])])]),
  .defn «pick»,
  .expr (.assign "s" (.send (.interp [(.str "a"), (.int 2)]) "%str_new" [])),
  .expr (.pOut [(.send .nil "%conv" [(.str "%same_frozen"), (.call "pick" [(.bool true), (.var "s")]), (.var "s")])]),
  .expr (.pOut [(.send .nil "%conv" [(.str "%same_frozen"), (.call "pick" [(.bool false), (.var "s")]), (.var "s")])]),
  .expr (.assign "t" (.call "pick" [(.bool false), (.var "s")])),
  .expr (.send (.var "t") "<<" [(.str "?")]),
  .expr (.pOut [(.var "t"), (.var "s")]),
  .expr (.rescue (.seq (.assign "u" (.orOp (.bool false) (.send .nil "%conv" [(.str "%freeze"), (.send (.str "lit") "%str_new" [])]))) (.send (.var "u") "<<" [(.str "x")])) [{ classes := ["FrozenError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])])]

end SpinelSem.FromRuby.DefaultName

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.DefaultName.Code

open SpinelSem

/-- `def guest_name?(name)` を翻訳した Lean のコード（引数はローカル変数 `name`）。 -/
def «guest_name?» (call : Callee) : RubyM Value := do
  let _ ← assign "shown" (← orM (do var "name") (do dispatch call .nil "%conv" [← strLit "%freeze", ← dispatch call (← strLit "guest") "%str_new" []]))
  dispatch call .nil "%conv" [← strLit "%frozen?", ← var "shown"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «guest_name?_eq» (call : Callee) : denote call DefaultName.«guest_name?».body = «guest_name?» call := by
  simp only [DefaultName.«guest_name?», «guest_name?», denote_unfold] <;> rfl

/-- `def pick(flag, s)` を翻訳した Lean のコード（引数はローカル変数 `flag`, `s`）。 -/
def «pick» (call : Callee) : RubyM Value := do
  if (← var "flag").truthy then
    var "s"
  else
    dispatch call (← interp [← var "s", ← strLit "!"]) "%str_new" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «pick_eq» (call : Callee) : denote call DefaultName.«pick».body = «pick» call := by
  simp only [DefaultName.«pick», «pick», denote_unfold] <;> rfl

end SpinelSem.FromRuby.DefaultName.Code
