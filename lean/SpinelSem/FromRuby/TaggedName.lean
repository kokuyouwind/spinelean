-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/tagged_name.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.TaggedName

open SpinelSem

/-- `def tagged(name)` -/
def «tagged» : MethodDef where
  name := "tagged"
  params := ["name"]
  body := (.seq (.assign "out" (.orOp (.var "name") (.send .nil "%conv" [(.str "%str_lit"), (.str "guest")]))) (.seq (.ite (.send .nil "%conv" [(.str "%frozen?"), (.var "out")]) (.assign "out" (.send (.var "out") "%str_new" [])) .nil) (.seq (.send (.var "out") "<<" [(.str "!")]) (.var "out"))))

/-- `tests/programs/tagged_name.rb` のプログラム全体。 -/
def program : Program := [
  .defn «tagged»,
  .expr (.pOut [(.call "tagged" [.nil])]),
  .expr (.pOut [(.call "tagged" [.nil])]),
  .expr (.assign "s" (.send (.interp [(.str "user "), (.int 1)]) "%str_new" [])),
  .expr (.pOut [(.send .nil "%conv" [(.str "%same_frozen"), (.call "tagged" [(.var "s")]), (.var "s")])]),
  .expr (.pOut [(.var "s")])]

end SpinelSem.FromRuby.TaggedName

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.TaggedName.Code

open SpinelSem

/-- `def tagged(name)` を翻訳した Lean のコード（引数はローカル変数 `name`）。 -/
def «tagged» (call : Callee) : RubyM Value := do
  let _ ← assign "out" (← orM (do var "name") (do dispatch call .nil "%conv" [← strLit "%str_lit", ← strLit "guest"]))
  let _ ← if (← dispatch call .nil "%conv" [← strLit "%frozen?", ← var "out"]).truthy then (do
      assign "out" (← dispatch call (← var "out") "%str_new" [])
    ) else (do
      pure .nil
    )
  let _ ← dispatch call (← var "out") "<<" [← strLit "!"]
  var "out"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «tagged_eq» (call : Callee) : denote call TaggedName.«tagged».body = «tagged» call := by
  simp only [TaggedName.«tagged», «tagged», denote_unfold] <;> rfl

end SpinelSem.FromRuby.TaggedName.Code
