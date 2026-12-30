-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/tagged_exits.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.TaggedExits

open SpinelSem

/-- `def leave(tag, value)` -/
def «leave» : MethodDef where
  name := "leave"
  params := ["tag", "value"]
  body := (.callBlock "%catch" [(.send .nil "%conv" [(.str "%tag"), (.var "tag")])] [] [] (.call "%throw" [(.send .nil "%conv" [(.str "%tag"), (.var "tag")]), (.var "value")]))

/-- `def allowed(limit, n)` -/
def «allowed» : MethodDef where
  name := "allowed"
  params := ["limit", "n"]
  body := (.send (.range .nil (.var "limit") false) "cover?" [(.var "n")])

/-- `tests/programs/tagged_exits.rb` のプログラム全体。 -/
def program : Program := [
  .defn «leave»,
  .defn «allowed»,
  .expr (.seq (.constSet "$%catch" (.arr [])) (.pOut [(.call "leave" [(.int 3), (.sym "done")])])),
  .expr (.pOut [(.call "leave" [(.send .nil "%conv" [(.str "%lit"), (.str "stop")]), (.arr [(.int 1), (.int 2)])])]),
  .expr (.pOut [(.call "leave" [.nil, (.int 4)])]),
  .expr (.pOut [(.call "allowed" [(.int 10), (.int 10)]), (.call "allowed" [(.int 10), (.int 11)]), (.call "allowed" [(.int (-1)), (.int (-5))])])]

end SpinelSem.FromRuby.TaggedExits

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.TaggedExits.Code

open SpinelSem

/-- `def leave(tag, value)` を翻訳した Lean のコード（引数はローカル変数 `tag`, `value`）。 -/
def «leave» (call : Callee) : RubyM Value := do
  callBlockM call "%catch" [← dispatch call .nil "%conv" [← strLit "%tag", ← var "tag"]] (blockM [] [] (do
    call "%throw" [← dispatch call .nil "%conv" [← strLit "%tag", ← var "tag"], ← var "value"]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «leave_eq» (call : Callee) : denote call TaggedExits.«leave».body = «leave» call := by
  simp only [TaggedExits.«leave», «leave», denote_unfold] <;> rfl

/-- `def allowed(limit, n)` を翻訳した Lean のコード（引数はローカル変数 `limit`, `n`）。 -/
def «allowed» (call : Callee) : RubyM Value := do
  dispatch call (← rangeM false .nil (← var "limit")) "cover?" [← var "n"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «allowed_eq» (call : Callee) : denote call TaggedExits.«allowed».body = «allowed» call := by
  simp only [TaggedExits.«allowed», «allowed», denote_unfold] <;> rfl

end SpinelSem.FromRuby.TaggedExits.Code
