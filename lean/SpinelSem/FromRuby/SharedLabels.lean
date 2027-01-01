-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/shared_labels.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.SharedLabels

open SpinelSem

/-- `def head_of(s)` -/
def «head_of» : MethodDef where
  name := "head_of"
  params := ["s"]
  body := (.seq (.assign "%fs1" (.send .nil "%conv" [(.str "%made"), (.str "partition"), (.var "s"), (.send (.var "s") "partition" [(.str "-")])])) (.ite (.orOp (.isA (.var "%fs1") "String") (.isA (.var "%fs1") "MatchData")) (.seq (.assign "%fs2" (.send (.var "%fs1") "[]" [(.int 0)])) (.ite (.isA (.var "%fs2") "String") (.send (.var "%fs2") "%str_new" []) (.var "%fs2"))) (.send .nil "%conv" [(.str "%made"), (.str "[]"), (.var "%fs1"), (.send (.var "%fs1") "[]" [(.int 0)])])))

/-- `def stamp(s)` -/
def «stamp» : MethodDef where
  name := "stamp"
  params := ["s"]
  body := (.rescue (.raiseC "ArgumentError" (.send .nil "%conv" [(.str "%msg"), (.var "s")])) [{ classes := ["ArgumentError"], var := some (.var "e") }] [(.seq (.assign "e" (.send .nil "%conv" [(.str "%exc_id"), (.var "e")])) (.send (.var "e") "message" []))])

/-- `tests/programs/shared_labels.rb` のプログラム全体。 -/
def program : Program := [
  .defn «head_of»,
  .defn «stamp»,
  .expr (.assign "a" (.send (.str "ab-cd") "%str_new" [])),
  .expr (.assign "b" (.var "a")),
  .expr (.assign "h" (.call "head_of" [(.var "a")])),
  .expr (.send (.var "h") "<<" [(.str "!")]),
  .expr (.send (.var "b") "<<" [(.str "?")]),
  .expr (.pOut [(.var "h"), (.var "a"), (.send .nil "%conv" [(.str "%same_frozen"), (.var "a"), (.var "b")]), (.call "stamp" [(.var "a")])])]

end SpinelSem.FromRuby.SharedLabels

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.SharedLabels.Code

open SpinelSem

/-- `def head_of(s)` を翻訳した Lean のコード（引数はローカル変数 `s`）。 -/
def «head_of» (call : Callee) : RubyM Value := do
  let _ ← assign "%fs1" (← dispatch call .nil "%conv" [← strLit "%made", ← strLit "partition", ← var "s", ← dispatch call (← var "s") "partition" [← strLit "-"]])
  if (← orM (do isAM "String" (← var "%fs1")) (do isAM "MatchData" (← var "%fs1"))).truthy then
    let _ ← assign "%fs2" (← dispatch call (← var "%fs1") "[]" [← lit 0])
    if (← isAM "String" (← var "%fs2")).truthy then
      dispatch call (← var "%fs2") "%str_new" []
    else
      var "%fs2"
  else
    dispatch call .nil "%conv" [← strLit "%made", ← strLit "[]", ← var "%fs1", ← dispatch call (← var "%fs1") "[]" [← lit 0]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «head_of_eq» (call : Callee) : denote call SharedLabels.«head_of».body = «head_of» call := by
  simp only [SharedLabels.«head_of», «head_of», denote_unfold] <;> rfl

/-- `def stamp(s)` を翻訳した Lean のコード（引数はローカル変数 `s`）。 -/
def «stamp» (call : Callee) : RubyM Value := do
  rescueM (do
    raiseCM "ArgumentError" (← dispatch call .nil "%conv" [← strLit "%msg", ← var "s"])
  ) [{ classes := ["ArgumentError"], var := some (.var "e") }] [
    (do
      let _ ← assign "e" (← dispatch call .nil "%conv" [← strLit "%exc_id", ← var "e"])
      dispatch call (← var "e") "message" []
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «stamp_eq» (call : Callee) : denote call SharedLabels.«stamp».body = «stamp» call := by
  simp only [SharedLabels.«stamp», «stamp», denote_unfold] <;> rfl

end SpinelSem.FromRuby.SharedLabels.Code
