-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/regexp_more_specs.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RegexpMoreSpecs

open SpinelSem

/-- `def version_of(line)` -/
def «version_of» : MethodDef where
  name := "version_of"
  params := ["line"]
  body := (.ite (.seq (.assign "$~" (.send (.send (.str "(?<major>\\d+)\\.(?<minor>\\d+)") "%regexp" [(.int 0)]) "%tilde" [(.var "line")])) (.seq (.assign "major" (.ite (.var "$~") (.send (.var "$~") "[]" [(.sym "major")]) .nil)) (.seq (.assign "minor" (.ite (.var "$~") (.send (.var "$~") "[]" [(.sym "minor")]) .nil)) (.ite (.var "$~") (.send (.var "$~") "begin" [(.int 0)]) .nil)))) (.binop .add (.binop .mul (.send (.var "major") "to_i" []) (.int 100)) (.send (.var "minor") "to_i" [])) .nil)

/-- `def head_tail(s)` -/
def «head_tail» : MethodDef where
  name := "head_tail"
  params := ["s"]
  body := (.send (.var "s") "split" [(.send (.str "[-_]") "%regexp" [(.int 0)]), (.int 2)])

/-- `tests/programs/regexp_more_specs.rb` のプログラム全体。 -/
def program : Program := [
  .defn «version_of»,
  .defn «head_tail»,
  .expr (.pOut [(.call "version_of" [(.str "ruby 4.0")])]),
  .expr (.pOut [(.call "version_of" [(.str "none")])]),
  .expr (.pOut [(.call "head_tail" [(.str "a-b_c")])])]

end SpinelSem.FromRuby.RegexpMoreSpecs

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RegexpMoreSpecs.Code

open SpinelSem

/-- `def version_of(line)` を翻訳した Lean のコード（引数はローカル変数 `line`）。 -/
def «version_of» (call : Callee) : RubyM Value := do
  if (← (do
    let _ ← assign "$~" (← dispatch call (← dispatch call (← strLit "(?<major>\\d+)\\.(?<minor>\\d+)") "%regexp" [← lit 0]) "%tilde" [← var "line"])
    let _ ← assign "major" (← (if (← var "$~").truthy then (do dispatch call (← var "$~") "[]" [← symLit "major"]) else (do pure .nil)))
    let _ ← assign "minor" (← (if (← var "$~").truthy then (do dispatch call (← var "$~") "[]" [← symLit "minor"]) else (do pure .nil)))
    if (← var "$~").truthy then
      dispatch call (← var "$~") "begin" [← lit 0]
    else
      pure .nil
  )).truthy then
    binop .add (← binop .mul (← dispatch call (← var "major") "to_i" []) (← lit 100)) (← dispatch call (← var "minor") "to_i" [])
  else
    pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «version_of_eq» (call : Callee) : denote call RegexpMoreSpecs.«version_of».body = «version_of» call := by
  simp only [RegexpMoreSpecs.«version_of», «version_of», denote_unfold] <;> rfl

/-- `def head_tail(s)` を翻訳した Lean のコード（引数はローカル変数 `s`）。 -/
def «head_tail» (call : Callee) : RubyM Value := do
  dispatch call (← var "s") "split" [← dispatch call (← strLit "[-_]") "%regexp" [← lit 0], ← lit 2]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «head_tail_eq» (call : Callee) : denote call RegexpMoreSpecs.«head_tail».body = «head_tail» call := by
  simp only [RegexpMoreSpecs.«head_tail», «head_tail», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RegexpMoreSpecs.Code
