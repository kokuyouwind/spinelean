-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/regexp_specs.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RegexpSpecs

open SpinelSem

/-- `def key_of(line)` -/
def «key_of» : MethodDef where
  name := "key_of"
  params := ["line"]
  body := (.seq (.assign "$~" .nil) (.ite (.ite (.isA (.var "line") "NilClass") .nil (.ite (.assign "$~" (.send (.var "line") "%tilde" [(.send (.str "\\A(\\w+)=") "%regexp" [(.int 0)])])) (.send (.var "$~") "begin" [(.int 0)]) .nil)) (.ite (.var "$~") (.send (.var "$~") "[]" [(.int 1)]) .nil) .nil))

/-- `tests/programs/regexp_specs.rb` のプログラム全体。 -/
def program : Program := [
  .defn «key_of»,
  .expr (.pOut [(.call "key_of" [(.str "width=80")])]),
  .expr (.pOut [(.call "key_of" [(.str "=80")])]),
  .expr (.pOut [(.call "key_of" [(.str "no equal")])])]

end SpinelSem.FromRuby.RegexpSpecs

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RegexpSpecs.Code

open SpinelSem

/-- `def key_of(line)` を翻訳した Lean のコード（引数はローカル変数 `line`）。 -/
def «key_of» (call : Callee) : RubyM Value := do
  let _ ← assign "$~" .nil
  if (← (if (← isAM "NilClass" (← var "line")).truthy then (do pure .nil) else (do (if (← assign "$~" (← dispatch call (← var "line") "%tilde" [← dispatch call (← strLit "\\A(\\w+)=") "%regexp" [← lit 0]])).truthy then (do dispatch call (← var "$~") "begin" [← lit 0]) else (do pure .nil))))).truthy then
    if (← var "$~").truthy then
      dispatch call (← var "$~") "[]" [← lit 1]
    else
      pure .nil
  else
    pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «key_of_eq» (call : Callee) : denote call RegexpSpecs.«key_of».body = «key_of» call := by
  simp only [RegexpSpecs.«key_of», «key_of», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RegexpSpecs.Code
