-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/with_unit.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.WithUnit

open SpinelSem

/-- `def with_unit(x)` -/
def «with_unit» : MethodDef where
  name := "with_unit"
  params := ["x"]
  body := (.seq (.assign "text" (.ite (.isA (.var "x") "Symbol") (.send .nil "%conv" [(.str "%str_lit"), (.send (.var "x") "to_s" [])]) (.ite (.orOp (.orOp (.orOp (.orOp (.orOp (.isA (.var "x") "Integer") (.isA (.var "x") "Float")) (.isA (.var "x") "Array")) (.isA (.var "x") "Hash")) (.isA (.var "x") "Rational")) (.isA (.var "x") "Complex")) (.send (.send (.var "x") "to_s" []) "%str_new" []) (.send .nil "%conv" [(.str "%made"), (.str "to_s"), (.var "x"), (.send (.var "x") "to_s" [])])))) (.seq (.send (.var "text") "<<" [(.str "px")]) (.var "text")))

/-- `tests/programs/with_unit.rb` のプログラム全体。 -/
def program : Program := [
  .defn «with_unit»,
  .expr (.pOut [(.call "with_unit" [(.int 12)])]),
  .expr (.pOut [(.call "with_unit" [(.int (-3))])]),
  .expr (.assign "s" (.send (.interp [(.str "4"), (.int 5)]) "%str_new" [])),
  .expr (.pOut [(.call "with_unit" [(.var "s")])]),
  .expr (.pOut [(.var "s")]),
  .expr (.pOut [(.send .nil "%conv" [(.str "%same_frozen"), (.call "with_unit" [(.var "s")]), (.var "s")])])]

end SpinelSem.FromRuby.WithUnit

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.WithUnit.Code

open SpinelSem

/-- `def with_unit(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «with_unit» (call : Callee) : RubyM Value := do
  let _ ← assign "text" (← (if (← isAM "Symbol" (← var "x")).truthy then (do dispatch call .nil "%conv" [← strLit "%str_lit", ← dispatch call (← var "x") "to_s" []]) else (do (if (← orM (do orM (do orM (do orM (do orM (do isAM "Integer" (← var "x")) (do isAM "Float" (← var "x"))) (do isAM "Array" (← var "x"))) (do isAM "Hash" (← var "x"))) (do isAM "Rational" (← var "x"))) (do isAM "Complex" (← var "x"))).truthy then (do dispatch call (← dispatch call (← var "x") "to_s" []) "%str_new" []) else (do dispatch call .nil "%conv" [← strLit "%made", ← strLit "to_s", ← var "x", ← dispatch call (← var "x") "to_s" []])))))
  let _ ← dispatch call (← var "text") "<<" [← strLit "px"]
  var "text"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «with_unit_eq» (call : Callee) : denote call WithUnit.«with_unit».body = «with_unit» call := by
  simp only [WithUnit.«with_unit», «with_unit», denote_unfold] <;> rfl

end SpinelSem.FromRuby.WithUnit.Code
