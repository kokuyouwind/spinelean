-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/reverse_each_spec.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ReverseEachSpec

open SpinelSem

/-- `def rev_scaled(xs, m)` -/
def «rev_scaled» : MethodDef where
  name := "rev_scaled"
  params := ["xs", "m"]
  body := (.seq (.assign "e" (.send (.var "xs") "reverse_each" [])) (.sendBlock (.var "e") "map" [] ["x"] ["x"] (.binop .mul (.var "x") (.var "m"))))

/-- `def horner(ds, b)` -/
def «horner» : MethodDef where
  name := "horner"
  params := ["ds", "b"]
  body := (.seq (.assign "n" (.int 0)) (.seq (.sendBlock (.var "ds") "reverse_each" [] ["d"] ["d"] (.assign "n" (.binop .add (.binop .mul (.var "n") (.var "b")) (.var "d")))) (.var "n")))

/-- `tests/programs/reverse_each_spec.rb` のプログラム全体。 -/
def program : Program := [
  .defn «rev_scaled»,
  .defn «horner»,
  .expr (.pOut [(.call "rev_scaled" [(.arr [(.int 1), (.int 2), (.int 3)]), (.int 10)])]),
  .expr (.pOut [(.call "rev_scaled" [(.arr []), (.int 3)])]),
  .expr (.pOut [(.call "horner" [(.arr [(.int 3), (.int 2), (.int 1)]), (.int 10)])]),
  .expr (.pOut [(.call "horner" [(.arr [(.int 1), (.int 0), (.int 1), (.int 1)]), (.int 2)])]),
  .expr (.pOut [(.call "horner" [(.arr []), (.int 7)])])]

end SpinelSem.FromRuby.ReverseEachSpec

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ReverseEachSpec.Code

open SpinelSem

/-- `def rev_scaled(xs, m)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `m`）。 -/
def «rev_scaled» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← var "xs") "reverse_each" [])
  sendBlock call (← var "e") "map" [] (blockM ["x"] ["x"] (do
    binop .mul (← var "x") (← var "m")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «rev_scaled_eq» (call : Callee) : denote call ReverseEachSpec.«rev_scaled».body = «rev_scaled» call := by
  simp only [ReverseEachSpec.«rev_scaled», «rev_scaled», denote_unfold] <;> rfl

/-- `def horner(ds, b)` を翻訳した Lean のコード（引数はローカル変数 `ds`, `b`）。 -/
def «horner» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← lit 0)
  let _ ← sendBlock call (← var "ds") "reverse_each" [] (blockM ["d"] ["d"] (do
    assign "n" (← binop .add (← binop .mul (← var "n") (← var "b")) (← var "d"))
  ))
  var "n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «horner_eq» (call : Callee) : denote call ReverseEachSpec.«horner».body = «horner» call := by
  simp only [ReverseEachSpec.«horner», «horner», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ReverseEachSpec.Code
