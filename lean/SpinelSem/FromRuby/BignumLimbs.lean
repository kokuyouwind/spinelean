-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/bignum_limbs.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.BignumLimbs

open SpinelSem

/-- `def hi(x)` -/
def «hi» : MethodDef where
  name := "hi"
  params := ["x"]
  body := (.binop .div (.var "x") (.int 18446744073709551616))

/-- `def lo(x)` -/
def «lo» : MethodDef where
  name := "lo"
  params := ["x"]
  body := (.binop .mod (.var "x") (.int 18446744073709551616))

/-- `def join(h, l)` -/
def «join» : MethodDef where
  name := "join"
  params := ["h", "l"]
  body := (.binop .add (.binop .mul (.var "h") (.int 18446744073709551616)) (.var "l"))

/-- `tests/programs/bignum_limbs.rb` のプログラム全体。 -/
def program : Program := [
  .defn «hi»,
  .defn «lo»,
  .defn «join»,
  .expr (.assign "x" (.binop .add (.int 1267650600228229401496703205376) (.int 12345))),
  .expr (.pOut [(.call "hi" [(.var "x")])]),
  .expr (.pOut [(.call "lo" [(.var "x")])]),
  .expr (.pOut [(.binop .eq (.call "join" [(.call "hi" [(.var "x")]), (.call "lo" [(.var "x")])]) (.var "x"))]),
  .expr (.assign "y" (.neg (.int 2503155504993241601315571986085849))),
  .expr (.pOut [(.call "hi" [(.var "y")])]),
  .expr (.pOut [(.call "lo" [(.var "y")])]),
  .expr (.pOut [(.binop .eq (.call "join" [(.call "hi" [(.var "y")]), (.call "lo" [(.var "y")])]) (.var "y"))]),
  .expr (.pOut [(.call "lo" [(.int 7)])]),
  .expr (.pOut [(.call "join" [(.int 0), (.int 5)])]),
  .expr (.pOut [(.call "join" [(.int 1), (.int 0)])])]

end SpinelSem.FromRuby.BignumLimbs

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.BignumLimbs.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `def hi(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «hi» (call : Callee) : RubyM Value := do
  binop .div (← var "x") (← lit 18446744073709551616)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hi_eq» (call : Callee) : denote call BignumLimbs.«hi».body = «hi» call := by
  simp only [BignumLimbs.«hi», «hi», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `def lo(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «lo» (call : Callee) : RubyM Value := do
  binop .mod (← var "x") (← lit 18446744073709551616)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «lo_eq» (call : Callee) : denote call BignumLimbs.«lo».body = «lo» call := by
  simp only [BignumLimbs.«lo», «lo», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `def join(h, l)` を翻訳した Lean のコード（引数はローカル変数 `h`, `l`）。 -/
def «join» (call : Callee) : RubyM Value := do
  binop .add (← binop .mul (← var "h") (← lit 18446744073709551616)) (← var "l")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «join_eq» (call : Callee) : denote call BignumLimbs.«join».body = «join» call := by
  simp only [BignumLimbs.«join», «join», denote_unfold] <;> rfl

end SpinelSem.FromRuby.BignumLimbs.Code
