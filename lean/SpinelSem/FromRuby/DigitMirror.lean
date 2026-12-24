-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/digit_mirror.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.DigitMirror

open SpinelSem

/-- `class Digits` の `def initialize(a, b)` -/
def Digits.«initialize» : MethodDef where
  name := "initialize"
  params := ["a", "b"]
  body := (.seq (.ivarSet "@a" (.var "a")) (.ivarSet "@b" (.var "b")))

/-- `class Digits` の `def each()` -/
def Digits.«each» : MethodDef where
  name := "each"
  params := []
  body := (.seq (.yield [(.arr [(.ivar "@a"), (.ivar "@b")])]) (.yield [(.arr [(.ivar "@b"), (.ivar "@a")])]))

/-- `class Digits` -/
def «Digits» : ClassDef where
  name := "Digits"
  members := [.defn Digits.«initialize», .defn Digits.«each»]
  includes := ["Enumerable"]

/-- `def mirrored(a, b)` -/
def «mirrored» : MethodDef where
  name := "mirrored"
  params := ["a", "b"]
  body := (.seq (.assign "sum" (.int 0)) (.seq (.sendBlock (.new "Digits" [(.var "a"), (.var "b")]) "each" [] ["x", "y"] ["x", "y"] (.assign "sum" (.binop .add (.var "sum") (.binop .add (.binop .mul (.int 10) (.var "x")) (.var "y"))))) (.var "sum")))

/-- `tests/programs/digit_mirror.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Digits»,
  .defn «mirrored»,
  .expr (.pOut [(.call "mirrored" [(.int 4), (.int 7)])]),
  .expr (.pOut [(.send (.new "Digits" [(.int 4), (.int 7)]) "to_a" [])]),
  .expr (.pOut [(.sendBlock (.new "Digits" [(.int 4), (.int 7)]) "map" [] ["x", "__sr_1"] ["x", "__sr_1"] (.var "x"))])]

end SpinelSem.FromRuby.DigitMirror

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.DigitMirror.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Digits` の `def initialize(a, b)` を翻訳した Lean のコード。 -/
def Digits.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@a" (← var "a")
  ivarSet "@b" (← var "b")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Digits.«initialize_eq» (call : Callee) : denote call DigitMirror.Digits.«initialize».body = Digits.«initialize» call := by
  simp only [DigitMirror.Digits.«initialize», Digits.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Digits` の `def each()` を翻訳した Lean のコード。 -/
def Digits.«each» (call : Callee) : RubyM Value := do
  let _ ← yieldM [← arrLit [← ivar "@a", ← ivar "@b"]]
  yieldM [← arrLit [← ivar "@b", ← ivar "@a"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Digits.«each_eq» (call : Callee) : denote call DigitMirror.Digits.«each».body = Digits.«each» call := by
  simp only [DigitMirror.Digits.«each», Digits.«each», denote_unfold] <;> rfl

/-- `def mirrored(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «mirrored» (call : Callee) : RubyM Value := do
  let _ ← assign "sum" (← lit 0)
  let _ ← sendBlock call (← newObj call "Digits" [← var "a", ← var "b"]) "each" [] (blockM ["x", "y"] ["x", "y"] (do
    assign "sum" (← binop .add (← var "sum") (← binop .add (← binop .mul (← lit 10) (← var "x")) (← var "y")))
  ))
  var "sum"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «mirrored_eq» (call : Callee) : denote call DigitMirror.«mirrored».body = «mirrored» call := by
  simp only [DigitMirror.«mirrored», «mirrored», denote_unfold] <;> rfl

end SpinelSem.FromRuby.DigitMirror.Code
