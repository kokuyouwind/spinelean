-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/enumerator_new_endless.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EnumeratorNewEndless

open SpinelSem

/-- `class Enumerator__sr_1` の `def initialize(from, step)` -/
def Enumerator__sr_1.«initialize» : MethodDef where
  name := "initialize"
  params := ["from", "step"]
  body := (.seq (.ivarSet "@from" (.var "from")) (.ivarSet "@step" (.var "step")))

/-- `class Enumerator__sr_1` の `def each()` -/
def Enumerator__sr_1.«each» : MethodDef where
  name := "each"
  params := []
  body := (.seq (.assign "from" (.ivar "@from")) (.seq (.assign "step" (.ivar "@step")) (.seq (.assign "x" (.var "from")) (.whileLoop (.bool true) (.seq (.yield [(.var "x")]) (.assign "x" (.binop .add (.var "x") (.var "step"))))))))

/-- `class Enumerator__sr_1` -/
def «Enumerator__sr_1» : ClassDef where
  name := "Enumerator__sr_1"
  members := [.defn Enumerator__sr_1.«initialize», .defn Enumerator__sr_1.«each»]

/-- `def count_up(from, step, n)` -/
def «count_up» : MethodDef where
  name := "count_up"
  params := ["from", "step", "n"]
  body := (.seq (.assign "numbers" (.new "Enumerator" [(.new "Enumerator__sr_1" [(.var "from"), (.var "step")]), (.sym "each"), .nil])) (.send (.var "numbers") "first" [(.var "n")]))

/-- `tests/programs/enumerator_new_endless.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Enumerator__sr_1»,
  .defn «count_up»,
  .expr (.pOut [(.call "count_up" [(.int 3), (.int 4), (.int 5)])]),
  .expr (.pOut [(.call "count_up" [(.int 0), (.int (-2)), (.int 3)])]),
  .expr (.pOut [(.call "count_up" [(.int 7), (.int 1), (.int 1)])])]

end SpinelSem.FromRuby.EnumeratorNewEndless

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EnumeratorNewEndless.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Enumerator__sr_1` の `def initialize(from, step)` を翻訳した Lean のコード。 -/
def Enumerator__sr_1.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@from" (← var "from")
  ivarSet "@step" (← var "step")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Enumerator__sr_1.«initialize_eq» (call : Callee) : denote call EnumeratorNewEndless.Enumerator__sr_1.«initialize».body = Enumerator__sr_1.«initialize» call := by
  simp only [EnumeratorNewEndless.Enumerator__sr_1.«initialize», Enumerator__sr_1.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Enumerator__sr_1` の `def each()` を翻訳した Lean のコード。 -/
def Enumerator__sr_1.«each» (call : Callee) : RubyM Value := do
  let _ ← assign "from" (← ivar "@from")
  let _ ← assign "step" (← ivar "@step")
  let _ ← assign "x" (← var "from")
  whileM (do pure (.bool true)) (do
    let _ ← yieldM [← var "x"]
    assign "x" (← binop .add (← var "x") (← var "step"))
  )

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Enumerator__sr_1.«each_eq» (call : Callee) : denote call EnumeratorNewEndless.Enumerator__sr_1.«each».body = Enumerator__sr_1.«each» call := by
  simp only [EnumeratorNewEndless.Enumerator__sr_1.«each», Enumerator__sr_1.«each», denote_unfold] <;> rfl

/-- `def count_up(from, step, n)` を翻訳した Lean のコード（引数はローカル変数 `from`, `step`, `n`）。 -/
def «count_up» (call : Callee) : RubyM Value := do
  let _ ← assign "numbers" (← newObj call "Enumerator" [← newObj call "Enumerator__sr_1" [← var "from", ← var "step"], ← symLit "each", .nil])
  dispatch call (← var "numbers") "first" [← var "n"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «count_up_eq» (call : Callee) : denote call EnumeratorNewEndless.«count_up».body = «count_up» call := by
  simp only [EnumeratorNewEndless.«count_up», «count_up», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EnumeratorNewEndless.Code
