-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/to_enum_countdown.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ToEnumCountdown

open SpinelSem

/-- `class Enumerator__sr_1` の `def initialize(__sr_r)` -/
def Enumerator__sr_1.«initialize» : MethodDef where
  name := "initialize"
  params := ["__sr_r"]
  body := (.ivarSet "@__sr_r" (.var "__sr_r"))

/-- `class Enumerator__sr_1` の `def each()` -/
def Enumerator__sr_1.«each» : MethodDef where
  name := "each"
  params := []
  body := (.sendBlock (.ivar "@__sr_r") "each" [] ["a"] ["a"] (.yield [(.var "a")]))

/-- `class Enumerator__sr_1` -/
def «Enumerator__sr_1» : ClassDef where
  name := "Enumerator__sr_1"
  members := [.defn Enumerator__sr_1.«initialize», .defn Enumerator__sr_1.«each»]

/-- `class Countdown` の `def initialize(from)` -/
def Countdown.«initialize» : MethodDef where
  name := "initialize"
  params := ["from"]
  body := (.ivarSet "@from" (.var "from"))

/-- `class Countdown` の `def each()` -/
def Countdown.«each» : MethodDef where
  name := "each"
  params := []
  body := (.seq (.ite .blockGiven .nil (.ret (.new "Enumerator" [(.new "Enumerator__sr_1" [.self]), (.sym "each"), .nil]))) (.seq (.assign "i" (.ivar "@from")) (.seq (.whileLoop (.binop .gt (.var "i") (.int 0)) (.seq (.yield [(.var "i")]) (.assign "i" (.binop .sub (.var "i") (.int 1))))) .self)))

/-- `class Countdown` -/
def «Countdown» : ClassDef where
  name := "Countdown"
  members := [.defn Countdown.«initialize», .defn Countdown.«each»]

/-- `def countdown(n)` -/
def «countdown» : MethodDef where
  name := "countdown"
  params := ["n"]
  body := (.send (.send (.new "Countdown" [(.var "n")]) "each" []) "to_a" [])

/-- `tests/programs/to_enum_countdown.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Enumerator__sr_1»,
  .classDef «Countdown»,
  .defn «countdown»,
  .expr (.pOut [(.call "countdown" [(.int 5)])]),
  .expr (.pOut [(.call "countdown" [(.int 1)])]),
  .expr (.pOut [(.call "countdown" [(.int 0)])])]

end SpinelSem.FromRuby.ToEnumCountdown

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ToEnumCountdown.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Enumerator__sr_1` の `def initialize(__sr_r)` を翻訳した Lean のコード。 -/
def Enumerator__sr_1.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@__sr_r" (← var "__sr_r")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Enumerator__sr_1.«initialize_eq» (call : Callee) : denote call ToEnumCountdown.Enumerator__sr_1.«initialize».body = Enumerator__sr_1.«initialize» call := by
  simp only [ToEnumCountdown.Enumerator__sr_1.«initialize», Enumerator__sr_1.«initialize», denote_unfold] <;> rfl

/-- `class Enumerator__sr_1` の `def each()` を翻訳した Lean のコード。 -/
def Enumerator__sr_1.«each» (call : Callee) : RubyM Value := do
  sendBlock call (← ivar "@__sr_r") "each" [] (blockM ["a"] ["a"] (do
    yieldM [← var "a"]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Enumerator__sr_1.«each_eq» (call : Callee) : denote call ToEnumCountdown.Enumerator__sr_1.«each».body = Enumerator__sr_1.«each» call := by
  simp only [ToEnumCountdown.Enumerator__sr_1.«each», Enumerator__sr_1.«each», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Countdown` の `def initialize(from)` を翻訳した Lean のコード。 -/
def Countdown.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@from" (← var "from")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Countdown.«initialize_eq» (call : Callee) : denote call ToEnumCountdown.Countdown.«initialize».body = Countdown.«initialize» call := by
  simp only [ToEnumCountdown.Countdown.«initialize», Countdown.«initialize», denote_unfold] <;> rfl

/-- `class Countdown` の `def each()` を翻訳した Lean のコード。 -/
def Countdown.«each» (call : Callee) : RubyM Value := do
  let _ ← if (← blockGivenM).truthy then (do
      pure .nil
    ) else (do
      returnM (← newObj call "Enumerator" [← newObj call "Enumerator__sr_1" [← selfVal], ← symLit "each", .nil])
    )
  let _ ← assign "i" (← ivar "@from")
  let _ ← whileM (do binop .gt (← var "i") (← lit 0)) (do
    let _ ← yieldM [← var "i"]
    assign "i" (← binop .sub (← var "i") (← lit 1))
  )
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Countdown.«each_eq» (call : Callee) : denote call ToEnumCountdown.Countdown.«each».body = Countdown.«each» call := by
  simp only [ToEnumCountdown.Countdown.«each», Countdown.«each», denote_unfold] <;> rfl

/-- `def countdown(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «countdown» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← newObj call "Countdown" [← var "n"]) "each" []) "to_a" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «countdown_eq» (call : Callee) : denote call ToEnumCountdown.«countdown».body = «countdown» call := by
  simp only [ToEnumCountdown.«countdown», «countdown», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ToEnumCountdown.Code
