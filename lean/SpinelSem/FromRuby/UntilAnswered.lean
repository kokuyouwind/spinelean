-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/until_answered.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.UntilAnswered

open SpinelSem

/-- `class Asker` の `def initialize(n)` -/
def Asker.«initialize» : MethodDef where
  name := "initialize"
  params := ["n"]
  body := (.ivarSet "@n" (.var "n"))

/-- `class Asker` の `def each()` -/
def Asker.«each» : MethodDef where
  name := "each"
  params := []
  body := (.seq (.assign "i" (.int 0)) (.seq (.whileLoop (.binop .lt (.var "i") (.ivar "@n")) (.seq (.assign "i" (.binop .add (.var "i") (.int 1))) (.ite (.yield [(.var "i")]) (.ret (.var "i")) .nil))) .nil))

/-- `class Asker` -/
def «Asker» : ClassDef where
  name := "Asker"
  members := [.defn Asker.«initialize», .defn Asker.«each»]
  includes := ["Enumerable"]

/-- `def asked(n)` -/
def «asked» : MethodDef where
  name := "asked"
  params := ["n"]
  body := (.send (.new "Asker" [(.var "n")]) "to_a" [])

/-- `tests/programs/until_answered.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Asker»,
  .defn «asked»,
  .expr (.pOut [(.call "asked" [(.int 3)])]),
  .expr (.pOut [(.send (.new "Asker" [(.int 4)]) "count" [])]),
  .expr (.pOut [(.sendBlock (.new "Asker" [(.int 5)]) "each" [] ["i"] ["i"] (.binop .gt (.binop .mul (.var "i") (.var "i")) (.int 10)))])]

end SpinelSem.FromRuby.UntilAnswered

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.UntilAnswered.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Asker` の `def initialize(n)` を翻訳した Lean のコード。 -/
def Asker.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@n" (← var "n")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Asker.«initialize_eq» (call : Callee) : denote call UntilAnswered.Asker.«initialize».body = Asker.«initialize» call := by
  simp only [UntilAnswered.Asker.«initialize», Asker.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Asker` の `def each()` を翻訳した Lean のコード。 -/
def Asker.«each» (call : Callee) : RubyM Value := do
  let _ ← assign "i" (← lit 0)
  let _ ← whileM (do binop .lt (← var "i") (← ivar "@n")) (do
    let _ ← assign "i" (← binop .add (← var "i") (← lit 1))
    if (← yieldM [← var "i"]).truthy then
      returnM (← var "i")
    else
      pure .nil
  )
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Asker.«each_eq» (call : Callee) : denote call UntilAnswered.Asker.«each».body = Asker.«each» call := by
  simp only [UntilAnswered.Asker.«each», Asker.«each», denote_unfold] <;> rfl

/-- `def asked(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «asked» (call : Callee) : RubyM Value := do
  dispatch call (← newObj call "Asker" [← var "n"]) "to_a" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «asked_eq» (call : Callee) : denote call UntilAnswered.«asked».body = «asked» call := by
  simp only [UntilAnswered.«asked», «asked», denote_unfold] <;> rfl

end SpinelSem.FromRuby.UntilAnswered.Code
