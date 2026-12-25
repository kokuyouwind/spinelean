-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/radix_label.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RadixLabel

open SpinelSem

/-- `def __sr_miscounted(message)` -/
def «__sr_miscounted» : MethodDef where
  name := "__sr_miscounted"
  params := ["message"]
  body := (.raiseC "ArgumentError" (.var "message"))

/-- `def __sr_known(x, names)` -/
def «__sr_known» : MethodDef where
  name := "__sr_known"
  params := ["x", "names"]
  body := (.notOp (.isA (.send (.var "names") "index" [(.send (.send .nil "%conv" [(.str "%class"), (.var "x")]) "to_s" [])]) "NilClass"))

/-- `def radix_label(x)` -/
def «radix_label» : MethodDef where
  name := "radix_label"
  params := ["x"]
  body := (.rescue (.seq (.ite (.call "__sr_known" [(.var "x"), (.arr [(.str "Array"), (.str "Hash"), (.str "String"), (.str "Symbol"), (.str "Float"), (.str "Rational"), (.str "Range"), (.str "NilClass"), (.str "TrueClass"), (.str "FalseClass"), (.str "Proc"), (.str "MatchData"), (.str "Complex"), (.str "StandardError"), (.str "Enumerator"), (.str "Set")])]) (.call "__sr_miscounted" [(.str "wrong number of arguments (given 1, expected 0)")]) .nil) (.send (.var "x") "to_s" [(.int 16)])) [{ classes := ["ArgumentError"], var := none }] [(.str "?")])

/-- `tests/programs/radix_label.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__sr_miscounted»,
  .defn «__sr_known»,
  .defn «radix_label»,
  .expr (.pOut [(.call "radix_label" [(.int 255)]), (.call "radix_label" [.nil]), (.call "radix_label" [(.sym "up")])])]

end SpinelSem.FromRuby.RadixLabel

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RadixLabel.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `def __sr_miscounted(message)` を翻訳した Lean のコード（引数はローカル変数 `message`）。 -/
def «__sr_miscounted» (call : Callee) : RubyM Value := do
  raiseCM "ArgumentError" (← var "message")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_miscounted_eq» (call : Callee) : denote call RadixLabel.«__sr_miscounted».body = «__sr_miscounted» call := by
  simp only [RadixLabel.«__sr_miscounted», «__sr_miscounted», denote_unfold] <;> rfl

/-- `def __sr_known(x, names)` を翻訳した Lean のコード（引数はローカル変数 `x`, `names`）。 -/
def «__sr_known» (call : Callee) : RubyM Value := do
  notM (← isAM "NilClass" (← dispatch call (← var "names") "index" [← dispatch call (← dispatch call .nil "%conv" [← strLit "%class", ← var "x"]) "to_s" []]))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_known_eq» (call : Callee) : denote call RadixLabel.«__sr_known».body = «__sr_known» call := by
  simp only [RadixLabel.«__sr_known», «__sr_known», denote_unfold] <;> rfl

/-- `def radix_label(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «radix_label» (call : Callee) : RubyM Value := do
  rescueM (do
    let _ ← if (← call "__sr_known" [← var "x", ← arrLit [← strLit "Array", ← strLit "Hash", ← strLit "String", ← strLit "Symbol", ← strLit "Float", ← strLit "Rational", ← strLit "Range", ← strLit "NilClass", ← strLit "TrueClass", ← strLit "FalseClass", ← strLit "Proc", ← strLit "MatchData", ← strLit "Complex", ← strLit "StandardError", ← strLit "Enumerator", ← strLit "Set"]]).truthy then (do
        call "__sr_miscounted" [← strLit "wrong number of arguments (given 1, expected 0)"]
      ) else (do
        pure .nil
      )
    dispatch call (← var "x") "to_s" [← lit 16]
  ) [{ classes := ["ArgumentError"], var := none }] [
    (do
      strLit "?"
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «radix_label_eq» (call : Callee) : denote call RadixLabel.«radix_label».body = «radix_label» call := by
  simp only [RadixLabel.«radix_label», «radix_label», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RadixLabel.Code
