-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/argument_errors.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArgumentErrors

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

/-- `def letters_in(text, set)` -/
def «letters_in» : MethodDef where
  name := "letters_in"
  params := ["text", "set"]
  body := (.rescue (.send (.var "text") "count" [(.var "set")]) [{ classes := ["TypeError"], var := none }] [(.int 0)])

/-- `def report()` -/
def «report» : MethodDef where
  name := "report"
  params := []
  body := (.rescue (.puts [(.yield [])]) [{ classes := ["ArgumentError", "TypeError"], var := some (.var "e") }] [(.puts [(.interp [(.send .nil "%conv" [(.str "%class"), (.var "e")]), (.str ": "), (.send (.var "e") "message" [])])])])

/-- `tests/programs/argument_errors.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__sr_miscounted»,
  .defn «__sr_known»,
  .defn «letters_in»,
  .defn «report»,
  .expr (.pOut [(.call "letters_in" [(.str "banana"), (.str "an")])]),
  .expr (.pOut [(.call "letters_in" [(.str "banana"), (.int 3)])]),
  .expr (.pOut [(.call "letters_in" [(.str "banana"), .nil])]),
  .expr (.callBlock "report" [] [] [] (.send (.str "banana") "strip" [(.int 1)])),
  .expr (.callBlock "report" [] [] [] (.send (.str "banana") "rindex" [.nil])),
  .expr (.callBlock "report" [] [] [] (.send (.arr [(.int 3), (.int 1)]) "first" [(.sym "a")])),
  .expr (.callBlock "report" [] [] [] (.seq (.ite (.call "__sr_known" [(.hash [.nil, (.sym "a"), (.int 1)]), (.arr [(.str "Array"), (.str "Hash")])]) (.call "__sr_miscounted" [(.str "wrong number of arguments (given 0, expected 1..2)")]) .nil) (.send (.hash [.nil, (.sym "a"), (.int 1)]) "fetch" []))),
  .expr (.callBlock "report" [] [] [] (.send (.int 12) "gcd" [(.float 25 (-1))])),
  .expr (.callBlock "report" [] [] [] (.send (.new "Rational" [(.int 7), (.int 3)]) "round" [.nil])),
  .expr (.callBlock "report" [] [] [] (.sendBlock (.arr [(.int 1)]) "cycle" [(.str "x")] ["v"] ["v"] (.var "v"))),
  .expr (.callBlock "report" [] [] [] (.send (.str "banana") "tr" [(.str "c-a"), (.str "x")])),
  .expr (.pOut [(.send (.send .nil "%exc_new" [(.str "RuntimeError"), (.str "")]) "detailed_message" []), (.send (.send .nil "%exc_new" [(.str "StandardError"), (.str "")]) "detailed_message" [])])]

end SpinelSem.FromRuby.ArgumentErrors

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArgumentErrors.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `def __sr_miscounted(message)` を翻訳した Lean のコード（引数はローカル変数 `message`）。 -/
def «__sr_miscounted» (call : Callee) : RubyM Value := do
  raiseCM "ArgumentError" (← var "message")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_miscounted_eq» (call : Callee) : denote call ArgumentErrors.«__sr_miscounted».body = «__sr_miscounted» call := by
  simp only [ArgumentErrors.«__sr_miscounted», «__sr_miscounted», denote_unfold] <;> rfl

/-- `def __sr_known(x, names)` を翻訳した Lean のコード（引数はローカル変数 `x`, `names`）。 -/
def «__sr_known» (call : Callee) : RubyM Value := do
  notM (← isAM "NilClass" (← dispatch call (← var "names") "index" [← dispatch call (← dispatch call .nil "%conv" [← strLit "%class", ← var "x"]) "to_s" []]))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_known_eq» (call : Callee) : denote call ArgumentErrors.«__sr_known».body = «__sr_known» call := by
  simp only [ArgumentErrors.«__sr_known», «__sr_known», denote_unfold] <;> rfl

/-- `def letters_in(text, set)` を翻訳した Lean のコード（引数はローカル変数 `text`, `set`）。 -/
def «letters_in» (call : Callee) : RubyM Value := do
  rescueM (do
    dispatch call (← var "text") "count" [← var "set"]
  ) [{ classes := ["TypeError"], var := none }] [
    (do
      lit 0
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «letters_in_eq» (call : Callee) : denote call ArgumentErrors.«letters_in».body = «letters_in» call := by
  simp only [ArgumentErrors.«letters_in», «letters_in», denote_unfold] <;> rfl

/-- `def report()` を翻訳した Lean のコード（引数はローカル変数 ）。 -/
def «report» (call : Callee) : RubyM Value := do
  rescueM (do
    puts [← yieldM []]
  ) [{ classes := ["ArgumentError", "TypeError"], var := some (.var "e") }] [
    (do
      puts [← interp [← dispatch call .nil "%conv" [← strLit "%class", ← var "e"], ← strLit ": ", ← dispatch call (← var "e") "message" []]]
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «report_eq» (call : Callee) : denote call ArgumentErrors.«report».body = «report» call := by
  simp only [ArgumentErrors.«report», «report», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ArgumentErrors.Code
