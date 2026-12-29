-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/greeting_name.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.GreetingName

open SpinelSem

/-- `class Name` の `def initialize(text)` -/
def Name.«initialize» : MethodDef where
  name := "initialize"
  params := ["text"]
  body := (.ivarSet "@text" (.var "text"))

/-- `class Name` の `def to_str()` -/
def Name.«to_str» : MethodDef where
  name := "to_str"
  params := []
  body := (.ivar "@text")

/-- `class Name` の `def method_missing(name, *args, *args)` -/
def Name.«method_missing» : MethodDef where
  name := "method_missing"
  params := ["name"]
  body := (.ite (.call "%im" [(.sym "send"), (.sym "=="), (.var "name"), (.sym "shout")]) (.call "%im" [(.sym "send"), (.sym "+"), (.ivar "@text"), (.str "!")]) (.call "%im" [(.sym "absent"), .self, (.var "name")]))
  rest := some "args"

/-- `class Name` -/
def «Name» : ClassDef where
  name := "Name"
  members := [.defn Name.«initialize», .defn Name.«to_str», .defn Name.«method_missing», .reader "%implicit"]

/-- `class Blank` -/
def «Blank» : ClassDef where
  name := "Blank"
  members := []

/-- `def greet(who)` -/
def «greet» : MethodDef where
  name := "greet"
  params := ["who"]
  body := (.call "%im" [(.sym "send"), (.sym "+"), (.str "Hello, "), (.var "who")])

/-- `tests/programs/greeting_name.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Name»,
  .classDef «Blank»,
  .defn «greet»,
  .expr (.call "%im" [(.sym "puts"), (.call "greet" [(.str "Ruby")])]),
  .expr (.call "%im" [(.sym "puts"), (.call "greet" [(.new "Name" [(.str "Spinel")])])]),
  .expr (.call "%im" [(.sym "puts"), (.call "greet" [(.call "%im" [(.sym "send"), (.sym "shout"), (.new "Name" [(.str "Lean")])])])]),
  .expr (.rescue (.call "greet" [(.new "Blank" [])]) [{ classes := ["TypeError"], var := some (.var "e") }] [(.call "%im" [(.sym "puts"), (.send (.var "e") "message" [])])])]

end SpinelSem.FromRuby.GreetingName

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.GreetingName.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Name` の `def initialize(text)` を翻訳した Lean のコード。 -/
def Name.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@text" (← var "text")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Name.«initialize_eq» (call : Callee) : denote call GreetingName.Name.«initialize».body = Name.«initialize» call := by
  simp only [GreetingName.Name.«initialize», Name.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Name` の `def to_str()` を翻訳した Lean のコード。 -/
def Name.«to_str» (call : Callee) : RubyM Value := do
  ivar "@text"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Name.«to_str_eq» (call : Callee) : denote call GreetingName.Name.«to_str».body = Name.«to_str» call := by
  simp only [GreetingName.Name.«to_str», Name.«to_str», denote_unfold] <;> rfl

/-- `class Name` の `def method_missing(name, *args, *args)` を翻訳した Lean のコード。 -/
def Name.«method_missing» (call : Callee) : RubyM Value := do
  if (← call "%im" [← symLit "send", ← symLit "==", ← var "name", ← symLit "shout"]).truthy then
    call "%im" [← symLit "send", ← symLit "+", ← ivar "@text", ← strLit "!"]
  else
    call "%im" [← symLit "absent", ← selfVal, ← var "name"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Name.«method_missing_eq» (call : Callee) : denote call GreetingName.Name.«method_missing».body = Name.«method_missing» call := by
  simp only [GreetingName.Name.«method_missing», Name.«method_missing», denote_unfold] <;> rfl

/-- `def greet(who)` を翻訳した Lean のコード（引数はローカル変数 `who`）。 -/
def «greet» (call : Callee) : RubyM Value := do
  call "%im" [← symLit "send", ← symLit "+", ← strLit "Hello, ", ← var "who"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «greet_eq» (call : Callee) : denote call GreetingName.«greet».body = «greet» call := by
  simp only [GreetingName.«greet», «greet», denote_unfold] <;> rfl

end SpinelSem.FromRuby.GreetingName.Code
