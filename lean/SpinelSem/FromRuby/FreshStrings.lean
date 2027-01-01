-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/fresh_strings.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.FreshStrings

open SpinelSem

/-- `class Cookie` の `def initialize()` -/
def Cookie.«initialize» : MethodDef where
  name := "initialize"
  params := []
  body := (.ivarSet "@lines" (.arr []))

/-- `class Cookie` の `def add(name, value)` -/
def Cookie.«add» : MethodDef where
  name := "add"
  params := ["name", "value"]
  body := (.seq (.assign "line" (.send (.binop .add (.binop .add (.var "name") (.str "=")) (.var "value")) "%str_new" [])) (.seq (.send (.var "line") "<<" [(.str "; HttpOnly")]) (.send (.ivar "@lines") "push" [(.var "line")])))

/-- `class Cookie` -/
def «Cookie» : ClassDef where
  name := "Cookie"
  members := [.reader "lines", .defn Cookie.«initialize», .defn Cookie.«add»]

/-- `def each_opt()` -/
def «each_opt» : MethodDef where
  name := "each_opt"
  params := []
  body := (.yield [(.send (.binop .add (.str "a") (.str "")) "%str_new" [])])

/-- `tests/programs/fresh_strings.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Cookie»,
  .defn «each_opt»,
  .expr (.assign "c" (.new "Cookie" [])),
  .expr (.send (.var "c") "add" [(.send .nil "%conv" [(.str "%str_lit"), (.str "sid")]), (.send .nil "%conv" [(.str "%str_lit"), (.str "42")])]),
  .expr (.send (.var "c") "add" [(.send .nil "%conv" [(.str "%str_lit"), (.str "theme")]), (.send .nil "%conv" [(.str "%str_lit"), (.str "dark")])]),
  .expr (.sendBlock (.send (.var "c") "lines" []) "each" [] ["l"] ["l"] (.puts [(.var "l")])),
  .expr (.assign "n" (.int 3)),
  .expr (.assign "s" (.send (.interp [(.str "n"), (.var "n")]) "%str_new" [])),
  .expr (.assign "t" (.var "s")),
  .expr (.send (.var "t") "<<" [(.str "!")]),
  .expr (.puts [(.var "s")]),
  .expr (.assign "h" (.hash [.nil])),
  .expr (.callBlock "each_opt" [] ["v"] ["v"] (.send (.var "h") "[]=" [(.sym "name"), (.var "v")])),
  .expr (.send (.send (.var "h") "[]" [(.sym "name")]) "<<" [(.send .nil "%conv" [(.str "%str_lit"), (.str "x")])]),
  .expr (.pOut [(.var "h")]),
  .expr (.assign "k" (.send (.binop .add (.str "k") (.str "1")) "%str_new" [])),
  .expr (.assign "counts" (.hash [.nil])),
  .expr (.send (.var "counts") "[]=" [(.var "k"), (.int 1)]),
  .expr (.send (.var "k") "<<" [(.str "2")]),
  .expr (.send (.var "counts") "[]=" [(.var "k"), (.int 2)]),
  .expr (.pOut [(.var "counts")]),
  .expr (.pOut [(.send (.var "counts") "key?" [(.str "k12")])]),
  .expr (.assign "u" (.send (.str "ab") "%str_new" [])),
  .expr (.assign "w" (.ite (.isA (.var "u") "Symbol") (.send .nil "%conv" [(.str "%str_lit"), (.send (.var "u") "to_s" [])]) (.ite (.orOp (.orOp (.orOp (.orOp (.orOp (.isA (.var "u") "Integer") (.isA (.var "u") "Float")) (.isA (.var "u") "Array")) (.isA (.var "u") "Hash")) (.isA (.var "u") "Rational")) (.isA (.var "u") "Complex")) (.send (.send (.var "u") "to_s" []) "%str_new" []) (.send (.var "u") "to_s" [])))),
  .expr (.send (.var "w") "<<" [(.str "c")]),
  .expr (.pOut [(.var "u")]),
  .expr (.assign "x" (.send (.binop .add (.str "hello") (.str "")) "%str_new" [])),
  .expr (.send (.var "x") "insert" [(.int 0), (.str "[")]),
  .expr (.send (.var "x") "insert" [(.int (-1)), (.str "]")]),
  .expr (.send (.var "x") "insert" [(.int 3), (.str "-")]),
  .expr (.send (.var "x") "insert" [(.int (-3)), (.str "_")]),
  .expr (.puts [(.var "x")]),
  .expr (.assign "y" (.send (.binop .mul (.str "Abc") (.int 2)) "%str_new" [])),
  .expr (.pOut [(.send (.var "y") "upcase!" [])]),
  .expr (.pOut [(.send (.var "y") "upcase!" [])]),
  .expr (.pOut [(.send (.var "y") "downcase!" [])]),
  .expr (.puts [(.var "y")]),
  .expr (.assign "w" (.send (.binop .add (.str "ab") (.str "c")) "%str_new" [])),
  .expr (.assign "r" (.sendBlock (.var "w") "each_char" [] ["ch"] ["ch"] (.seq (.ite (.isA (.var "ch") "String") (.assign "ch" (.send (.var "ch") "%str_new" [])) .nil) (.seq (.ite (.binop .lt (.send (.var "w") "size" []) (.int 5)) (.send (.var "w") "<<" [(.send (.var "ch") "%fresh" [(.str "upcase")])]) .nil) (.puts [(.var "ch")]))))),
  .expr (.send (.var "r") "<<" [(.str "!")]),
  .expr (.puts [(.var "w")])]

end SpinelSem.FromRuby.FreshStrings

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.FreshStrings.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Cookie` の `def initialize()` を翻訳した Lean のコード。 -/
def Cookie.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@lines" (← arrLit [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Cookie.«initialize_eq» (call : Callee) : denote call FreshStrings.Cookie.«initialize».body = Cookie.«initialize» call := by
  simp only [FreshStrings.Cookie.«initialize», Cookie.«initialize», denote_unfold] <;> rfl

/-- `class Cookie` の `def add(name, value)` を翻訳した Lean のコード。 -/
def Cookie.«add» (call : Callee) : RubyM Value := do
  let _ ← assign "line" (← dispatch call (← binop .add (← binop .add (← var "name") (← strLit "=")) (← var "value")) "%str_new" [])
  let _ ← dispatch call (← var "line") "<<" [← strLit "; HttpOnly"]
  dispatch call (← ivar "@lines") "push" [← var "line"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Cookie.«add_eq» (call : Callee) : denote call FreshStrings.Cookie.«add».body = Cookie.«add» call := by
  simp only [FreshStrings.Cookie.«add», Cookie.«add», denote_unfold] <;> rfl

/-- `def each_opt()` を翻訳した Lean のコード（引数はローカル変数 ）。 -/
def «each_opt» (call : Callee) : RubyM Value := do
  yieldM [← dispatch call (← binop .add (← strLit "a") (← strLit "")) "%str_new" []]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «each_opt_eq» (call : Callee) : denote call FreshStrings.«each_opt».body = «each_opt» call := by
  simp only [FreshStrings.«each_opt», «each_opt», denote_unfold] <;> rfl

end SpinelSem.FromRuby.FreshStrings.Code
