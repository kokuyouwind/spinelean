-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/mutable_string.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.MutableString

open SpinelSem

/-- `def grow(v)` -/
def «grow» : MethodDef where
  name := "grow"
  params := ["v"]
  body := (.send (.var "v") "<<" [(.str "x")])

/-- `def wrap(s)` -/
def «wrap» : MethodDef where
  name := "wrap"
  params := ["s"]
  body := (.seq (.assign "out" (.send (.str "<") "%str_new" [])) (.seq (.send (.send (.var "out") "<<" [(.var "s")]) "<<" [(.str ">")]) (.var "out")))

/-- `def render(items)` -/
def «render» : MethodDef where
  name := "render"
  params := ["items"]
  body := (.seq (.assign "io" (.send (.str "") "%str_new" [])) (.seq (.send (.var "io") "<<" [(.str "<ul>")]) (.seq (.sendBlock (.var "items") "each" [] ["item"] ["item"] (.send (.send (.send (.var "io") "<<" [(.str "<li>")]) "<<" [(.var "item")]) "<<" [(.str "</li>")])) (.seq (.send (.var "io") "<<" [(.str "</ul>")]) (.var "io")))))

/-- `def letters(n)` -/
def «letters» : MethodDef where
  name := "letters"
  params := ["n"]
  body := (.seq (.assign "s" (.send (.str "") "%str_new" [])) (.seq (.assign "i" (.int 0)) (.seq (.whileLoop (.binop .lt (.var "i") (.var "n")) (.seq (.send (.var "s") "<<" [(.binop .add (.int 97) (.var "i"))]) (.assign "i" (.binop .add (.var "i") (.int 1))))) (.var "s"))))

/-- `def twice(s)` -/
def «twice» : MethodDef where
  name := "twice"
  params := ["s"]
  body := (.binop .mul (.var "s") (.int 2))

/-- `def same_ab?(s)` -/
def «same_ab?» : MethodDef where
  name := "same_ab?"
  params := ["s"]
  body := (.binop .eq (.str "ab") (.var "s"))

/-- `tests/programs/mutable_string.rb` のプログラム全体。 -/
def program : Program := [
  .defn «grow»,
  .defn «wrap»,
  .defn «render»,
  .defn «letters»,
  .defn «twice»,
  .defn «same_ab?»,
  .expr (.assign "s" (.send (.str "") "%str_new" [])),
  .expr (.sendBlock (.int 3) "times" [] ["i"] ["i"] (.send (.var "s") "<<" [(.send (.var "i") "%fresh" [(.str "to_s")])])),
  .expr (.call "grow" [(.var "s")]),
  .expr (.pOut [(.var "s")]),
  .expr (.assign "t" (.var "s")),
  .expr (.send (.var "t") "<<" [(.str "!")]),
  .expr (.puts [(.var "s")]),
  .expr (.puts [(.send (.var "s") "length" [])]),
  .expr (.puts [(.send (.var "s") "size" [])]),
  .expr (.puts [(.binop .eq (.var "s") (.str "012x!"))]),
  .expr (.puts [(.binop .ne (.var "s") (.str "012x"))]),
  .expr (.assign "d" (.send (.var "s") "dup" [])),
  .expr (.send (.var "d") "<<" [(.str "?")]),
  .expr (.puts [(.var "s")]),
  .expr (.puts [(.var "d")]),
  .expr (.puts [(.binop .eq (.var "s") (.var "d"))]),
  .expr (.puts [(.call "wrap" [(.send .nil "%conv" [(.str "%str_lit"), (.str "a")])])]),
  .expr (.puts [(.call "render" [(.arr [(.send .nil "%conv" [(.str "%str_lit"), (.str "a")]), (.send .nil "%conv" [(.str "%str_lit"), (.str "b")])])])]),
  .expr (.puts [(.call "letters" [(.int 5)])]),
  .expr (.assign "n" (.send (.str "n") "%str_new" [])),
  .expr (.assign "arr" (.arr [(.var "n")])),
  .expr (.send (.var "n") "concat" [(.str "o"), (.str "p")]),
  .expr (.pOut [(.var "arr")]),
  .expr (.send (.var "n") "prepend" [(.str ">"), (.str "-")]),
  .expr (.puts [(.var "n")]),
  .expr (.send (.var "n") "replace" [(.str "new")]),
  .expr (.puts [(.interp [(.var "n"), (.str "!")])]),
  .expr (.puts [(.binop .add (.var "n") (.str "?"))]),
  .expr (.puts [(.binop .eq (.str "new") (.var "n"))]),
  .expr (.puts [(.binop .ne (.str "old") (.var "n"))]),
  .expr (.puts [(.binop .add (.binop .add (.str "<") (.var "n")) (.str ">"))]),
  .expr (.puts [(.binop .mul (.var "n") (.int 2))]),
  .expr (.puts [(.call "twice" [(.var "n")])]),
  .expr (.puts [(.call "same_ab?" [(.var "n")])]),
  .expr (.puts [(.call "same_ab?" [(.send (.str "ab") "%str_new" [])])]),
  .expr (.send (.var "n") "clear" []),
  .expr (.pOut [(.send (.var "n") "empty?" [])]),
  .expr (.pOut [(.arr [(.var "s"), (.var "n"), (.send .nil "%conv" [(.str "%str_lit"), (.str "lit")])])]),
  .expr (.assign "u" (.send (.interp [(.str "u"), (.binop .add (.int 1) (.int 1))]) "%str_new" [])),
  .expr (.send (.var "u") "<<" [(.str "v")]),
  .expr (.puts [(.var "u")]),
  .expr (.puts [(.send (.arr [(.var "s"), (.send .nil "%conv" [(.str "%str_lit"), (.str "y")]), (.var "u")]) "join" [(.str ",")])])]

end SpinelSem.FromRuby.MutableString

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.MutableString.Code

open SpinelSem

/-- `def grow(v)` を翻訳した Lean のコード（引数はローカル変数 `v`）。 -/
def «grow» (call : Callee) : RubyM Value := do
  dispatch call (← var "v") "<<" [← strLit "x"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «grow_eq» (call : Callee) : denote call MutableString.«grow».body = «grow» call := by
  simp only [MutableString.«grow», «grow», denote_unfold] <;> rfl

/-- `def wrap(s)` を翻訳した Lean のコード（引数はローカル変数 `s`）。 -/
def «wrap» (call : Callee) : RubyM Value := do
  let _ ← assign "out" (← dispatch call (← strLit "<") "%str_new" [])
  let _ ← dispatch call (← dispatch call (← var "out") "<<" [← var "s"]) "<<" [← strLit ">"]
  var "out"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «wrap_eq» (call : Callee) : denote call MutableString.«wrap».body = «wrap» call := by
  simp only [MutableString.«wrap», «wrap», denote_unfold] <;> rfl

/-- `def render(items)` を翻訳した Lean のコード（引数はローカル変数 `items`）。 -/
def «render» (call : Callee) : RubyM Value := do
  let _ ← assign "io" (← dispatch call (← strLit "") "%str_new" [])
  let _ ← dispatch call (← var "io") "<<" [← strLit "<ul>"]
  let _ ← sendBlock call (← var "items") "each" [] (blockM ["item"] ["item"] (do
    dispatch call (← dispatch call (← dispatch call (← var "io") "<<" [← strLit "<li>"]) "<<" [← var "item"]) "<<" [← strLit "</li>"]
  ))
  let _ ← dispatch call (← var "io") "<<" [← strLit "</ul>"]
  var "io"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «render_eq» (call : Callee) : denote call MutableString.«render».body = «render» call := by
  simp only [MutableString.«render», «render», denote_unfold] <;> rfl

/-- `def letters(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «letters» (call : Callee) : RubyM Value := do
  let _ ← assign "s" (← dispatch call (← strLit "") "%str_new" [])
  let _ ← assign "i" (← lit 0)
  let _ ← whileM (do binop .lt (← var "i") (← var "n")) (do
    let _ ← dispatch call (← var "s") "<<" [← binop .add (← lit 97) (← var "i")]
    assign "i" (← binop .add (← var "i") (← lit 1))
  )
  var "s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «letters_eq» (call : Callee) : denote call MutableString.«letters».body = «letters» call := by
  simp only [MutableString.«letters», «letters», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `def twice(s)` を翻訳した Lean のコード（引数はローカル変数 `s`）。 -/
def «twice» (call : Callee) : RubyM Value := do
  binop .mul (← var "s") (← lit 2)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «twice_eq» (call : Callee) : denote call MutableString.«twice».body = «twice» call := by
  simp only [MutableString.«twice», «twice», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `def same_ab?(s)` を翻訳した Lean のコード（引数はローカル変数 `s`）。 -/
def «same_ab?» (call : Callee) : RubyM Value := do
  binop .eq (← strLit "ab") (← var "s")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «same_ab?_eq» (call : Callee) : denote call MutableString.«same_ab?».body = «same_ab?» call := by
  simp only [MutableString.«same_ab?», «same_ab?», denote_unfold] <;> rfl

end SpinelSem.FromRuby.MutableString.Code
