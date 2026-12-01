-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/word_tools.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.WordTools

open SpinelSem

/-- `def palindrome?(s)` -/
def «palindrome?» : MethodDef where
  name := "palindrome?"
  params := ["s"]
  body := (.seq (.assign "t" (.send (.var "s") "downcase" [])) (.binop .eq (.var "t") (.send (.var "t") "reverse" [])))

/-- `def parity(n)` -/
def «parity» : MethodDef where
  name := "parity"
  params := ["n"]
  body := (.ite (.send (.var "n") "even?" []) (.str "even") (.str "odd"))

/-- `def count_words(text)` -/
def «count_words» : MethodDef where
  name := "count_words"
  params := ["text"]
  body := (.send (.send (.var "text") "split" []) "length" [])

/-- `def acronym(text)` -/
def «acronym» : MethodDef where
  name := "acronym"
  params := ["text"]
  body := (.seq (.assign "out" (.str "")) (.seq (.sendBlock (.send (.var "text") "split" []) "each" [] ["w"] ["w"] (.assign "out" (.binop .add (.var "out") (.send (.send (.var "w") "[]" [(.int 0)]) "upcase" [])))) (.var "out")))

/-- `def evens(xs)` -/
def «evens» : MethodDef where
  name := "evens"
  params := ["xs"]
  body := (.seq (.assign "out" (.arr [])) (.seq (.sendBlock (.var "xs") "each" [] ["x"] ["x"] (.ite (.send (.var "x") "even?" []) (.send (.var "out") "<<" [(.var "x")]) .nil)) (.var "out")))

/-- `tests/programs/word_tools.rb` のプログラム全体。 -/
def program : Program := [
  .defn «palindrome?»,
  .defn «parity»,
  .defn «count_words»,
  .defn «acronym»,
  .defn «evens»,
  .expr (.puts [(.call "palindrome?" [(.str "Racecar")])]),
  .expr (.puts [(.call "palindrome?" [(.str "hello")])]),
  .expr (.puts [(.call "parity" [(.int 10)])]),
  .expr (.puts [(.call "parity" [(.int (-3))])]),
  .expr (.puts [(.call "count_words" [(.str "the quick  brown fox")])]),
  .expr (.puts [(.call "acronym" [(.str "portable network graphics")])]),
  .expr (.pOut [(.call "evens" [(.arr [(.int 3), (.int 8), (.int 5), (.int 2), (.int 6)])])]),
  .expr (.assign "words" (.send (.str "b a c") "split" [(.str " ")])),
  .expr (.send (.var "words") "<<" [(.str "d")]),
  .expr (.puts [(.send (.send (.var "words") "reverse" []) "join" [(.str ",")])]),
  .expr (.puts [(.send (.var "words") "include?" [(.str "c")])]),
  .expr (.puts [(.binop .mul (.str "-") (.int 5))])]

end SpinelSem.FromRuby.WordTools

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.WordTools.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def palindrome?(s)` を翻訳した Lean のコード（引数はローカル変数 `s`）。 -/
def «palindrome?» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← dispatch call (← var "s") "downcase" [])
  binop .eq (← var "t") (← dispatch call (← var "t") "reverse" [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «palindrome?_eq» (call : Callee) : denote call WordTools.«palindrome?».body = «palindrome?» call := by
  simp only [WordTools.«palindrome?», «palindrome?», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def parity(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «parity» (call : Callee) : RubyM Value := do
  if (← dispatch call (← var "n") "even?" []).truthy then
    strLit "even"
  else
    strLit "odd"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «parity_eq» (call : Callee) : denote call WordTools.«parity».body = «parity» call := by
  simp only [WordTools.«parity», «parity», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def count_words(text)` を翻訳した Lean のコード（引数はローカル変数 `text`）。 -/
def «count_words» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← var "text") "split" []) "length" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «count_words_eq» (call : Callee) : denote call WordTools.«count_words».body = «count_words» call := by
  simp only [WordTools.«count_words», «count_words», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def acronym(text)` を翻訳した Lean のコード（引数はローカル変数 `text`）。 -/
def «acronym» (call : Callee) : RubyM Value := do
  let _ ← assign "out" (← strLit "")
  let _ ← sendBlock call (← dispatch call (← var "text") "split" []) "each" [] (blockM ["w"] ["w"] (do
    assign "out" (← binop .add (← var "out") (← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "upcase" []))
  ))
  var "out"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «acronym_eq» (call : Callee) : denote call WordTools.«acronym».body = «acronym» call := by
  simp only [WordTools.«acronym», «acronym», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def evens(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «evens» (call : Callee) : RubyM Value := do
  let _ ← assign "out" (← arrLit [])
  let _ ← sendBlock call (← var "xs") "each" [] (blockM ["x"] ["x"] (do
    if (← dispatch call (← var "x") "even?" []).truthy then
      dispatch call (← var "out") "<<" [← var "x"]
    else
      pure .nil
  ))
  var "out"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «evens_eq» (call : Callee) : denote call WordTools.«evens».body = «evens» call := by
  simp only [WordTools.«evens», «evens», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.WordTools.Code
