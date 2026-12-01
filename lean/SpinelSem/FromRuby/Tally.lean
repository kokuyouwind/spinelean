-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/tally.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.Tally

open SpinelSem

/-- `def tally(xs)` -/
def «tally» : MethodDef where
  name := "tally"
  params := ["xs"]
  body := (.seq (.assign "counts" (.hash [(.int 0)])) (.seq (.sendBlock (.var "xs") "each" [] ["x"] ["x"] (.send (.var "counts") "[]=" [(.var "x"), (.binop .add (.send (.var "counts") "[]" [(.var "x")]) (.int 1))])) (.var "counts")))

/-- `def total(h)` -/
def «total» : MethodDef where
  name := "total"
  params := ["h"]
  body := (.seq (.assign "sum" (.int 0)) (.seq (.sendBlock (.var "h") "each" [] ["k", "v"] ["k", "v"] (.assign "sum" (.binop .add (.var "sum") (.var "v")))) (.var "sum")))

/-- `def count_of(h, k, d)` -/
def «count_of» : MethodDef where
  name := "count_of"
  params := ["h", "k", "d"]
  body := (.ite (.send (.var "h") "key?" [(.var "k")]) (.send (.var "h") "[]" [(.var "k")]) (.var "d"))

/-- `tests/programs/tally.rb` のプログラム全体。 -/
def program : Program := [
  .defn «tally»,
  .defn «total»,
  .defn «count_of»,
  .expr (.assign "t" (.call "tally" [(.arr [(.int 3), (.int 1), (.int 3), (.int 2), (.int 3), (.int 1)])])),
  .expr (.puts [(.send (.var "t") "size" [])]),
  .expr (.puts [(.send (.var "t") "[]" [(.int 3)])]),
  .expr (.puts [(.send (.var "t") "[]" [(.int 1)])]),
  .expr (.puts [(.send (.var "t") "[]" [(.int 7)])]),
  .expr (.puts [(.call "total" [(.var "t")])]),
  .expr (.puts [(.call "count_of" [(.var "t"), (.int 2), (.int (-1))])]),
  .expr (.puts [(.call "count_of" [(.var "t"), (.int 9), (.int (-1))])]),
  .expr (.puts [(.send (.send (.var "t") "keys" []) "[]" [(.int 0)])]),
  .expr (.puts [(.send (.var "t") "fetch" [(.int 4)])])]

end SpinelSem.FromRuby.Tally

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.Tally.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def tally(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «tally» (call : Callee) : RubyM Value := do
  let _ ← assign "counts" (← hashLit [← lit 0])
  let _ ← sendBlock call (← var "xs") "each" [] (blockM ["x"] ["x"] (do
    dispatch call (← var "counts") "[]=" [← var "x", ← binop .add (← dispatch call (← var "counts") "[]" [← var "x"]) (← lit 1)]
  ))
  var "counts"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «tally_eq» (call : Callee) : denote call Tally.«tally».body = «tally» call := by
  simp only [Tally.«tally», «tally», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def total(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «total» (call : Callee) : RubyM Value := do
  let _ ← assign "sum" (← lit 0)
  let _ ← sendBlock call (← var "h") "each" [] (blockM ["k", "v"] ["k", "v"] (do
    assign "sum" (← binop .add (← var "sum") (← var "v"))
  ))
  var "sum"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «total_eq» (call : Callee) : denote call Tally.«total».body = «total» call := by
  simp only [Tally.«total», «total», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def count_of(h, k, d)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `d`）。 -/
def «count_of» (call : Callee) : RubyM Value := do
  if (← dispatch call (← var "h") "key?" [← var "k"]).truthy then
    dispatch call (← var "h") "[]" [← var "k"]
  else
    var "d"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «count_of_eq» (call : Callee) : denote call Tally.«count_of».body = «count_of» call := by
  simp only [Tally.«count_of», «count_of», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.Tally.Code
