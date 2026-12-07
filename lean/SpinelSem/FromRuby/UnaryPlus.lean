-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/unary_plus.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.UnaryPlus

open SpinelSem

/-- `def mag(x)` -/
def «mag» : MethodDef where
  name := "mag"
  params := ["x"]
  body := (.ite (.binop .lt (.var "x") (.int 0)) (.neg (.var "x")) (.send (.var "x") "+@" []))

/-- `def flip(n)` -/
def «flip» : MethodDef where
  name := "flip"
  params := ["n"]
  body := (.send (.var "n") "~" [])

/-- `def tag(s)` -/
def «tag» : MethodDef where
  name := "tag"
  params := ["s"]
  body := (.binop .add (.binop .add (.send (.str "<") "%str_new" []) (.var "s")) (.str ">"))

/-- `tests/programs/unary_plus.rb` のプログラム全体。 -/
def program : Program := [
  .defn «mag»,
  .defn «flip»,
  .defn «tag»,
  .expr (.assign "buf" (.send (.str "") "%str_new" [])),
  .expr (.assign "buf" (.send (.binop .add (.var "buf") (.str "ab")) "%str_new" [])),
  .expr (.puts [(.var "buf")]),
  .expr (.puts [(.send (.str "lit") "%str_new" [])]),
  .expr (.puts [(.send (.interp [(.str "n="), (.call "mag" [(.int (-3))])]) "%str_new" [])]),
  .expr (.pOut [(.call "mag" [(.int (-7))])]),
  .expr (.pOut [(.call "mag" [(.int 7)])]),
  .expr (.pOut [(.float 25 (-1))]),
  .expr (.pOut [(.send (.neg (.float 15 (-1))) "+@" [])]),
  .expr (.pOut [(.call "flip" [(.int 0)])]),
  .expr (.pOut [(.call "flip" [(.int 5)])]),
  .expr (.pOut [(.call "flip" [(.int (-6))])]),
  .expr (.pOut [(.call "flip" [(.call "flip" [(.int 42)])])]),
  .expr (.pOut [(.send (.int (-1)) "~" [])]),
  .expr (.puts [(.call "tag" [(.str "x")])]),
  .expr (.pOut [(.send (.binop .add (.int 1) (.int 2)) "+@" [])])]

end SpinelSem.FromRuby.UnaryPlus

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.UnaryPlus.Code

open SpinelSem

/-- `def mag(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «mag» (call : Callee) : RubyM Value := do
  if (← binop .lt (← var "x") (← lit 0)).truthy then
    neg (← var "x")
  else
    dispatch call (← var "x") "+@" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «mag_eq» (call : Callee) : denote call UnaryPlus.«mag».body = «mag» call := by
  simp only [UnaryPlus.«mag», «mag», denote_unfold] <;> rfl

/-- `def flip(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «flip» (call : Callee) : RubyM Value := do
  dispatch call (← var "n") "~" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «flip_eq» (call : Callee) : denote call UnaryPlus.«flip».body = «flip» call := by
  simp only [UnaryPlus.«flip», «flip», denote_unfold] <;> rfl

/-- `def tag(s)` を翻訳した Lean のコード（引数はローカル変数 `s`）。 -/
def «tag» (call : Callee) : RubyM Value := do
  binop .add (← binop .add (← dispatch call (← strLit "<") "%str_new" []) (← var "s")) (← strLit ">")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «tag_eq» (call : Callee) : denote call UnaryPlus.«tag».body = «tag» call := by
  simp only [UnaryPlus.«tag», «tag», denote_unfold] <;> rfl

end SpinelSem.FromRuby.UnaryPlus.Code
