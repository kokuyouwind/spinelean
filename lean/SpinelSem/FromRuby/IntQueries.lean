-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/int_queries.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.IntQueries

open SpinelSem

/-- `def pages(n, per)` -/
def «pages» : MethodDef where
  name := "pages"
  params := ["n", "per"]
  body := (.send (.var "n") "ceildiv" [(.var "per")])

/-- `def sign_of(x)` -/
def «sign_of» : MethodDef where
  name := "sign_of"
  params := ["x"]
  body := (.ite (.send (.var "x") "positive?" []) (.int 1) (.ite (.send (.var "x") "negative?" []) (.int (-1)) (.int 0)))

/-- `def or_default(x, d)` -/
def «or_default» : MethodDef where
  name := "or_default"
  params := ["x", "d"]
  body := (.orOp (.send (.var "x") "nonzero?" []) (.var "d"))

/-- `def div_mod_back(a, b)` -/
def «div_mod_back» : MethodDef where
  name := "div_mod_back"
  params := ["a", "b"]
  body := (.binop .add (.binop .mul (.send (.var "a") "div" [(.var "b")]) (.var "b")) (.send (.var "a") "modulo" [(.var "b")]))

/-- `def trunc_rem(a, b)` -/
def «trunc_rem» : MethodDef where
  name := "trunc_rem"
  params := ["a", "b"]
  body := (.send (.var "a") "remainder" [(.var "b")])

/-- `tests/programs/int_queries.rb` のプログラム全体。 -/
def program : Program := [
  .defn «pages»,
  .defn «sign_of»,
  .defn «or_default»,
  .defn «div_mod_back»,
  .defn «trunc_rem»,
  .expr (.sendBlock (.arr [(.int 7), (.int (-7)), (.int 0)]) "each" [] ["x"] ["x"] (.seq (.pOut [(.send (.var "x") "positive?" [])]) (.seq (.pOut [(.send (.var "x") "negative?" [])]) (.seq (.pOut [(.send (.var "x") "nonzero?" [])]) (.seq (.pOut [(.send (.var "x") "succ" [])]) (.seq (.pOut [(.send (.var "x") "pred" [])]) (.seq (.pOut [(.send (.var "x") "integer?" [])]) (.seq (.pOut [(.send (.var "x") "finite?" [])]) (.seq (.pOut [(.send (.var "x") "infinite?" [])]) (.sendBlock (.arr [(.int 3), (.int (-3))]) "each" [] ["y"] ["y"] (.seq (.pOut [(.send (.var "x") "div" [(.var "y")])]) (.seq (.pOut [(.send (.var "x") "modulo" [(.var "y")])]) (.seq (.pOut [(.send (.var "x") "remainder" [(.var "y")])]) (.pOut [(.send (.var "x") "ceildiv" [(.var "y")])])))))))))))))),
  .expr (.puts [(.call "pages" [(.int 10), (.int 3)])]),
  .expr (.puts [(.call "pages" [(.int 9), (.int 3)])]),
  .expr (.puts [(.call "pages" [(.int 0), (.int 4)])]),
  .expr (.puts [(.call "sign_of" [(.int (-5))])]),
  .expr (.puts [(.call "sign_of" [(.int 0)])]),
  .expr (.puts [(.call "sign_of" [(.int 12)])]),
  .expr (.puts [(.call "or_default" [(.int 0), (.int 9)])]),
  .expr (.puts [(.call "or_default" [(.int 4), (.int 9)])]),
  .expr (.puts [(.call "div_mod_back" [(.int (-17)), (.int 5)])]),
  .expr (.puts [(.call "trunc_rem" [(.int (-17)), (.int 5)])]),
  .expr (.rescue (.send (.int 7) "div" [(.int 0)]) [{ classes := ["ZeroDivisionError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])]),
  .expr (.rescue (.send (.int 7) "remainder" [(.int 0)]) [{ classes := ["ZeroDivisionError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])]),
  .expr (.rescue (.send (.int 7) "ceildiv" [(.str "a")]) [{ classes := ["TypeError"], var := none }] [(.puts [(.str "TypeError")])])]

end SpinelSem.FromRuby.IntQueries

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.IntQueries.Code

open SpinelSem

/-- `def pages(n, per)` を翻訳した Lean のコード（引数はローカル変数 `n`, `per`）。 -/
def «pages» (call : Callee) : RubyM Value := do
  dispatch call (← var "n") "ceildiv" [← var "per"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «pages_eq» (call : Callee) : denote call IntQueries.«pages».body = «pages» call := by
  simp only [IntQueries.«pages», «pages», denote_unfold] <;> rfl

/-- `def sign_of(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «sign_of» (call : Callee) : RubyM Value := do
  if (← dispatch call (← var "x") "positive?" []).truthy then
    lit 1
  else
    if (← dispatch call (← var "x") "negative?" []).truthy then
      lit (-1)
    else
      lit 0

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «sign_of_eq» (call : Callee) : denote call IntQueries.«sign_of».body = «sign_of» call := by
  simp only [IntQueries.«sign_of», «sign_of», denote_unfold] <;> rfl

/-- `def or_default(x, d)` を翻訳した Lean のコード（引数はローカル変数 `x`, `d`）。 -/
def «or_default» (call : Callee) : RubyM Value := do
  orM (do dispatch call (← var "x") "nonzero?" []) (do var "d")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «or_default_eq» (call : Callee) : denote call IntQueries.«or_default».body = «or_default» call := by
  simp only [IntQueries.«or_default», «or_default», denote_unfold] <;> rfl

/-- `def div_mod_back(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «div_mod_back» (call : Callee) : RubyM Value := do
  binop .add (← binop .mul (← dispatch call (← var "a") "div" [← var "b"]) (← var "b")) (← dispatch call (← var "a") "modulo" [← var "b"])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «div_mod_back_eq» (call : Callee) : denote call IntQueries.«div_mod_back».body = «div_mod_back» call := by
  simp only [IntQueries.«div_mod_back», «div_mod_back», denote_unfold] <;> rfl

/-- `def trunc_rem(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «trunc_rem» (call : Callee) : RubyM Value := do
  dispatch call (← var "a") "remainder" [← var "b"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «trunc_rem_eq» (call : Callee) : denote call IntQueries.«trunc_rem».body = «trunc_rem» call := by
  simp only [IntQueries.«trunc_rem», «trunc_rem», denote_unfold] <;> rfl

end SpinelSem.FromRuby.IntQueries.Code
