-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/array_rest.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArrayRest

open SpinelSem

/-- `def __sr_dup_of(x)` -/
def «__sr_dup_of» : MethodDef where
  name := "__sr_dup_of"
  params := ["x"]
  body := (.seq (.ite (.orOp (.orOp (.orOp (.orOp (.orOp (.isA (.var "x") "NilClass") (.isA (.var "x") "TrueClass")) (.isA (.var "x") "FalseClass")) (.isA (.var "x") "Numeric")) (.isA (.var "x") "Symbol")) (.isA (.var "x") "Range")) (.ret (.var "x")) .nil) (.send (.var "x") "dup" []))

/-- `def evens(xs)` -/
def «evens» : MethodDef where
  name := "evens"
  params := ["xs"]
  body := (.send (.sendBlock (.var "xs") "grep" [(.range (.int 0) (.int 10) false)] ["v"] ["v"] (.binop .mul (.var "v") (.int 2))) "grep_v" [(.int 4)])

/-- `def squares(n)` -/
def «squares» : MethodDef where
  name := "squares"
  params := ["n"]
  body := (.sendBlock (.send (.range (.int 0) (.var "n") true) "to_a" []) "fill" [] ["i"] ["i"] (.binop .mul (.var "i") (.var "i")))

/-- `def pad(xs, n)` -/
def «pad» : MethodDef where
  name := "pad"
  params := ["xs", "n"]
  body := (.seq (.assign "ys" (.call "__sr_dup_of" [(.var "xs")])) (.seq (.send (.var "ys") "fill" [(.int 0), (.send (.var "ys") "length" []), (.var "n")]) (.var "ys")))

/-- `def last_neg(xs)` -/
def «last_neg» : MethodDef where
  name := "last_neg"
  params := ["xs"]
  body := (.sendBlock (.var "xs") "rfind" [] ["v"] ["v"] (.binop .lt (.var "v") (.int 0)))

/-- `def desc(xs)` -/
def «desc» : MethodDef where
  name := "desc"
  params := ["xs"]
  body := (.sendBlock (.var "xs") "sort" [] ["a", "b"] ["a", "b"] (.send (.var "b") "<=>" [(.var "a")]))

/-- `tests/programs/array_rest.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__sr_dup_of»,
  .defn «evens»,
  .defn «squares»,
  .defn «pad»,
  .defn «last_neg»,
  .defn «desc»,
  .expr (.assign "xs" (.arr [(.int 3), (.int (-1)), (.int 4), (.int (-1)), (.int 5), (.int 9), (.int 2), (.int 6)])),
  .expr (.pOut [(.call "evens" [(.var "xs")])]),
  .expr (.pOut [(.call "squares" [(.int 5)])]),
  .expr (.pOut [(.call "pad" [(.arr [(.int 1), (.int 2)]), (.int 3)])]),
  .expr (.pOut [(.call "last_neg" [(.var "xs")])]),
  .expr (.pOut [(.call "desc" [(.var "xs")])]),
  .expr (.pOut [(.send (.var "xs") "one?" [(.int 9)])]),
  .expr (.pOut [(.send (.var "xs") "any?" [(.arr [(.int 1), (.int 2)])])]),
  .expr (.pOut [(.send (.arr [(.arr [(.int 1), (.int 2)]), (.arr [(.int 3)])]) "any?" [(.arr [(.int 1), (.int 2)])])]),
  .expr (.pOut [(.send (.arr [(.int 1), (.int 2)]) "===" [(.arr [(.int 1), (.int 2)])])]),
  .expr (.pOut [(.send (.var "xs") "fetch_values" [(.int 0), (.int (-1)), (.int 2)])]),
  .expr (.assign "ys" (.arr [(.int 5), (.int 1), (.int 4)])),
  .expr (.sendBlock (.var "ys") "sort!" [] ["a", "b"] ["a", "b"] (.send (.var "a") "<=>" [(.var "b")])),
  .expr (.pOut [(.var "ys")]),
  .expr (.pOut [(.send (.arr [(.int 1), (.int 2), (.int 3)]) "fill" [(.int 7), (.range (.int 1) .nil false)])]),
  .expr (.pOut [(.sendBlock (.arr [(.int 1), (.int 2), (.int 3)]) "fill" [(.int 1)] ["i"] ["i"] (.neg (.var "i")))]),
  .expr (.pOut [(.sendBlock (.var "xs") "each_entry" [] ["v"] ["v"] (.var "v"))]),
  .expr (.rescue (.send (.var "xs") "fetch_values" [(.int 8)]) [{ classes := ["IndexError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])])]

end SpinelSem.FromRuby.ArrayRest

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArrayRest.Code

open SpinelSem

/-- `def __sr_dup_of(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «__sr_dup_of» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do orM (do orM (do orM (do orM (do isAM "NilClass" (← var "x")) (do isAM "TrueClass" (← var "x"))) (do isAM "FalseClass" (← var "x"))) (do isAM "Numeric" (← var "x"))) (do isAM "Symbol" (← var "x"))) (do isAM "Range" (← var "x"))).truthy then (do
      returnM (← var "x")
    ) else (do
      pure .nil
    )
  dispatch call (← var "x") "dup" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_dup_of_eq» (call : Callee) : denote call ArrayRest.«__sr_dup_of».body = «__sr_dup_of» call := by
  simp only [ArrayRest.«__sr_dup_of», «__sr_dup_of», denote_unfold] <;> rfl

/-- `def evens(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «evens» (call : Callee) : RubyM Value := do
  dispatch call (← sendBlock call (← var "xs") "grep" [← rangeM false (← lit 0) (← lit 10)] (blockM ["v"] ["v"] (do
    binop .mul (← var "v") (← lit 2)
  ))) "grep_v" [← lit 4]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «evens_eq» (call : Callee) : denote call ArrayRest.«evens».body = «evens» call := by
  simp only [ArrayRest.«evens», «evens», denote_unfold] <;> rfl

/-- `def squares(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «squares» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← rangeM true (← lit 0) (← var "n")) "to_a" []) "fill" [] (blockM ["i"] ["i"] (do
    binop .mul (← var "i") (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «squares_eq» (call : Callee) : denote call ArrayRest.«squares».body = «squares» call := by
  simp only [ArrayRest.«squares», «squares», denote_unfold] <;> rfl

/-- `def pad(xs, n)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `n`）。 -/
def «pad» (call : Callee) : RubyM Value := do
  let _ ← assign "ys" (← call "__sr_dup_of" [← var "xs"])
  let _ ← dispatch call (← var "ys") "fill" [← lit 0, ← dispatch call (← var "ys") "length" [], ← var "n"]
  var "ys"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «pad_eq» (call : Callee) : denote call ArrayRest.«pad».body = «pad» call := by
  simp only [ArrayRest.«pad», «pad», denote_unfold] <;> rfl

/-- `def last_neg(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «last_neg» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "rfind" [] (blockM ["v"] ["v"] (do
    binop .lt (← var "v") (← lit 0)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «last_neg_eq» (call : Callee) : denote call ArrayRest.«last_neg».body = «last_neg» call := by
  simp only [ArrayRest.«last_neg», «last_neg», denote_unfold] <;> rfl

/-- `def desc(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «desc» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "sort" [] (blockM ["a", "b"] ["a", "b"] (do
    dispatch call (← var "b") "<=>" [← var "a"]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «desc_eq» (call : Callee) : denote call ArrayRest.«desc».body = «desc» call := by
  simp only [ArrayRest.«desc», «desc», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ArrayRest.Code
