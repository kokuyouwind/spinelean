-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/arith_seq.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArithSeq

open SpinelSem

/-- `def odds_upto(n)` -/
def «odds_upto» : MethodDef where
  name := "odds_upto"
  params := ["n"]
  body := (.send (.send (.int 1) "step" [(.var "n"), (.int 2)]) "to_a" [])

/-- `def step_count(a, b, s)` -/
def «step_count» : MethodDef where
  name := "step_count"
  params := ["a", "b", "s"]
  body := (.send (.send (.var "a") "step" [(.var "b"), (.var "s")]) "size" [])

/-- `def step_last(a, b, s)` -/
def «step_last» : MethodDef where
  name := "step_last"
  params := ["a", "b", "s"]
  body := (.send (.send (.var "a") "step" [(.var "b"), (.var "s")]) "last" [])

/-- `def range_step_sum(a, b, s)` -/
def «range_step_sum» : MethodDef where
  name := "range_step_sum"
  params := ["a", "b", "s"]
  body := (.send (.send (.range (.var "a") (.var "b") true) "step" [(.var "s")]) "sum" [])

/-- `def tenfold(a, b, s)` -/
def «tenfold» : MethodDef where
  name := "tenfold"
  params := ["a", "b", "s"]
  body := (.sendBlock (.send (.range (.var "a") (.var "b") false) "%range_mod" [(.var "s")]) "map" [] ["x"] ["x"] (.binop .mul (.var "x") (.int 10)))

/-- `def tail_of(a, b, s, k)` -/
def «tail_of» : MethodDef where
  name := "tail_of"
  params := ["a", "b", "s", "k"]
  body := (.send (.send (.var "a") "step" [(.var "b"), (.var "s")]) "last" [(.var "k")])

/-- `tests/programs/arith_seq.rb` のプログラム全体。 -/
def program : Program := [
  .defn «odds_upto»,
  .defn «step_count»,
  .defn «step_last»,
  .defn «range_step_sum»,
  .defn «tenfold»,
  .defn «tail_of»,
  .expr (.pOut [(.call "odds_upto" [(.int 9)])]),
  .expr (.pOut [(.call "odds_upto" [(.int 0)])]),
  .expr (.pOut [(.call "step_count" [(.int 1), (.int 20), (.int 4)])]),
  .expr (.pOut [(.call "step_count" [(.int 20), (.int 1), (.int (-4))])]),
  .expr (.pOut [(.call "step_count" [(.int 1), (.int 1), (.int 3)])]),
  .expr (.pOut [(.call "step_count" [(.int 5), (.int 1), (.int 2)])]),
  .expr (.pOut [(.call "step_last" [(.int 1), (.int 20), (.int 4)])]),
  .expr (.pOut [(.call "step_last" [(.int 20), (.int 1), (.int (-4))])]),
  .expr (.pOut [(.call "step_last" [(.int 5), (.int 1), (.int 2)])]),
  .expr (.pOut [(.call "range_step_sum" [(.int 1), (.int 10), (.int 3)])]),
  .expr (.pOut [(.call "range_step_sum" [(.int 1), (.int 1), (.int 3)])]),
  .expr (.pOut [(.call "tenfold" [(.int 1), (.int 10), (.int 4)])]),
  .expr (.pOut [(.call "tail_of" [(.int 1), (.int 20), (.int 4), (.int 2)])]),
  .expr (.pOut [(.call "tail_of" [(.int 1), (.int 20), (.int 4), (.int 9)])]),
  .expr (.pOut [(.call "tail_of" [(.int 10), (.int 1), (.int (-3)), (.int 3)])]),
  .expr (.pOut [(.send (.send (.range (.int 0) (.int 1) false) "step" [(.float 25 (-2))]) "to_a" [])]),
  .expr (.pOut [(.send (.send (.float 10 (-1)) "step" [(.float 20 (-1)), (.float 5 (-1))]) "size" [])]),
  .expr (.pOut [(.send (.send (.int 1) "step" [(.float 100 (-1)), (.float 25 (-1))]) "to_a" [])]),
  .expr (.pOut [(.send (.send (.int 5) "step" [(.int 1), (.int (-1))]) "first" [(.int 3)])]),
  .expr (.pOut [(.sendBlock (.send (.int 1) "step" [(.int 20), (.int 4)]) "select" [] ["x"] ["x"] (.send (.var "x") "odd?" []))]),
  .expr (.sendBlock (.send (.int 1) "step" [(.int 20), (.int 4)]) "each_slice" [(.int 2)] ["pair"] ["pair"] (.pOut [(.var "pair")])),
  .expr (.pOut [(.send (.send (.send (.int 1) "step" [(.int 20), (.int 4)]) "each_with_index" []) "to_a" [])]),
  .expr (.pOut [(.send (.send (.int 1) "step" [(.int 20), (.int 4)]) "include?" [(.int 9)])]),
  .expr (.pOut [(.sendBlock (.send (.range (.int 1) (.int 10) false) "step" [(.int 3)]) "take_while" [] ["x"] ["x"] (.binop .lt (.var "x") (.int 8)))]),
  .expr (.assign "t" (.int 0)),
  .expr (.sendBlock (.send (.int 1) "step" [(.int 10), (.int 3)]) "each" [] ["x"] ["x"] (.assign "t" (.binop .add (.var "t") (.var "x")))),
  .expr (.pOut [(.var "t")]),
  .expr (.rescue (.send (.int 1) "step" [(.int 10), (.int 0)]) [{ classes := ["ArgumentError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])]),
  .expr (.rescue (.send (.range (.int 1) (.int 10) false) "step" [(.float 0 (-1))]) [{ classes := ["ArgumentError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])])]

end SpinelSem.FromRuby.ArithSeq

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArithSeq.Code

open SpinelSem

/-- `def odds_upto(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «odds_upto» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← lit 1) "step" [← var "n", ← lit 2]) "to_a" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «odds_upto_eq» (call : Callee) : denote call ArithSeq.«odds_upto».body = «odds_upto» call := by
  simp only [ArithSeq.«odds_upto», «odds_upto», denote_unfold] <;> rfl

/-- `def step_count(a, b, s)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`, `s`）。 -/
def «step_count» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← var "a") "step" [← var "b", ← var "s"]) "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «step_count_eq» (call : Callee) : denote call ArithSeq.«step_count».body = «step_count» call := by
  simp only [ArithSeq.«step_count», «step_count», denote_unfold] <;> rfl

/-- `def step_last(a, b, s)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`, `s`）。 -/
def «step_last» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← var "a") "step" [← var "b", ← var "s"]) "last" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «step_last_eq» (call : Callee) : denote call ArithSeq.«step_last».body = «step_last» call := by
  simp only [ArithSeq.«step_last», «step_last», denote_unfold] <;> rfl

/-- `def range_step_sum(a, b, s)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`, `s`）。 -/
def «range_step_sum» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← rangeM true (← var "a") (← var "b")) "step" [← var "s"]) "sum" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_step_sum_eq» (call : Callee) : denote call ArithSeq.«range_step_sum».body = «range_step_sum» call := by
  simp only [ArithSeq.«range_step_sum», «range_step_sum», denote_unfold] <;> rfl

/-- `def tenfold(a, b, s)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`, `s`）。 -/
def «tenfold» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← rangeM false (← var "a") (← var "b")) "%range_mod" [← var "s"]) "map" [] (blockM ["x"] ["x"] (do
    binop .mul (← var "x") (← lit 10)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «tenfold_eq» (call : Callee) : denote call ArithSeq.«tenfold».body = «tenfold» call := by
  simp only [ArithSeq.«tenfold», «tenfold», denote_unfold] <;> rfl

/-- `def tail_of(a, b, s, k)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`, `s`, `k`）。 -/
def «tail_of» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← var "a") "step" [← var "b", ← var "s"]) "last" [← var "k"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «tail_of_eq» (call : Callee) : denote call ArithSeq.«tail_of».body = «tail_of» call := by
  simp only [ArithSeq.«tail_of», «tail_of», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ArithSeq.Code
