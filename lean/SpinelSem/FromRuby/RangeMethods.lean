-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/range_methods.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RangeMethods

open SpinelSem

/-- `def clash?(a, b, c, d)` -/
def «clash?» : MethodDef where
  name := "clash?"
  params := ["a", "b", "c", "d"]
  body := (.send (.range (.var "a") (.var "b") true) "overlap?" [(.range (.var "c") (.var "d") true)])

/-- `def hits(n, k)` -/
def «hits» : MethodDef where
  name := "hits"
  params := ["n", "k"]
  body := (.send (.range (.int 1) (.var "n") false) "count" [(.var "k")])

/-- `def same_span?(a, b, c, d)` -/
def «same_span?» : MethodDef where
  name := "same_span?"
  params := ["a", "b", "c", "d"]
  body := (.send (.range (.var "a") (.var "b") false) "eql?" [(.range (.var "c") (.var "d") false)])

/-- `def isqrt_up(t)` -/
def «isqrt_up» : MethodDef where
  name := "isqrt_up"
  params := ["t"]
  body := (.sendBlock (.range (.int 0) (.var "t") false) "bsearch" [] ["v"] ["v"] (.binop .ge (.binop .mul (.var "v") (.var "v")) (.var "t")))

/-- `tests/programs/range_methods.rb` のプログラム全体。 -/
def program : Program := [
  .defn «clash?»,
  .defn «hits»,
  .defn «same_span?»,
  .defn «isqrt_up»,
  .expr (.pOut [(.call "clash?" [(.int 9), (.int 12), (.int 11), (.int 13)])]),
  .expr (.pOut [(.call "clash?" [(.int 9), (.int 12), (.int 12), (.int 13)])]),
  .expr (.pOut [(.call "hits" [(.int 5), (.int 3)])]),
  .expr (.pOut [(.call "hits" [(.int 5), (.int 9)])]),
  .expr (.pOut [(.call "same_span?" [(.int 1), (.int 5), (.int 1), (.int 5)])]),
  .expr (.pOut [(.call "same_span?" [(.int 1), (.int 5), (.int 1), (.int 6)])]),
  .expr (.pOut [(.call "isqrt_up" [(.int 20)])]),
  .expr (.pOut [(.send (.range (.int 1) (.int 5) false) "drop" [(.int 2)])]),
  .expr (.pOut [(.sendBlock (.range (.int 1) (.int 9) false) "one?" [] ["v"] ["v"] (.binop .eq (.ite (.isA (.var "v") "Range") (.send (.var "v") "%range_mod" [(.int 7)]) (.binop .mod (.var "v") (.int 7))) (.int 0)))]),
  .expr (.pOut [(.send (.range (.int 1) (.int 10) false) "grep" [(.range (.int 3) (.int 5) false)])]),
  .expr (.pOut [(.sendBlock (.range (.int 1) (.int 10) false) "grep_v" [(.range (.int 2) (.int 9) false)] ["v"] ["v"] (.binop .mul (.var "v") (.int 10)))]),
  .expr (.pOut [(.send (.range (.int 1) (.int 10) false) "all?" [(.range (.int 1) (.int 10) false)])])]

end SpinelSem.FromRuby.RangeMethods

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RangeMethods.Code

open SpinelSem

/-- `def clash?(a, b, c, d)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`, `c`, `d`）。 -/
def «clash?» (call : Callee) : RubyM Value := do
  dispatch call (← rangeM true (← var "a") (← var "b")) "overlap?" [← rangeM true (← var "c") (← var "d")]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «clash?_eq» (call : Callee) : denote call RangeMethods.«clash?».body = «clash?» call := by
  simp only [RangeMethods.«clash?», «clash?», denote_unfold] <;> rfl

/-- `def hits(n, k)` を翻訳した Lean のコード（引数はローカル変数 `n`, `k`）。 -/
def «hits» (call : Callee) : RubyM Value := do
  dispatch call (← rangeM false (← lit 1) (← var "n")) "count" [← var "k"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hits_eq» (call : Callee) : denote call RangeMethods.«hits».body = «hits» call := by
  simp only [RangeMethods.«hits», «hits», denote_unfold] <;> rfl

/-- `def same_span?(a, b, c, d)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`, `c`, `d`）。 -/
def «same_span?» (call : Callee) : RubyM Value := do
  dispatch call (← rangeM false (← var "a") (← var "b")) "eql?" [← rangeM false (← var "c") (← var "d")]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «same_span?_eq» (call : Callee) : denote call RangeMethods.«same_span?».body = «same_span?» call := by
  simp only [RangeMethods.«same_span?», «same_span?», denote_unfold] <;> rfl

/-- `def isqrt_up(t)` を翻訳した Lean のコード（引数はローカル変数 `t`）。 -/
def «isqrt_up» (call : Callee) : RubyM Value := do
  sendBlock call (← rangeM false (← lit 0) (← var "t")) "bsearch" [] (blockM ["v"] ["v"] (do
    binop .ge (← binop .mul (← var "v") (← var "v")) (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «isqrt_up_eq» (call : Callee) : denote call RangeMethods.«isqrt_up».body = «isqrt_up» call := by
  simp only [RangeMethods.«isqrt_up», «isqrt_up», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RangeMethods.Code
