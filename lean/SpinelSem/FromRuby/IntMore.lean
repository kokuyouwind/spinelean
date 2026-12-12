-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/int_more.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.IntMore

open SpinelSem

/-- `def mod_pow(b, e, m)` -/
def «mod_pow» : MethodDef where
  name := "mod_pow"
  params := ["b", "e", "m"]
  body := (.send (.var "b") "pow" [(.var "e"), (.var "m")])

/-- `def percent(x)` -/
def «percent» : MethodDef where
  name := "percent"
  params := ["x"]
  body := (.send (.var "x") "clamp" [(.int 0), (.int 100)])

/-- `def mean(sum, n)` -/
def «mean» : MethodDef where
  name := "mean"
  params := ["sum", "n"]
  body := (.send (.var "sum") "fdiv" [(.var "n")])

/-- `def bin_width(n)` -/
def «bin_width» : MethodDef where
  name := "bin_width"
  params := ["n"]
  body := (.send (.send (.var "n") "to_s" [(.int 2)]) "size" [])

/-- `def sum_sq(a, b)` -/
def «sum_sq» : MethodDef where
  name := "sum_sq"
  params := ["a", "b"]
  body := (.binop .add (.send (.var "a") "abs2" []) (.send (.var "b") "**" [(.int 2)]))

/-- `tests/programs/int_more.rb` のプログラム全体。 -/
def program : Program := [
  .defn «mod_pow»,
  .defn «percent»,
  .defn «mean»,
  .defn «bin_width»,
  .defn «sum_sq»,
  .expr (.sendBlock (.arr [(.int 7), (.int (-7)), (.int 0)]) "each" [] ["x"] ["x"] (.seq (.pOut [(.send (.var "x") "magnitude" [])]) (.seq (.pOut [(.send (.var "x") "next" [])]) (.seq (.pOut [(.send (.var "x") "ord" [])]) (.seq (.pOut [(.send (.var "x") "to_i" [])]) (.seq (.pOut [(.send (.var "x") "to_int" [])]) (.seq (.pOut [(.send (.var "x") "size" [])]) (.seq (.pOut [(.send (.var "x") "abs2" [])]) (.seq (.pOut [(.send (.var "x") "numerator" [])]) (.seq (.pOut [(.send (.var "x") "denominator" [])]) (.seq (.pOut [(.send (.var "x") "real?" [])]) (.seq (.pOut [(.send (.var "x") "real" [])]) (.seq (.pOut [(.send (.var "x") "imag" [])]) (.seq (.pOut [(.send (.var "x") "conj" [])]) (.seq (.pOut [(.send (.var "x") "angle" [])]) (.seq (.pOut [(.send (.var "x") "eql?" [(.int 7)])]) (.seq (.pOut [(.send (.var "x") "eql?" [(.float 70 (-1))])]) (.seq (.pOut [(.send (.var "x") "===" [(.int 7)])]) (.seq (.pOut [(.send (.var "x") "===" [(.neg (.float 70 (-1)))])]) (.seq (.pOut [(.send (.var "x") "between?" [(.int (-7)), (.int 0)])]) (.seq (.pOut [(.send (.var "x") "clamp" [(.int (-1)), (.int 1)])]) (.seq (.pOut [(.send (.var "x") "clamp" [.nil, (.int 3)])]) (.seq (.pOut [(.send (.var "x") "**" [(.int 3)])]) (.seq (.pOut [(.send (.var "x") "pow" [(.int 2), (.int 5)])]) (.seq (.pOut [(.send (.var "x") "fdiv" [(.int 2)])]) (.pOut [(.send (.var "x") "to_s" [(.int 3)])])))))))))))))))))))))))))),
  .expr (.puts [(.call "mod_pow" [(.int 4), (.int 13), (.int 497)])]),
  .expr (.puts [(.call "mod_pow" [(.int (-3)), (.int 3), (.int 5)])]),
  .expr (.puts [(.call "mod_pow" [(.int 5), (.int 3), (.int (-7))])]),
  .expr (.puts [(.call "percent" [(.int 130)])]),
  .expr (.puts [(.call "percent" [(.int (-4))])]),
  .expr (.puts [(.call "percent" [(.int 42)])]),
  .expr (.puts [(.call "mean" [(.int 7), (.int 2)])]),
  .expr (.puts [(.call "mean" [(.int 1), (.int 3)])]),
  .expr (.puts [(.call "bin_width" [(.int 255)])]),
  .expr (.puts [(.call "bin_width" [(.int 256)])]),
  .expr (.puts [(.call "sum_sq" [(.int 3), (.int 4)])]),
  .expr (.pOut [(.send (.int 2) "**" [(.int 0)])]),
  .expr (.pOut [(.send (.int 0) "**" [(.int 0)])]),
  .expr (.pOut [(.neg (.send (.int 1) "**" [(.int 2)]))]),
  .expr (.pOut [(.send (.int (-1)) "**" [(.int 5)])]),
  .expr (.pOut [(.send (.int 255) "to_s" [(.int 16)])]),
  .expr (.pOut [(.send (.int 35) "to_s" [(.int 36)])]),
  .expr (.pOut [(.send (.int 7) "clamp" [(.float 70 (-1)), (.int 9)])]),
  .expr (.pOut [(.send (.int 5) "fdiv" [(.int 0)])]),
  .expr (.rescue (.send (.int 5) "clamp" [(.int 3), (.int 1)]) [{ classes := ["ArgumentError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])]),
  .expr (.rescue (.send (.int 5) "pow" [(.int 2), (.int 0)]) [{ classes := ["ZeroDivisionError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])]),
  .expr (.rescue (.send (.int 5) "pow" [(.int (-1)), (.int 3)]) [{ classes := ["RangeError"], var := none }] [(.puts [(.str "RangeError")])]),
  .expr (.rescue (.send (.int 255) "to_s" [(.int 1)]) [{ classes := ["ArgumentError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])]),
  .expr (.rescue (.send (.int 5) "**" [(.str "a")]) [{ classes := ["TypeError"], var := none }] [(.puts [(.str "TypeError")])])]

end SpinelSem.FromRuby.IntMore

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.IntMore.Code

open SpinelSem

/-- `def mod_pow(b, e, m)` を翻訳した Lean のコード（引数はローカル変数 `b`, `e`, `m`）。 -/
def «mod_pow» (call : Callee) : RubyM Value := do
  dispatch call (← var "b") "pow" [← var "e", ← var "m"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «mod_pow_eq» (call : Callee) : denote call IntMore.«mod_pow».body = «mod_pow» call := by
  simp only [IntMore.«mod_pow», «mod_pow», denote_unfold] <;> rfl

/-- `def percent(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «percent» (call : Callee) : RubyM Value := do
  dispatch call (← var "x") "clamp" [← lit 0, ← lit 100]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «percent_eq» (call : Callee) : denote call IntMore.«percent».body = «percent» call := by
  simp only [IntMore.«percent», «percent», denote_unfold] <;> rfl

/-- `def mean(sum, n)` を翻訳した Lean のコード（引数はローカル変数 `sum`, `n`）。 -/
def «mean» (call : Callee) : RubyM Value := do
  dispatch call (← var "sum") "fdiv" [← var "n"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «mean_eq» (call : Callee) : denote call IntMore.«mean».body = «mean» call := by
  simp only [IntMore.«mean», «mean», denote_unfold] <;> rfl

/-- `def bin_width(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «bin_width» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← var "n") "to_s" [← lit 2]) "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «bin_width_eq» (call : Callee) : denote call IntMore.«bin_width».body = «bin_width» call := by
  simp only [IntMore.«bin_width», «bin_width», denote_unfold] <;> rfl

/-- `def sum_sq(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «sum_sq» (call : Callee) : RubyM Value := do
  binop .add (← dispatch call (← var "a") "abs2" []) (← dispatch call (← var "b") "**" [← lit 2])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «sum_sq_eq» (call : Callee) : denote call IntMore.«sum_sq».body = «sum_sq» call := by
  simp only [IntMore.«sum_sq», «sum_sq», denote_unfold] <;> rfl

end SpinelSem.FromRuby.IntMore.Code
