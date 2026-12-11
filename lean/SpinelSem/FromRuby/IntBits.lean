-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/int_bits.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.IntBits

open SpinelSem

/-- `def mul_pow2(x, k)` -/
def «mul_pow2» : MethodDef where
  name := "mul_pow2"
  params := ["x", "k"]
  body := (.send (.var "x") "<<" [(.var "k")])

/-- `def div_pow2(x, k)` -/
def «div_pow2» : MethodDef where
  name := "div_pow2"
  params := ["x", "k"]
  body := (.send (.var "x") ">>" [(.var "k")])

/-- `def low_bits(x, k)` -/
def «low_bits» : MethodDef where
  name := "low_bits"
  params := ["x", "k"]
  body := (.send (.var "x") "&" [(.binop .sub (.send (.int 1) "<<" [(.var "k")]) (.int 1))])

/-- `def xor_swap(a, b)` -/
def «xor_swap» : MethodDef where
  name := "xor_swap"
  params := ["a", "b"]
  body := (.seq (.assign "a" (.send (.var "a") "^" [(.var "b")])) (.seq (.assign "b" (.send (.var "b") "^" [(.var "a")])) (.seq (.assign "a" (.send (.var "a") "^" [(.var "b")])) (.arr [(.var "a"), (.var "b")]))))

/-- `def bit_width(x)` -/
def «bit_width» : MethodDef where
  name := "bit_width"
  params := ["x"]
  body := (.send (.var "x") "bit_length" [])

/-- `tests/programs/int_bits.rb` のプログラム全体。 -/
def program : Program := [
  .defn «mul_pow2»,
  .defn «div_pow2»,
  .defn «low_bits»,
  .defn «xor_swap»,
  .defn «bit_width»,
  .expr (.sendBlock (.arr [(.int 0), (.int 1), (.int 5), (.int (-1)), (.int (-12)), (.int 255), (.int (-256))]) "each" [] ["x"] ["x"] (.seq (.pOut [(.send (.var "x") "bit_length" [])]) (.seq (.pOut [(.send (.var "x") "&" [(.int 6)])]) (.seq (.pOut [(.send (.var "x") "|" [(.int 6)])]) (.seq (.pOut [(.send (.var "x") "^" [(.int 6)])]) (.seq (.pOut [(.send (.var "x") "<<" [(.int 3)])]) (.seq (.pOut [(.send (.var "x") ">>" [(.int 1)])]) (.seq (.pOut [(.send (.var "x") "[]" [(.int 0)])]) (.seq (.pOut [(.send (.var "x") "[]" [(.int 2)])]) (.pOut [(.send (.var "x") "[]" [(.int 100)])])))))))))),
  .expr (.pOut [(.send (.int 12) "allbits?" [(.int 8)])]),
  .expr (.pOut [(.send (.int 12) "allbits?" [(.int 9)])]),
  .expr (.pOut [(.send (.int 12) "anybits?" [(.int 3)])]),
  .expr (.pOut [(.send (.int 12) "anybits?" [(.int 6)])]),
  .expr (.pOut [(.send (.int 12) "nobits?" [(.int 3)])]),
  .expr (.pOut [(.send (.int 12) "nobits?" [(.int 4)])]),
  .expr (.pOut [(.send (.int 5) "<<" [(.int (-1))])]),
  .expr (.pOut [(.send (.int 5) ">>" [(.int (-2))])]),
  .expr (.pOut [(.send (.int 5) "[]" [(.int (-1))])]),
  .expr (.pOut [(.call "mul_pow2" [(.int 3), (.int 4)])]),
  .expr (.pOut [(.call "mul_pow2" [(.int (-3)), (.int 0)])]),
  .expr (.pOut [(.call "div_pow2" [(.int (-7)), (.int 1)])]),
  .expr (.pOut [(.call "div_pow2" [(.int 7), (.int 2)])]),
  .expr (.pOut [(.call "low_bits" [(.int (-1)), (.int 3)])]),
  .expr (.pOut [(.call "low_bits" [(.int 29), (.int 4)])]),
  .expr (.pOut [(.call "xor_swap" [(.int 6), (.int (-9))])]),
  .expr (.pOut [(.call "bit_width" [(.int 1000)])]),
  .expr (.assign "x" (.int 5)),
  .expr (.assign "x" (.send (.var "x") "<<" [(.int 3)])),
  .expr (.assign "x" (.send (.var "x") "|" [(.int 3)])),
  .expr (.assign "x" (.send (.var "x") "&" [(.int 30)])),
  .expr (.assign "x" (.send (.var "x") "^" [(.int 7)])),
  .expr (.assign "x" (.send (.var "x") ">>" [(.int 1)])),
  .expr (.pOut [(.var "x")]),
  .expr (.rescue (.pOut [(.send (.int 5) "&" [.nil])]) [{ classes := ["TypeError"], var := none }] [(.puts [(.str "TypeError")])])]

end SpinelSem.FromRuby.IntBits

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.IntBits.Code

open SpinelSem

/-- `def mul_pow2(x, k)` を翻訳した Lean のコード（引数はローカル変数 `x`, `k`）。 -/
def «mul_pow2» (call : Callee) : RubyM Value := do
  dispatch call (← var "x") "<<" [← var "k"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «mul_pow2_eq» (call : Callee) : denote call IntBits.«mul_pow2».body = «mul_pow2» call := by
  simp only [IntBits.«mul_pow2», «mul_pow2», denote_unfold] <;> rfl

/-- `def div_pow2(x, k)` を翻訳した Lean のコード（引数はローカル変数 `x`, `k`）。 -/
def «div_pow2» (call : Callee) : RubyM Value := do
  dispatch call (← var "x") ">>" [← var "k"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «div_pow2_eq» (call : Callee) : denote call IntBits.«div_pow2».body = «div_pow2» call := by
  simp only [IntBits.«div_pow2», «div_pow2», denote_unfold] <;> rfl

/-- `def low_bits(x, k)` を翻訳した Lean のコード（引数はローカル変数 `x`, `k`）。 -/
def «low_bits» (call : Callee) : RubyM Value := do
  dispatch call (← var "x") "&" [← binop .sub (← dispatch call (← lit 1) "<<" [← var "k"]) (← lit 1)]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «low_bits_eq» (call : Callee) : denote call IntBits.«low_bits».body = «low_bits» call := by
  simp only [IntBits.«low_bits», «low_bits», denote_unfold] <;> rfl

/-- `def xor_swap(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «xor_swap» (call : Callee) : RubyM Value := do
  let _ ← assign "a" (← dispatch call (← var "a") "^" [← var "b"])
  let _ ← assign "b" (← dispatch call (← var "b") "^" [← var "a"])
  let _ ← assign "a" (← dispatch call (← var "a") "^" [← var "b"])
  arrLit [← var "a", ← var "b"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «xor_swap_eq» (call : Callee) : denote call IntBits.«xor_swap».body = «xor_swap» call := by
  simp only [IntBits.«xor_swap», «xor_swap», denote_unfold] <;> rfl

/-- `def bit_width(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «bit_width» (call : Callee) : RubyM Value := do
  dispatch call (← var "x") "bit_length" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «bit_width_eq» (call : Callee) : denote call IntBits.«bit_width».body = «bit_width» call := by
  simp only [IntBits.«bit_width», «bit_width», denote_unfold] <;> rfl

end SpinelSem.FromRuby.IntBits.Code
