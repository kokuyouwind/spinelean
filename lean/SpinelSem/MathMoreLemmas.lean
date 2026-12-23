import SpinelSem.FloatMoreLemmas

/-!
# Math の sin・cos・frexp・ldexp と引数2つの log の補題

docs/decisions/2026-12-15-math-module.md。引数1つの `sin`・`cos`・`frexp` は `mathSend` が `mathSend1` に回し、引数2つの
`Math.log(x, b)`・`Math.ldexp(x, n)` は `nil.%math("f", x, y)` を `mathSend2` が評価する。
-/

namespace SpinelSem

variable {m : IntMode}

theorem evalSend_math2 (f : String) (x y : Value) :
    evalSend m .nil "%math" [.str f, x, y] = mathSend2 f [x, y] := rfl

/-- `Math.sin(±0.0)` は ±0.0（符号を残す）。 -/
theorem mathSend_sin_zero (s : Float.Model.UnpackedFloat.Sign) (x : Float.Model) (h : x.unpack = .zero s) :
    mathSend "sin" (.float x) = .ok (.float x) := by
  simp [mathSend, mathArg, mathSend1, mathRes, MathFn.sinC, h]

/-- `Math.cos(±0.0)` は 1.0。 -/
theorem mathSend_cos_zero (s : Float.Model.UnpackedFloat.Sign) (x : Float.Model) (h : x.unpack = .zero s) :
    mathSend "cos" (.float x) = .ok (.float (Float.Model.ofNat 1)) := by
  simp [mathSend, mathArg, mathSend1, mathRes, MathFn.cosC, h]

/-- 無限大と NaN の `Math.sin` は NaN（例外にならない）。 -/
theorem mathSend_sin_inf (s : Float.Model.UnpackedFloat.Sign) (x : Float.Model) (h : x.unpack = .infinity s) :
    mathSend "sin" (.float x) = .ok (.float Float.Model.nan) := by
  simp [mathSend, mathArg, mathSend1, mathRes, MathFn.sinC, h]

/-- `Math.ldexp` は指数の変換の例外が先（C の引数は右から評価される）。 -/
theorem mathSend2_ldexp_order :
    mathSend2 "ldexp" [.str "a", .nil] = .error (.exc "TypeError" "no implicit conversion from nil to integer") := by rfl

/-- int に収まらない指数は RangeError。 -/
theorem mathSend2_ldexp_range :
    mathSend2 "ldexp" [.float (floatLit 1 0), .int (2 ^ 31)] =
      .error (.exc "RangeError" "integer 2147483648 too big to convert to 'int'") := by rfl

theorem mathSend2_ldexp :
    mathSend2 "ldexp" [.float (floatLit 75 (-2)), .int 4] = .ok (.float (floatLit 12 0)) := by rfl

/-- `Math.frexp(48.0)` は `[0.75, 6]`。 -/
theorem mathSend_frexp :
    mathSend "frexp" (.float (floatLit 48 0)) = .ok (.float (floatLit 75 (-2))) ∧
    mathSend "%frexp_exp" (.float (floatLit 48 0)) = .ok (.int 6) := ⟨rfl, rfl⟩

/-- `Math.log(0.0, 0.0)` は NaN、`Math.log(2.0, 0.0)` は -0.0（CRuby の `rb_math_log` の極の扱い）。 -/
theorem mathSend2_log_zero :
    mathSend2 "log" [.float posZero, .float posZero] = .ok (.float Float.Model.nan) ∧
    mathSend2 "log" [.float (floatLit 2 0), .float posZero] = .ok (.float (-posZero)) := ⟨rfl, rfl⟩

end SpinelSem
