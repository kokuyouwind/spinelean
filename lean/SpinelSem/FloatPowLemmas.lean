import SpinelSem.FloatMoreLemmas

/-!
# Float の累乗の補題

docs/decisions/2026-12-15-float-pow.md。`floatPowE`・`intPowFloatE` を `evalSend` に当てた形と、C の `pow` の特別な値
（指数が 0 なら 1.0、CRuby の `x ** 2` は `x * x`）。
-/

namespace SpinelSem

variable {m : IntMode}

theorem evalSend_float_pow (x : Float.Model) (w : Value) :
    evalSend m (.float x) "**" [w] = floatPowE m x w := rfl

theorem evalSend_int_pow_float (n : Int) (y : Float.Model) :
    evalSend m (.int n) "**" [.float y] = intPowFloatE m n y := rfl

/-- CRuby の `x ** 2` は `x * x`（`rb_float_pow` の `y == INT2FIX(2)`）。 -/
@[rubym] theorem evalSend_float_pow_two_cruby (x : Float.Model) :
    evalSend .cruby (.float x) "**" [.int 2] = .ok (.float (x * x)) := rfl

/-- 指数が ±0 なら、底が何でも（NaN でも）1.0。 -/
theorem floatPowC_zero {x y : Float.Model} {s : Float.Model.UnpackedFloat.Sign} (h : y.unpack = .zero s) :
    floatPowC x y = some (Float.Model.ofNat 1) := by
  unfold floatPowC
  rw [h]

/-- 0.0 乗は 1.0（CRuby・Spinel とも）。 -/
theorem evalSend_float_pow_zero (x : Float.Model) :
    evalSend m (.float x) "**" [.float posZero] = .ok (.float (Float.Model.ofNat 1)) := by
  have h0 : posZero.unpack = .zero .positive := rfl
  have hp : floatPowC x posZero = some (Float.Model.ofNat 1) := floatPowC_zero h0
  have hf : floatPowFrac posZero = false := rfl
  show floatPowFloatE m x posZero = _
  have hfin : posZero.isFinite = true := rfl
  have hlo : cmpIntFloat (-9223372036854775808) posZero = some .lt := rfl
  have hhi : cmpIntFloat 9223372036854775808 posZero = some .gt := rfl
  cases m <;> simp [floatPowFloatE, floatPowVal, hp, hf, hfin, hlo, hhi]

end SpinelSem
