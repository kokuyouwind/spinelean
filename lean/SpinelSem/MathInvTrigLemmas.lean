import SpinelSem.StringLemmas

/-!
# Math の tan・atan・asin・acos の補題

docs/decisions/2026-12-21-math-tan-atan-asin-acos.md。特別な値（±0・無限大・±1）と、asin・acos の定義域の外。
-/

namespace SpinelSem

/-- `Math.tan(±0.0)` は ±0.0（符号を残す）。 -/
theorem mathSend_tan_zero (s : Float.Model.UnpackedFloat.Sign) (x : Float.Model) (h : x.unpack = .zero s) :
    mathSend "tan" (.float x) = .ok (.float x) := by
  simp [mathSend, mathArg, mathSend1, mathRes, MathInv.tanC, h]

/-- 無限大の `Math.tan` は NaN（例外にならない）。 -/
theorem mathSend_tan_inf (s : Float.Model.UnpackedFloat.Sign) (x : Float.Model) (h : x.unpack = .infinity s) :
    mathSend "tan" (.float x) = .ok (.float Float.Model.nan) := by
  simp [mathSend, mathArg, mathSend1, mathRes, MathInv.tanC, h]

/-- `Math.atan(±0.0)`・`Math.asin(±0.0)` は ±0.0、`Math.acos(±0.0)` は π/2。 -/
theorem mathSend_inv_trig_zero (s : Float.Model.UnpackedFloat.Sign) (x : Float.Model) (h : x.unpack = .zero s) :
    mathSend "atan" (.float x) = .ok (.float x) ∧ mathSend "asin" (.float x) = .ok (.float x) ∧
    mathSend "acos" (.float x) = .ok (.float floatHalfPi) := by
  simp [mathSend, mathArg, mathSend1, mathInvTrig, h]

/-- 絶対値が 1 より大きい有限の値の `Math.asin`・`Math.acos` は `Math::DomainError`。 -/
theorem mathSend_asin_acos_domain (s : Float.Model.UnpackedFloat.Sign) (x : Float.Model) {m : Nat} {e : Int} {h' : _}
    (h : x.unpack = .finite s m e h') (hgt : absCmpOne m e = .gt) :
    mathSend "asin" (.float x) = .error (.exc "Math::DomainError" "Numerical argument is out of domain - asin") ∧
    mathSend "acos" (.float x) = .error (.exc "Math::DomainError" "Numerical argument is out of domain - acos") := by
  simp [mathSend, mathArg, mathSend1, mathInvTrig, h, hgt]
  exact ⟨rfl, rfl⟩

/-- 無限大の `Math.asin`・`Math.acos` も `Math::DomainError`、`Math.atan(±∞)` は ±π/2。 -/
theorem mathSend_inv_trig_inf :
    mathSend "atan" (.float Float.Model.inf) = .ok (.float floatHalfPi) ∧
    mathSend "atan" (.float (-Float.Model.inf)) = .ok (.float (-floatHalfPi)) ∧
    mathSend "asin" (.float Float.Model.inf) = .error (.exc "Math::DomainError" "Numerical argument is out of domain - asin") ∧
    mathSend "acos" (.float (-Float.Model.inf)) = .error (.exc "Math::DomainError" "Numerical argument is out of domain - acos") :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `Math.asin(±1)` は ±π/2、`Math.acos(1)` は 0.0、`Math.acos(-1)` は π。 -/
theorem mathSend_inv_trig_one :
    mathSend "asin" (.int 1) = .ok (.float floatHalfPi) ∧ mathSend "asin" (.int (-1)) = .ok (.float (-floatHalfPi)) ∧
    mathSend "acos" (.int 1) = .ok (.float posZero) ∧ mathSend "acos" (.int (-1)) = .ok (.float floatPi) :=
  ⟨rfl, rfl, rfl, rfl⟩

end SpinelSem
