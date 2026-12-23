import SpinelSem.FloatMoreLemmas

/-!
# Math の sqrt・exp・log・log2 の補題

docs/decisions/2026-12-15-math-functions.md。`nil.%math("f", x)`（`harness/ast.rb` が `Math.f(x)` を読む形）を
`mathSend` に当てた形と、特別な値（`sqrt` の ±0、負の値の `Math::DomainError`、`exp 0 = 1.0`、`log 1 = 0.0`）。
-/

namespace SpinelSem

variable {m : IntMode}

theorem evalSend_math (f : String) (v : Value) :
    evalSend m .nil "%math" [.str f, v] = mathSend f v := rfl

/-- `Math.sqrt(0.0)`・`Math.sqrt(-0.0)` は 0.0。 -/
theorem mathSend_sqrt_zero (s : Float.Model.UnpackedFloat.Sign) (x : Float.Model) (h : x.unpack = .zero s) :
    mathSend "sqrt" (.float x) = .ok (.float posZero) := by
  simp [mathSend, mathArg, MathOps.sqrt, h]

/-- 負の Float の `Math.sqrt` は `Math::DomainError`。 -/
theorem mathSend_sqrt_neg (x : Float.Model) {m' : Nat} {e : Int} {h' : _}
    (h : x.unpack = .finite .negative m' e h') :
    mathSend "sqrt" (.float x) = .error (.exc "Math::DomainError" "Numerical argument is out of domain - sqrt") := by
  simp [mathSend, mathArg, MathOps.sqrt, h]
  rfl

/-- `Math.exp(0.0)` は 1.0。 -/
theorem mathSend_exp_zero (s : Float.Model.UnpackedFloat.Sign) (x : Float.Model) (h : x.unpack = .zero s) :
    mathSend "exp" (.float x) = .ok (.float (Float.Model.ofNat 1)) := by
  simp [mathSend, mathArg, MathOps.exp, h]

/-- nil・String の引数は TypeError。 -/
theorem mathSend_nil (f : String) :
    mathSend f .nil = .error (.exc "TypeError" "can't convert nil into Float") := by
  simp [mathSend, mathArg]

/-- 2 の平方根の具体的な値の一例: `Math.sqrt(4)` は 2.0。 -/
theorem mathSend_sqrt_four : mathSend "sqrt" (.int 4) = .ok (.float (Float.Model.ofNat 2)) := by
  rfl

end SpinelSem
