import SpinelSem.Eval

/-!
# Math モジュールの関数の補題

docs/decisions/2026-12-15-math-module.md。`harness/ast.rb` は `Math.f(x, ...)` を `nil.%math("f", x, ...)` に読む。
`evalSend` に当てた形、DomainError と TypeError の場合、値が1つに決まる関数（sqrt・ldexp・frexp・2 の累乗の log2）の具体的な値。
-/

namespace SpinelSem

variable {m : IntMode}

theorem evalSend_math (f : String) (vs : List Value) :
    evalSend m .nil "%math" (.str f :: vs) = mathSend f vs := rfl

/-- 負の値（-Infinity を含む）の `Math.sqrt` は Math::DomainError。 -/
theorem mathSend_sqrt_neg {d : Float.Model} (h : floatNeg d = true) :
    mathSend "sqrt" [.float d] = .error (mathDomainErr "sqrt") := by
  simp [mathSend, mathArgF, h, Except.bind]

/-- 負でない値（NaN を含む）の `Math.sqrt` は例外を起こさず、Float を返す。 -/
theorem mathSend_sqrt_ok {d : Float.Model} (h : floatNeg d = false) :
    ∃ r, mathSend "sqrt" [.float d] = .ok (.float r) := by
  by_cases hz : isZero d = true
  · exact ⟨posZero, by simp [mathSend, mathArgF, h, hz, Except.bind]⟩
  · exact ⟨MathFn.sqrtC d, by simp [mathSend, mathArgF, h, hz, Except.bind]⟩

/-- 負の値の `Math.log` は Math::DomainError。 -/
theorem mathSend_log_neg {d : Float.Model} (h : floatNeg d = true) :
    mathSend "log" [.float d] = .error (mathDomainErr "log") := by
  simp [mathSend, mathArgF, h, Except.bind]

/-- nil を渡すと TypeError（CRuby の `rb_num_to_dbl`）。 -/
theorem mathSend_nil_arg (f : String) (hf : f = "sqrt" ∨ f = "exp" ∨ f = "log" ∨ f = "log2" ∨ f = "sin" ∨ f = "cos") :
    mathSend f [.nil] = .error (.exc "TypeError" "can't convert nil into Float") := by
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- 2 の累乗 `2^j · 2^e` の log2 はちょうど `e + j`。 -/
theorem log2C_pow2 {x : Float.Model} {j : Nat} {e : Int} {h} (hx : x.unpack = .finite .positive (2 ^ j) e h) :
    MathFn.log2C x = some (intToFloat (e + j)) := by
  simp [MathFn.log2C, hx, MathFn.pow2Exp?, Nat.log2_two_pow]

/-! ## 具体的な値（`decide +kernel`） -/

/-- `Math.sqrt(2)` は 1.4142135623730951（ビット列 0x3FF6A09E667F3BCD）。 -/
theorem sqrtC_two_bits : (MathFn.sqrtC (intToFloat 2)).toBits = 0x3FF6A09E667F3BCD := by decide +kernel

theorem sqrtC_quarter_bits : (MathFn.sqrtC (floatLit 25 (-2))).toBits = (floatLit 5 (-1)).toBits := by decide +kernel

theorem mathSend_log2_1024 :
    mathSend "log2" [.int 1024] = .ok (.float (floatLit 10 0)) := by rfl

theorem mathSend_ldexp :
    mathSend "ldexp" [.float (floatLit 75 (-2)), .int 4] = .ok (.float (floatLit 12 0)) := by rfl

theorem mathSend_frexp :
    mathSend "frexp" [.float (floatLit 48 0)] = .ok (.float (floatLit 75 (-2))) ∧
    mathSend "%frexp_exp" [.float (floatLit 48 0)] = .ok (.int 6) := ⟨rfl, rfl⟩

/-- 指数の変換の例外が先（C の引数は右から評価される）。 -/
theorem mathSend_ldexp_order :
    mathSend "ldexp" [.str "a", .nil] = .error (.exc "TypeError" "no implicit conversion from nil to integer") := by rfl

theorem mathSend_ldexp_range :
    mathSend "ldexp" [.float (floatLit 1 0), .int (2 ^ 31)] =
      .error (.exc "RangeError" "integer 2147483648 too big to convert to 'int'") := by rfl

end SpinelSem
