import SpinelSem.BuiltinLemmas

/-!
# Integer の問い合わせと割り算の仲間の補題

docs/decisions/2026-12-11-int-queries.md。`intSendMore` のメソッド（`positive?`・`negative?`・`nonzero?`・`integer?`・`finite?`・
`infinite?`・`succ`・`pred`・`div`・`modulo`・`remainder`・`ceildiv`）を `evalSend` に当てた形と、仕様に使う性質。
値を返すだけのものは `simp` の集合 `rubym` に入れる。
-/

namespace SpinelSem

section Send
variable {m : IntMode}

@[rubym] theorem evalSend_positive (n : Int) : evalSend m (.int n) "positive?" [] = .ok (.bool (decide (0 < n))) := rfl
@[rubym] theorem evalSend_negative (n : Int) : evalSend m (.int n) "negative?" [] = .ok (.bool (decide (n < 0))) := rfl
@[rubym] theorem evalSend_nonzero (n : Int) :
    evalSend m (.int n) "nonzero?" [] = .ok (if n = 0 then .nil else .int n) := rfl
@[rubym] theorem evalSend_integer_p (n : Int) : evalSend m (.int n) "integer?" [] = .ok (.bool true) := rfl
@[rubym] theorem evalSend_finite (n : Int) : evalSend m (.int n) "finite?" [] = .ok (.bool true) := rfl
@[rubym] theorem evalSend_infinite (n : Int) : evalSend m (.int n) "infinite?" [] = .ok .nil := rfl

/-- `n.succ`（結果が範囲に収まるとき）。 -/
theorem evalSend_int_succ {n : Int} (h : Fits m (n + 1)) : evalSend m (.int n) "succ" [] = .ok (.int (n + 1)) :=
  checkArgs_of_fits h "+" _
/-- `n.pred`（結果が範囲に収まるとき）。 -/
theorem evalSend_int_pred {n : Int} (h : Fits m (n - 1)) : evalSend m (.int n) "pred" [] = .ok (.int (n - 1)) :=
  checkArgs_of_fits h "-" _

/-- `a.div(b)`（0 でない b、結果が範囲に収まるとき）: 床除算。 -/
theorem evalSend_div {a b : Int} (hb : b ≠ 0) (h : Fits m (a.fdiv b)) :
    evalSend m (.int a) "div" [.int b] = .ok (.int (a.fdiv b)) := by
  show intBinOp m .div a b = _
  simp only [intBinOp, hb, ite_false]; exact checkArgs_of_fits h "/" _
/-- `a.modulo(b)`（0 でない b）: `a % b` と同じ。 -/
theorem evalSend_modulo {a b : Int} (hb : b ≠ 0) (h : Fits m (a.fmod b)) :
    evalSend m (.int a) "modulo" [.int b] = .ok (.int (a.fmod b)) := by
  show intBinOp m .mod a b = _
  simp only [intBinOp, hb, ite_false]; exact checkArgs_of_fits h "%" _
/-- `a.remainder(b)`（0 でない b）: 0 の方へ切り捨てる割り算の余り。 -/
theorem evalSend_remainder {a b : Int} (hb : b ≠ 0) (h : Fits m (a.tmod b)) :
    evalSend m (.int a) "remainder" [.int b] = .ok (.int (a.tmod b)) := by
  show (if b = 0 then _ else m.checkArgs "%" [a, b] (a.tmod b)) = _
  simp only [hb, ite_false]; exact checkArgs_of_fits h "%" _
/-- `a.ceildiv(b)`（0 でない b、結果が範囲に収まるとき）: 天井除算。 -/
theorem evalSend_ceildiv {a b : Int} (hb : b ≠ 0) (h : Fits m (-((-a).fdiv b))) :
    evalSend m (.int a) "ceildiv" [.int b] = .ok (.int (-((-a).fdiv b))) := by
  show (if b = 0 then _ else m.checkArgs "/" [a, b] (-((-a).fdiv b))) = _
  simp only [hb, ite_false]; exact checkArgs_of_fits h "/" _

/-- 0 で割る `div`・`modulo`・`remainder`・`ceildiv` は ZeroDivisionError。 -/
theorem evalSend_div_zero (a : Int) (f : String) (hf : f = "div" ∨ f = "modulo" ∨ f = "remainder" ∨ f = "ceildiv") :
    evalSend m (.int a) f [.int 0] = .error (.exc "ZeroDivisionError" "divided by 0") := by
  rcases hf with rfl | rfl | rfl | rfl <;> rfl

end Send

/-! ## 仕様に使う性質 -/

/-- 天井除算: 正の b で、`c = -((-a).fdiv b)` は `(c - 1) * b < a ≤ c * b` を満たす（a 個を b 個ずつ入れる箱の数）。 -/
theorem ceildiv_spec (a b : Int) (hb : 0 < b) :
    (-((-a).fdiv b) - 1) * b < a ∧ a ≤ -((-a).fdiv b) * b := by
  have h := Int.fdiv_eq_ediv_of_nonneg (-a) (Int.le_of_lt hb)
  rw [h]
  have h1 := Int.mul_ediv_add_emod (-a) b
  have h2 := Int.emod_nonneg (-a) (Int.ne_of_gt hb)
  have h3 := Int.emod_lt_of_pos (-a) hb
  have : b * ((-a) / b) = (-a) / b * b := Int.mul_comm _ _
  constructor
  · rw [Int.sub_mul, Int.neg_mul, Int.one_mul]; omega
  · rw [Int.neg_mul]; omega

/-- 0 の方へ切り捨てる割り算の余りは、0 でなければ a と同じ符号で、絶対値は b より小さい。 -/
theorem tmod_sign (a b : Int) (hb : b ≠ 0) :
    (0 ≤ a → 0 ≤ a.tmod b) ∧ (a ≤ 0 → a.tmod b ≤ 0) ∧ (a.tmod b).natAbs < b.natAbs := by
  refine ⟨fun h => Int.tmod_nonneg b h, fun h => ?_, ?_⟩
  · have := Int.tmod_nonneg b (Int.neg_nonneg_of_nonpos h)
    rw [Int.neg_tmod] at this; omega
  · rw [Int.natAbs_tmod]; exact Nat.mod_lt _ (by omega)

end SpinelSem
