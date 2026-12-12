import SpinelSem.FloatQueryLemmas

/-!
# Float の残りのメソッドの補題

docs/decisions/2026-12-13-float-more.md。`floatSendMore` に足したメソッドを `evalSend` に当てた形と、仕様に使う性質
（`numerator`・`denominator` は約分した分数で分母は2の冪、Float の端の `between?`・`clamp` は比べた結果で決まり、
比べられない NaN は ArgumentError）。値を返すだけのものは `simp` の集合 `rubym` に入れる。
-/

namespace SpinelSem

variable {m : IntMode}

section Send

@[rubym] theorem evalSend_float_real (x : Float.Model) : evalSend m (.float x) "real" [] = .ok (.float x) := rfl
@[rubym] theorem evalSend_float_conj (x : Float.Model) : evalSend m (.float x) "conj" [] = .ok (.float x) := rfl
@[rubym] theorem evalSend_float_conjugate (x : Float.Model) : evalSend m (.float x) "conjugate" [] = .ok (.float x) := rfl
@[rubym] theorem evalSend_float_imag (x : Float.Model) : evalSend m (.float x) "imag" [] = .ok (.int 0) := rfl
@[rubym] theorem evalSend_float_imaginary (x : Float.Model) : evalSend m (.float x) "imaginary" [] = .ok (.int 0) := rfl
@[rubym] theorem evalSend_float_real_p (x : Float.Model) : evalSend m (.float x) "real?" [] = .ok (.bool true) := rfl
@[rubym] theorem evalSend_float_angle (x : Float.Model) :
    evalSend m (.float x) "angle" [] =
      .ok (if x.isNaN then .float x else if floatSignBit x then .float floatPi else .int 0) := rfl
@[rubym] theorem evalSend_float_eql (x y : Float.Model) :
    evalSend m (.float x) "eql?" [.float y] = .ok (.bool (ordEq (cmpFloat x y))) := rfl
/-- Integer とは `eql?` にならない（`2.0.eql?(2)` は false）。 -/
@[rubym] theorem evalSend_float_eql_int (x : Float.Model) (n : Int) :
    evalSend m (.float x) "eql?" [.int n] = .ok (.bool false) := rfl
theorem evalSend_float_truncate_digits (x : Float.Model) (nd : Int) :
    evalSend m (.float x) "truncate" [.int nd] = floatFloorCeilN m (floatSignBit x) x nd := rfl

end Send

/-! ## `numerator`・`denominator` -/

/-- 分子と分母（CRuby モード）。 -/
theorem evalSend_float_numerator_cruby {x : Float.Model} {n : Int} {d : Nat} (h : floatRat x = some (n, d)) :
    evalSend .cruby (.float x) "numerator" [] = .ok (.int n) := by
  show floatRatPartE .cruby true x = _
  simp [floatRatPartE, h]

theorem evalSend_float_denominator_cruby {x : Float.Model} {n : Int} {d : Nat} (h : floatRat x = some (n, d)) :
    evalSend .cruby (.float x) "denominator" [] = .ok (.int d) := by
  show floatRatPartE .cruby false x = _
  simp [floatRatPartE, h]

/-- 2の冪を割り切る数は2の冪。 -/
theorem dvd_two_pow {g : Nat} : ∀ {k : Nat}, g ∣ 2 ^ k → ∃ j, j ≤ k ∧ g = 2 ^ j
  | 0, h => ⟨0, Nat.le_refl _, Nat.dvd_one.1 h⟩
  | k + 1, h => by
    have hk : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hk] at h
    rcases Nat.mod_two_eq_zero_or_one g with h2 | h2
    · have hg : g = 2 * (g / 2) := by omega
      rw [hg] at h
      obtain ⟨j, hj, he⟩ := dvd_two_pow (Nat.dvd_of_mul_dvd_mul_left (by decide) h)
      exact ⟨j + 1, by omega, by rw [hg, he, Nat.pow_succ, Nat.mul_comm]⟩
    · have hc : Nat.Coprime g 2 := by
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, h2]; rfl
      obtain ⟨j, hj, he⟩ := dvd_two_pow (hc.dvd_of_dvd_mul_left h)
      exact ⟨j, by omega, he⟩

/-- `floatRat` の分数は約分されていて、分母は2の冪。 -/
theorem floatRat_reduced {x : Float.Model} {n : Int} {d : Nat} (h : floatRat x = some (n, d)) :
    (∃ k, d = 2 ^ k) ∧ Nat.Coprime n.natAbs d := by
  unfold floatRat at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨0, rfl⟩, by simp⟩
  · rename_i s mm e _ _
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨⟨0, rfl⟩, Nat.coprime_one_right _⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hd : 0 < 2 ^ (-e).toNat := Nat.two_pow_pos _
      have hg : 0 < Nat.gcd mm (2 ^ (-e).toNat) := Nat.gcd_pos_of_pos_right _ hd
      refine ⟨?_, ?_⟩
      · obtain ⟨j, hj, he⟩ := dvd_two_pow (Nat.gcd_dvd_right mm (2 ^ (-e).toNat))
        exact ⟨(-e).toNat - j, by rw [he, Nat.pow_div hj (by decide)]⟩
      · have := Nat.coprime_div_gcd_div_gcd hg
        cases s
        · show Nat.Coprime (Int.natAbs (-((mm / Nat.gcd mm (2 ^ (-e).toNat) : Nat) : Int))) _
          rw [Int.natAbs_neg, Int.natAbs_natCast]; exact this
        · show Nat.Coprime (Int.natAbs ((mm / Nat.gcd mm (2 ^ (-e).toNat) : Nat) : Int)) _
          rw [Int.natAbs_natCast]; exact this
  · exact absurd h (by simp)

/-! ## Float の端の `between?`・`clamp` -/

/-- 比べた結果の符号（`<=>` の値）。 -/
def ordSign : Ordering → Int
  | .lt => -1
  | .eq => 0
  | .gt => 1

theorem numCmpE_float {x y : Float.Model} {o : Ordering} (h : cmpFloat x y = some o) :
    numCmpE m (.float x) (.float y) = .ok (ordSign o) := by
  cases o <;> simp [numCmpE, spaceship, numCmp, evalBinOp, floatBinOp, cmpNum, h, ordLt, ordGt, ordEq, ordSign, Value.truthy, bind,
    Except.bind, pure, Except.pure]

theorem numCmpE_float_nan {x y : Float.Model} (h : cmpFloat x y = none) :
    numCmpE m (.float x) (.float y) =
      .error (.exc "ArgumentError" s!"comparison of Float with {(Value.float y).toS} failed") := by
  simp [numCmpE, spaceship, numCmp, evalBinOp, floatBinOp, cmpNum, h, ordLt, ordGt, ordEq, Value.truthy, bind, Except.bind, pure,
    Except.pure, Value.className]
  rfl

/-- Float の端の `x.between?(lo, hi)`: x が lo より小さくなく、hi より大きくない。 -/
theorem evalSend_float_between {x lo hi : Float.Model} {o1 o2 : Ordering}
    (h1 : cmpFloat x lo = some o1) (h2 : cmpFloat x hi = some o2) :
    evalSend m (.float x) "between?" [.float lo, .float hi] = .ok (.bool (o1 != .lt && o2 != .gt)) := by
  show numBetweenE m (.float x) (.float lo) (.float hi) = _
  cases o1 <;> cases o2 <;> simp [numBetweenE, numCmpE_float h1, numCmpE_float h2, ordSign, bind, Except.bind, pure, Except.pure]

/-- Float の端の `x.clamp(lo, hi)`（lo ≤ hi）: x が lo より小さければ lo、lo と等しければ x、hi より大きければ hi、ほかは x。 -/
theorem evalSend_float_clamp {x lo hi : Float.Model} {o0 o1 o2 : Ordering} (h0 : cmpFloat lo hi = some o0) (hle : o0 ≠ .gt)
    (h1 : cmpFloat x lo = some o1) (h2 : cmpFloat x hi = some o2) :
    evalSend m (.float x) "clamp" [.float lo, .float hi] =
      .ok (if o1 = .lt then .float lo else if o1 ≠ .eq ∧ o2 = .gt then .float hi else .float x) := by
  show numClampE m (.float x) (.float lo) (.float hi) = _
  cases o0 <;> simp at hle <;> cases o1 <;> cases o2 <;>
    simp [numClampE, numCmpE_float h0, numCmpE_float h1, numCmpE_float h2, ordSign, bind, Except.bind, pure, Except.pure]

end SpinelSem
