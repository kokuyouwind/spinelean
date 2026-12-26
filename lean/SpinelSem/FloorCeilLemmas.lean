import SpinelSem.FloatModLemmas

/-!
# Float の `floor(n)` / `ceil(n)` を使う仕様の証明の補題

`Specs/FloorCeil.lean` の証明で使う書き換えと、桁数ごとの一般の性質
（docs/decisions/2026-12-01-fuzz-proc-float-floor.md）。

- `floatFloorCeilN_pos`: 1 ≦ n ≦ 22 なら、`floor(n)` / `ceil(n)` は例外にならず Float を返す（Spinel モードの15桁からは有限の値だけ）
- `intFloorPow10_spec` / `intCeilPow10_spec`: 負の桁数の Integer の切り捨て / 切り上げは、`10^k` の倍数で、
  元の値との差が `10^k` 未満
- `floatFloor_neg_cruby` / `floatCeil_neg_cruby`: CRuby モードの負の桁数は、floor / ceil で Integer にしてから上の切り捨て / 切り上げ
-/

namespace SpinelSem

section Send
variable {mode : IntMode}

@[simp] theorem evalSend_float_floor (f : Float.Model) (nd : Int) :
    evalSend mode (.float f) "floor" [.int nd] = floatFloorCeilN mode false f nd := rfl

@[simp] theorem evalSend_float_ceil (f : Float.Model) (nd : Int) :
    evalSend mode (.float f) "ceil" [.int nd] = floatFloorCeilN mode true f nd := rfl

end Send

/-- 22 桁以下なら、`floatFloorCeilDigits` は意味論の対象外（`none`）にならない。 -/
theorem floatFloorCeilDigits_some (ceil : Bool) (f : Float.Model) (nd : Int) (h : nd ≤ 22) :
    ∃ r, floatFloorCeilDigits ceil f nd = some r := by
  cases hr : floatFloorCeilDigits ceil f nd with
  | some r => exact ⟨r, rfl⟩
  | none =>
    exfalso
    unfold floatFloorCeilDigits at hr
    split at hr
    · simp only at hr
      have hm : ¬ maxFloorDigits < nd := by simp [maxFloorDigits]; omega
      simp only [hm, ite_false] at hr
      split at hr <;> (try split at hr) <;> (try split at hr) <;> cases hr
    · cases hr

/-- 0 でない有限の Float なら、Spinel の15桁からの丸めは値になる。 -/
theorem floatRoundSpinel_finite (r : FloatRound) (f : Float.Model) (nd : Int) (hz : ¬ isZero f = true) (hf : (floatRat f).isSome) :
    ∃ x, floatRoundSpinel r f nd = some x := by
  unfold floatRat at hf
  unfold isZero at hz
  unfold floatRoundSpinel
  cases hu : f.unpack <;> simp_all

/-- **1 ≦ n ≦ 22 の `floor(n)` / `ceil(n)` は Float を返す**（CRuby モードではどの Float でも。NaN・無限大はそのまま。
Spinel モードの15桁からは、NaN と無限大が FloatDomainError になることがあるので、有限の値だけ）。 -/
theorem floatFloorCeilN_pos (mode : IntMode) (ceil : Bool) (f : Float.Model) (nd : Int) (h1 : 1 ≤ nd) (h22 : nd ≤ 22)
    (hf : mode = .cruby ∨ nd ≤ 14 ∨ (floatRat f).isSome) :
    ∃ r, floatFloorCeilN mode ceil f nd = .ok (.float r) := by
  obtain ⟨r, hr⟩ := floatFloorCeilDigits_some ceil f nd h22
  unfold floatFloorCeilN
  have hr1 : ¬ nd = 0 := by omega
  have hr2 : ¬ nd < 0 := by omega
  have hc1 : (-2147483648 : Int) ≤ nd := by omega
  have hc2 : nd < 2147483648 := by omega
  by_cases hz : isZero f = true
  · exact ⟨f, by simp [hz, hc1, hc2, show (0 : Int) < nd by omega]⟩
  · by_cases hs : mode = .spinel ∧ 15 ≤ nd
    · have hf : (floatRat f).isSome := by
        rcases hf with h | h | h
        · simp [hs.1] at h
        · omega
        · exact h
      obtain ⟨x, hx⟩ := floatRoundSpinel_finite (if ceil then .ceil else .floor) f nd hz hf
      exact ⟨x, by simp [hz, hr1, hr2, hc1, hc2, hs, hx]⟩
    · exact ⟨r, by simp [hz, hr, hr1, hr2, hc1, hc2, hs]⟩

/-- **負の桁数の切り捨ての仕様**: `intFloorPow10 n k` は `10^k` の倍数で、`n` 以下、`n` との差は `10^k` 未満。 -/
theorem intFloorPow10_spec (n : Int) (k : Nat) :
    (10 ^ k : Int) ∣ intFloorPow10 n k ∧ intFloorPow10 n k ≤ n ∧ n < intFloorPow10 n k + 10 ^ k := by
  have hd : (0 : Int) < 10 ^ k := Int.pow_pos (by decide)
  unfold intFloorPow10
  rw [Int.fdiv_eq_ediv_of_nonneg n (Int.le_of_lt hd)]
  have h1 := Int.mul_ediv_add_emod n (10 ^ k)
  have h2 := Int.emod_nonneg n (Int.ne_of_gt hd)
  have h3 := Int.emod_lt_of_pos n hd
  refine ⟨Int.dvd_mul_left _ _, ?_, ?_⟩ <;> rw [Int.mul_comm] at h1 <;>
    generalize n / 10 ^ k * 10 ^ k = t at * <;> generalize n % 10 ^ k = m at * <;> generalize (10 : Int) ^ k = d at * <;> omega

/-- **負の桁数の切り上げの仕様**: `intCeilPow10 n k` は `10^k` の倍数で、`n` 以上、`n` との差は `10^k` 未満。 -/
theorem intCeilPow10_spec (n : Int) (k : Nat) :
    (10 ^ k : Int) ∣ intCeilPow10 n k ∧ n ≤ intCeilPow10 n k ∧ intCeilPow10 n k < n + 10 ^ k := by
  have hd : (0 : Int) < 10 ^ k := Int.pow_pos (by decide)
  unfold intCeilPow10
  rw [Int.fdiv_eq_ediv_of_nonneg (-n) (Int.le_of_lt hd)]
  have h1 := Int.mul_ediv_add_emod (-n) (10 ^ k)
  have h2 := Int.emod_nonneg (-n) (Int.ne_of_gt hd)
  have h3 := Int.emod_lt_of_pos (-n) hd
  refine ⟨Int.dvd_neg.mpr (Int.dvd_mul_left _ _), ?_, ?_⟩ <;> rw [Int.mul_comm] at h1 <;>
    generalize -n / 10 ^ k * 10 ^ k = t at * <;> generalize -n % 10 ^ k = m at * <;> generalize (10 : Int) ^ k = d at * <;> omega

theorem floatToIntWith_of_isZero (r : FloatRound) (f : Float.Model) (h : isZero f = true) :
    floatToIntWith r f = some 0 := by
  unfold isZero at h; unfold floatToIntWith
  split <;> simp_all

/-- **CRuby モードの負の桁数の `floor(n)`**: 有限の値なら、floor で Integer にしてから `10^(-n)` の倍数に切り捨てる
（`-400 ≦ n < 0`。0 は 0）。 -/
theorem floatFloor_neg_cruby (f : Float.Model) (nd n : Int) (h1 : -400 ≤ nd) (h2 : nd < 0)
    (hn : floatToIntWith .floor f = some n) :
    floatFloorCeilN .cruby false f nd = .ok (.int (intFloorPow10 n (-nd).toNat)) := by
  unfold floatFloorCeilN
  by_cases hz : isZero f = true
  · rw [floatToIntWith_of_isZero _ _ hz] at hn; cases hn
    simp [hz, intFloorPow10, show ¬ (0 : Int) < nd by omega, show (-2147483648 : Int) ≤ nd by omega,
      show nd < 2147483648 by omega]
  · simp [hz, hn, roundedInt, show ¬ nd = 0 by omega, h2, show ¬ nd < -400 by omega, show (-2147483648 : Int) ≤ nd by omega,
      show nd < 2147483648 by omega]

/-- **CRuby モードの負の桁数の `ceil(n)`**: 有限の値なら、ceil で Integer にしてから `10^(-n)` の倍数に切り上げる。 -/
theorem floatCeil_neg_cruby (f : Float.Model) (nd n : Int) (h1 : -400 ≤ nd) (h2 : nd < 0)
    (hn : floatToIntWith .ceil f = some n) :
    floatFloorCeilN .cruby true f nd = .ok (.int (intCeilPow10 n (-nd).toNat)) := by
  unfold floatFloorCeilN
  by_cases hz : isZero f = true
  · rw [floatToIntWith_of_isZero _ _ hz] at hn; cases hn
    simp [hz, intCeilPow10, show ¬ (0 : Int) < nd by omega, show (-2147483648 : Int) ≤ nd by omega,
      show nd < 2147483648 by omega]
  · simp [hz, hn, roundedInt, show ¬ nd = 0 by omega, h2, show ¬ nd < -400 by omega, show (-2147483648 : Int) ≤ nd by omega,
      show nd < 2147483648 by omega]

end SpinelSem
