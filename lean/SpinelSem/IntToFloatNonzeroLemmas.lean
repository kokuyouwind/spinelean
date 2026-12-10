import SpinelSem.InfRangeStepLemmas

/-!
# 0 でない Integer を倍精度にした値は 0 にならない

docs/decisions/2026-12-11-int-to-float-nonzero.md。`Integer#to_f` は、0 でない整数を 0 にしない。
`|n| < 2^1024 - 2^970` なら、`n` と同じ符号の有限の値（仮数が 53 ビットちょうどの正規化数）になる。
これで、幅が Integer の `(a..INF).step(d)` の仕様の前提 `PosStep (intToFloat d)`・`NegStep (intToFloat d)` を、
`0 < d`・`d < 0` と大きさの上限に置き換えられる。

- `round_pos_normal`: 正の整数の丸めの結果は、仮数が 2^52 以上 2^53 未満で指数が -52 以上の有限の値（0 にならない）
- `round_tail_bounds`: 丸めの2回目のずらし（丸めて仮数が 2^53 に繰り上がったら 1 ずらす）は、仮数を 53 ビットに保つ
- `pack_normal_unpack`: 仮数が 53 ビットちょうどで指数が -52 以上の有限の値は、詰めて有限なら同じ符号の有限の値に戻る
- **`posStep_intToFloat`**・**`negStep_intToFloat`**: `0 < d < 2^1024 - 2^970` なら `PosStep (intToFloat d)`、
  `-(2^1024 - 2^970) < d < 0` なら `NegStep (intToFloat d)`
-/

namespace SpinelSem

open Float.Model (UnpackedFloat)
open Float.Model Float.Model.UnpackedFloat

theorem log2_eq_of {m k : Nat} (h1 : 2 ^ k ≤ m) (h2 : m < 2 ^ (k + 1)) : m.log2 = k := by
  have hm : m ≠ 0 := by have := Nat.two_pow_pos k; omega
  exact Nat.le_antisymm (Nat.lt_succ_iff.1 ((Nat.log2_lt hm).2 h2)) ((Nat.le_log2 hm).2 h1)

theorem shiftRight_mantissa (r j : Nat) : (ExtendedMantissa.ofMantissaAndAccuracy r .exact >>> j).mantissa = r / 2 ^ j := by
  show (Nat.repeat ExtendedMantissa.shiftRightOne j (ExtendedMantissa.ofMantissaAndAccuracy r .exact)).mantissa = _
  rw [repeat_mantissa, ofMA_mantissa]

/-- 丸めの2回目のずらし: 1回目の仮数が 53 ビットちょうどなら、最後の仮数も 53 ビットちょうどで、指数は減らない。 -/
theorem round_tail_bounds (em : ExtendedMantissa) (e : Int) (hq : 2 ^ 52 ≤ em.mantissa ∧ em.mantissa < 2 ^ 53)
    (he : -52 ≤ e) :
    2 ^ 52 ≤ (ExtendedMantissa.ofMantissaAndAccuracy em.roundedMantissa .exact >>>
        (Format.binary64.targetExponent (totalExponent em.roundedMantissa e) - e).toNat).mantissa ∧
    (ExtendedMantissa.ofMantissaAndAccuracy em.roundedMantissa .exact >>>
        (Format.binary64.targetExponent (totalExponent em.roundedMantissa e) - e).toNat).mantissa < 2 ^ 53 ∧
    -52 ≤ e + ((Format.binary64.targetExponent (totalExponent em.roundedMantissa e) - e).toNat : Int) := by
  have hr1 := rounded_ge em
  have hr2 := rounded_le em
  generalize em.roundedMantissa = r at hr1 hr2 ⊢
  have hk : ∃ k, Format.binary64.targetExponent (totalExponent r e) - e = (k : Int) ∧
      ((k = 0 ∧ r < 2 ^ 53) ∨ (k = 1 ∧ r = 2 ^ 53)) := by
    simp only [Format.targetExponent, totalExponent, Format.mantissaBits, Format.minExponent]
    by_cases h : r = 2 ^ 53
    · subst h; refine ⟨1, ?_, .inr ⟨rfl, rfl⟩⟩; rw [Nat.log2_two_pow]; simp; omega
    · have := (Nat.log2_lt (by omega)).2 (show r < 2 ^ 53 by omega)
      have := (Nat.le_log2 (show r ≠ 0 by omega)).2 (show 2 ^ 52 ≤ r by omega)
      refine ⟨0, ?_, .inl ⟨rfl, by omega⟩⟩; simp; omega
  obtain ⟨k, hk1, hk2⟩ := hk
  simp only [hk1, shiftRight_mantissa]
  rcases hk2 with ⟨rfl, h⟩ | ⟨rfl, rfl⟩
  · simp; omega
  · refine ⟨by decide, by decide, by omega⟩

/-- 正の整数の丸め: 結果は仮数が 53 ビットちょうどの有限の値で、指数は -52 以上（0 にならない）。 -/
theorem round_pos_normal {s : Sign} {n : Nat} (hn : 0 < n) :
    ∃ M E hM, round Format.binary64 s n 0 = .finite s M E hM ∧ 2 ^ 52 ≤ M ∧ M < 2 ^ 53 ∧ -52 ≤ E := by
  have h1 : 2 ^ n.log2 ≤ n := Nat.log2_self_le (by omega)
  have h2 : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  have hT : Format.binary64.targetExponent (totalExponent n 0) = (n.log2 : Int) - 52 := by
    simp only [Format.targetExponent, totalExponent, Format.mantissaBits, Format.minExponent]; simp; omega
  generalize hR : round Format.binary64 s n 0 = R
  simp only [round, decreaseExponent, hT] at hR
  generalize hs0 : (0 - ((n.log2 : Int) - 52)).toNat = s0 at hR
  have hm1 : n <<< s0 = n * 2 ^ s0 := Nat.shiftLeft_eq _ _
  have hlog1 : (n <<< s0).log2 = n.log2 + s0 := by
    rw [hm1]; apply log2_eq_of
    · rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ h1
    · rw [show n.log2 + s0 + 1 = n.log2 + 1 + s0 by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos _)
  have hT1 : Format.binary64.targetExponent (totalExponent (n <<< s0) (0 - (s0 : Int))) = (n.log2 : Int) - 52 := by
    simp only [Format.targetExponent, totalExponent, Format.mantissaBits, Format.minExponent, hlog1]; simp; omega
  simp only [roundWithAccuracy, shiftToTargetExponent, shiftToExponent, hT1] at hR
  -- 1回目のずらしのあとの仮数は 2^52 以上 2^53 未満、指数は L - 52
  have hq : 2 ^ 52 ≤ (ExtendedMantissa.ofMantissaAndAccuracy (n <<< s0) .exact >>>
      ((n.log2 : Int) - 52 - (0 - (s0 : Int))).toNat).mantissa ∧
      (ExtendedMantissa.ofMantissaAndAccuracy (n <<< s0) .exact >>>
      ((n.log2 : Int) - 52 - (0 - (s0 : Int))).toNat).mantissa < 2 ^ 53 := by
    rw [shiftRight_mantissa, hm1]
    by_cases hL : n.log2 ≤ 52
    · have hs : s0 = 52 - n.log2 := by omega
      subst hs
      rw [show ((n.log2 : Int) - 52 - (0 - ((52 - n.log2 : Nat) : Int))).toNat = 0 by omega, Nat.pow_zero, Nat.div_one]
      constructor
      · calc 2 ^ 52 = 2 ^ n.log2 * 2 ^ (52 - n.log2) := by rw [← Nat.pow_add]; congr 1; omega
          _ ≤ _ := Nat.mul_le_mul_right _ h1
      · calc n * 2 ^ (52 - n.log2) < 2 ^ (n.log2 + 1) * 2 ^ (52 - n.log2) := Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos _)
          _ = 2 ^ 53 := by rw [← Nat.pow_add]; congr 1; omega
    · have hs : s0 = 0 := by omega
      subst hs
      rw [show ((n.log2 : Int) - 52 - (0 - ((0 : Nat) : Int))).toNat = n.log2 - 52 by omega, Nat.pow_zero, Nat.mul_one]
      have hp : 2 ^ n.log2 = 2 ^ 52 * 2 ^ (n.log2 - 52) := by rw [← Nat.pow_add]; congr 1; omega
      have hp' : 2 ^ (n.log2 + 1) = 2 ^ 53 * 2 ^ (n.log2 - 52) := by rw [← Nat.pow_add]; congr 1; omega
      exact ⟨(Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (by omega), (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by omega)⟩
  have hb := round_tail_bounds _ _ hq (show -52 ≤ 0 - (s0 : Int) + ((((n.log2 : Int) - 52 - (0 - (s0 : Int))).toNat : Nat) : Int) by omega)
  rcases dite_zf' hR with ⟨h0, -⟩ | ⟨hm, hR⟩
  · omega
  · exact ⟨_, _, hm, hR, hb⟩

/-- 仮数が 53 ビットちょうどで指数が -52 以上の有限の値は、詰めて有限なら、同じ符号の有限の値に戻る（0 にならない）。 -/
theorem pack_normal_unpack {s : Sign} {m : Nat} {e : Int} {hm : 0 < m} (h1 : 2 ^ 52 ≤ m) (h2 : m < 2 ^ 53) (he : -52 ≤ e)
    (hfin : (Float.Model.pack (.finite s m e hm)).isFinite = true) :
    ∃ m' e' hm', (Float.Model.pack (.finite s m e hm)).unpack = .finite s m' e' hm' := by
  by_cases hbig : 972 ≤ e
  · rw [pack_finite_big hbig] at hfin; cases s <;> cases hfin
  have hb : ¬ (2 ^ Float.Model.Format.binary64.exponentBits ≤
      (e + ↑Float.Model.Format.binary64.exponentBias + ↑Float.Model.Format.binary64.mantissaBitsWithoutImplicit).toNat + 1) := by
    simp [Float.Model.Format.exponentBias]; omega
  have hlog : m.log2 + 1 = Float.Model.Format.binary64.mantissaBits := by
    rw [log2_eq_of (k := 52) h1 h2]; rfl
  simp only [Float.Model.unpack, Float.Model.pack, UInt64.toBitVec_ofBitVec, UnpackedFloat.pack, hb, ↓reduceIte, hlog]
  unfold UnpackedFloat.unpack
  simp only [unpackSign_packComponents, unpackExponent_packComponents, unpackMantissa_packComponents]
  have hs : Sign.ofBitVec s.toBitVec = s := by cases s <;> rfl
  rw [hs]
  split
  · rename_i h
    have := congrArg BitVec.toNat h
    simp [Float.Model.Format.exponentBias] at this hb
    omega
  split
  · rename_i h
    have := congrArg BitVec.toNat h
    simp [Float.Model.Format.exponentBias] at this
    omega
  · exact ⟨_, _, by simp, rfl⟩

/-- 0 でない整数を倍精度にした値は、`|n| < 2^1024 - 2^970` なら `n` と同じ符号の有限の値。 -/
theorem ofInt_finite_sign {n : Int} {s : Sign} (hn : n.natAbs < floatIntLimit) (h0 : n ≠ 0)
    (hs : Float.Model.ofInt n = Float.Model.pack (round Format.binary64 s n.natAbs 0)) :
    ∃ m e hm, (Float.Model.ofInt n).unpack = .finite s m e hm := by
  have hfin := ofInt_isFinite_lim hn
  obtain ⟨M, E, hM, hR, h1, h2, he⟩ := round_pos_normal (s := s) (n := n.natAbs) (by omega)
  rw [hs, hR] at hfin ⊢
  exact pack_normal_unpack h1 h2 he hfin

/-- **`0 < d < 2^1024 - 2^970` の Integer `d` を倍精度にした値は正の有限の値**（`PosStep`）。 -/
theorem posStep_intToFloat {d : Int} (hd : 0 < d) (hl : d < floatIntLimit) : PosStep (intToFloat d) :=
  ofInt_finite_sign (by omega) (by omega) (ofInt_pos hd)

/-- **`-(2^1024 - 2^970) < d < 0` の Integer `d` を倍精度にした値は負の有限の値**（`NegStep`）。 -/
theorem negStep_intToFloat {d : Int} (hd : d < 0) (hl : d.natAbs < floatIntLimit) : NegStep (intToFloat d) :=
  ofInt_finite_sign hl (by omega) (ofInt_neg hd)

end SpinelSem
