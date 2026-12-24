import SpinelSem.BuiltinLemmas

/-!
# Integer のビット演算の補題

docs/decisions/2026-12-11-int-bits.md。`intSendMore` のビット演算（`&`・`|`・`^`・`<<`・`>>`・`[]`・`bit_length`・
`allbits?`・`anybits?`・`nobits?`）を `evalSend` に当てた形と、`IntBitOps.lean` の関数の性質（ずらすのは 2 の累乗の掛け算・
床除算、`x & (2^k - 1)` は余り、`^` で2回 xor すると戻る、`bit_length` の上下の界）。値を返すだけのものは `simp` の集合 `rubym` に入れる。
-/

namespace SpinelSem

section Send
variable {m : IntMode}

@[rubym] theorem evalSend_int_and (a b : Int) : evalSend m (.int a) "&" [.int b] = .ok (.int (intAnd a b)) := rfl
@[rubym] theorem evalSend_int_or (a b : Int) : evalSend m (.int a) "|" [.int b] = .ok (.int (intOr a b)) := rfl
@[rubym] theorem evalSend_int_xor (a b : Int) : evalSend m (.int a) "^" [.int b] = .ok (.int (intXor a b)) := rfl
@[rubym] theorem evalSend_int_bit (a i : Int) : evalSend m (.int a) "[]" [.int i] = .ok (.int (intBit a i)) := rfl
@[rubym] theorem evalSend_int_bit_length (a : Int) :
    evalSend m (.int a) "bit_length" [] = .ok (.int (intBitLength a)) := rfl
@[rubym] theorem evalSend_int_allbits (a b : Int) :
    evalSend m (.int a) "allbits?" [.int b] = .ok (.bool (intAnd a b == b)) := rfl
@[rubym] theorem evalSend_int_anybits (a b : Int) :
    evalSend m (.int a) "anybits?" [.int b] = .ok (.bool (intAnd a b != 0)) := rfl
@[rubym] theorem evalSend_int_nobits (a b : Int) :
    evalSend m (.int a) "nobits?" [.int b] = .ok (.bool (intAnd a b == 0)) := rfl

/-- 0 でない数を 64 桁以上左へずらすと int64 に収まらない。 -/
theorem not_fits64_mul_pow {a : Int} {k : Nat} (ha : a ≠ 0) (hk : 64 ≤ k) :
    ¬ (int64Min ≤ a * 2 ^ k ∧ a * 2 ^ k ≤ int64Max) := by
  have hp : (2 : Int) ^ 64 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (n := 2) (by omega) hk
    exact_mod_cast this
  have h64 : (2 : Int) ^ 64 = 18446744073709551616 := by decide
  have hpos : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)
  simp only [int64Min, int64Max]
  intro ⟨h0, h1⟩
  rcases Int.lt_or_gt_of_ne ha with hn | hp'
  · have : a * 2 ^ k ≤ -(2 ^ k) := by
      have := Int.mul_le_mul_of_nonneg_right (show a ≤ -1 by omega) (Int.le_of_lt hpos)
      simpa using this
    omega
  · have : 2 ^ k ≤ a * 2 ^ k := by
      have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) (Int.le_of_lt hpos)
      simpa using this
    omega

/-- `a << k`（0 以上 2^30 以下の k、結果が範囲に収まるとき）: `a * 2^k`。 -/
theorem evalSend_int_shl {a : Int} {k : Nat} (h : Fits m (a * 2 ^ k)) (hk30 : k ≤ 1073741824 := by omega) :
    evalSend m (.int a) "<<" [.int k] = .ok (.int (a * 2 ^ k)) := by
  show intShiftE m "<<" a k = _
  unfold intShiftE intShift
  by_cases hk : (k : Int) ≤ 0
  · have : k = 0 := by omega
    subst this; simp
  · have hk' : (0 : Int) ≤ k := by omega
    simp only [hk, ite_false, hk', ite_true, Int.toNat_natCast, Int.shiftLeft_eq]
    by_cases hs : m = .spinel ∧ inInt64 a = true ∧ a ≠ 0 ∧ 64 ≤ (k : Int)
    · exfalso
      rcases h with h | h
      · rw [hs.1] at h; cases h
      · exact not_fits64_mul_pow hs.2.2.1 (by omega) h
    · have he : intShlErr? a k = none := by
        rw [intShlErr?, ite_eq_left]
        exact .inl (by omega)
      simp only [hs, ite_false, he, show ¬ ("<<" = ">>") by decide, false_and, and_false]
      split
      · next ha => subst ha; simp
      · exact checkArgs_of_fits h "<<" _

/-- `a >> k`（0 以上の k）: 2^k での床除算（あふれない）。 -/
theorem evalSend_int_shr (a : Int) (k : Nat) :
    evalSend m (.int a) ">>" [.int k] = .ok (.int (a / 2 ^ k)) := by
  show intShiftE m ">>" a (-k) = _
  unfold intShiftE intShift
  by_cases hk : k = 0
  · subst hk; simp
  · have h1 : -(k : Int) ≤ 0 := by omega
    have h2 : ¬ (0 : Int) ≤ -(k : Int) := by omega
    simp only [h1, ite_true, h2, ite_false, Int.neg_neg, Int.toNat_natCast, Int.shiftRight_eq_div_pow]
    norm_cast

end Send

/-! ## 仕様に使う性質 -/

/-- `x & (P - 1)`（`&&& (P - 1)` が P での余りになる P）は P での余り（負の x でも、`Int.emod` は 0 以上）。 -/
theorem intAnd_mask (x : Int) {P : Nat} (hP : 0 < P) (hmask : ∀ n : Nat, n &&& (P - 1) = n % P) :
    intAnd x ((P : Int) - 1) = x % P := by
  have hc : (P : Int) - 1 = Int.ofNat (P - 1) := by simp only [Int.ofNat_eq_natCast]; omega
  rw [hc]
  cases x with
  | ofNat n =>
    simp only [intAnd, hmask, Int.ofNat_eq_natCast, Int.natCast_emod]
  | negSucc n =>
    simp only [intAnd, natAndNot]
    rw [Nat.and_comm, hmask, Int.negSucc_emod n (by omega), ← Int.natCast_emod]
    have hlt : n % P < P := Nat.mod_lt _ hP
    simp only [Int.ofNat_eq_natCast]
    omega

/-- `x & (2^k - 1)` は 2^k での余り。 -/
theorem intAnd_pow_sub_one (x : Int) (k : Nat) : intAnd x (2 ^ k - 1) = x % 2 ^ k := by
  have h := intAnd_mask x (P := 2 ^ k) (Nat.pow_pos (by decide)) (fun n => Nat.and_two_pow_sub_one_eq_mod n k)
  push_cast at h
  exact h

theorem intXor_comm (a b : Int) : intXor a b = intXor b a := by
  cases a <;> cases b <;> simp [intXor, Nat.xor_comm]

/-- 同じ数で2回 xor すると戻る。 -/
theorem intXor_cancel_right (a b : Int) : intXor (intXor a b) b = a := by
  cases a <;> cases b <;> simp [intXor, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- 0 より大きい x のビットの数 L は `2^(L-1) ≤ x < 2^L` を満たす。 -/
theorem intBitLength_pos {x : Int} (hx : 0 < x) :
    2 ^ (intBitLength x - 1) ≤ x ∧ x < 2 ^ intBitLength x ∧ 0 < intBitLength x := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, x = n := ⟨x.toNat, by omega⟩
  have hn : n ≠ 0 := by omega
  show 2 ^ (natBitLength n - 1) ≤ (n : Int) ∧ (n : Int) < 2 ^ natBitLength n ∧ 0 < natBitLength n
  simp only [natBitLength, hn, ite_false, Nat.add_sub_cancel]
  refine ⟨?_, ?_, by omega⟩
  · exact_mod_cast Nat.log2_self_le hn
  · exact_mod_cast Nat.lt_log2_self

end SpinelSem
