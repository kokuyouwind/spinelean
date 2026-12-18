import SpinelSem.BuiltinLemmas
import SpinelSem.ComparableLemmas

/-! # Integer の残りのメソッドの補題（docs/decisions/2026-12-13-int-more.md）

`intSendMore` に足したメソッドを `evalSend` に当てた形（値を返すだけのものは `simp` の集合 `rubym`）と、
`pow(e, m)` のくり返し2乗（`natPowModAux`）が `n ** e % m` を計算すること（`evalSend_pow_mod`）。 -/

namespace SpinelSem

/-- くり返し2乗は `acc * b ^ e % m` を計算する（fuel が e 以上なら）。 -/
theorem natPowModAux_eq {m : Nat} (hm : 0 < m) :
    ∀ fuel b e acc, e ≤ fuel → acc < m → natPowModAux fuel b e m acc = acc * b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he hacc
    have : e = 0 := by omega
    subst this
    simp [natPowModAux, Nat.mod_eq_of_lt hacc]
  | succ k ih =>
    intro b e acc he hacc
    unfold natPowModAux
    by_cases h0 : e = 0
    · subst h0
      simp [Nat.mod_eq_of_lt hacc]
    · simp only [h0, ite_false]
      have hacc' : (if e % 2 = 1 then acc * b % m else acc) < m := by
        split
        · exact Nat.mod_lt _ hm
        · exact hacc
      rw [ih _ _ _ (by omega) hacc']
      have hx : (if e % 2 = 1 then acc * b % m else acc) % m = acc * b ^ (e % 2) % m := by
        split
        · rename_i h1
          rw [h1, Nat.pow_one, Nat.mod_mod]
        · rename_i h1
          have : e % 2 = 0 := by omega
          rw [this, Nat.pow_zero, Nat.mul_one]
      have he2 : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
        conv => lhs; rw [← Nat.div_add_mod e 2]
        rw [Nat.pow_add, Nat.pow_mul, Nat.pow_two]
      rw [Nat.mul_mod, hx, ← Nat.pow_mod, he2, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_comm (b ^ (e % 2))]

/-- `n.pow(e, m)` の余りの部分: `natPowModAux` の結果は `n ^ e` を |m| で割った（0 以上の）余り。 -/
theorem natPowModAux_int {n : Int} {k : Nat} (hk : 0 < k) (e : Nat) :
    ((natPowModAux (e + 1) (n % (k : Int)).toNat e k (1 % k) : Nat) : Int) = n ^ e % (k : Int) := by
  rw [natPowModAux_eq hk _ _ _ _ (by omega) (Nat.mod_lt _ hk)]
  have hk' : (0 : Int) < k := by omega
  have hnn : 0 ≤ n % (k : Int) := Int.emod_nonneg _ (by omega)
  rw [Int.natCast_emod, Int.natCast_mul, Int.natCast_pow, Int.toNat_of_nonneg hnn, Int.natCast_emod, Int.natCast_one]
  rw [Int.mul_emod, Int.emod_emod_of_dvd _ (Int.dvd_refl _), ← Int.mul_emod]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, Int.mul_emod, ih, ← Int.mul_emod, Int.mul_emod _ (n % (k : Int)),
      Int.emod_emod_of_dvd _ (Int.dvd_refl _), ← Int.mul_emod]

section Send
variable {m : IntMode}

@[rubym] theorem evalSend_int_ord (n : Int) : evalSend m (.int n) "ord" [] = .ok (.int n) := rfl
@[rubym] theorem evalSend_int_to_int (n : Int) : evalSend m (.int n) "to_int" [] = .ok (.int n) := rfl
@[rubym] theorem evalSend_int_numerator (n : Int) : evalSend m (.int n) "numerator" [] = .ok (.int n) := rfl
@[rubym] theorem evalSend_int_denominator (n : Int) : evalSend m (.int n) "denominator" [] = .ok (.int 1) := rfl
@[rubym] theorem evalSend_int_real_p (n : Int) : evalSend m (.int n) "real?" [] = .ok (.bool true) := rfl
@[rubym] theorem evalSend_int_imag (n : Int) : evalSend m (.int n) "imag" [] = .ok (.int 0) := rfl
@[rubym] theorem evalSend_int_eql (n k : Int) : evalSend m (.int n) "eql?" [.int k] = .ok (.bool (decide (n = k))) := rfl

/-- `n.next`（結果が範囲に収まるとき）。 -/
theorem evalSend_int_next {n : Int} (h : Fits m (n + 1)) : evalSend m (.int n) "next" [] = .ok (.int (n + 1)) :=
  checkArgs_of_fits h "+" _
/-- `n.abs2`（結果が範囲に収まるとき）。 -/
theorem evalSend_int_abs2 {n : Int} (h : Fits m (n * n)) : evalSend m (.int n) "abs2" [] = .ok (.int (n * n)) :=
  checkArgs_of_fits h "*" _

theorem numCmpE_int (x y : Int) : numCmpE m (.int x) (.int y) = .ok (cmpI x y) := by
  simp [numCmpE, spaceship_int]

/-- `n.clamp(lo, hi)`（Integer の端、lo ≤ hi）: 端の間に収めた値。 -/
theorem evalSend_int_clamp (n lo hi : Int) (h : lo ≤ hi) :
    evalSend m (.int n) "clamp" [.int lo, .int hi] = .ok (.int (max lo (min n hi))) := by
  show numClampE m (.int n) (.int lo) (.int hi) = _
  have h0 : ¬0 < cmpI lo hi := by rw [cmpI_pos]; omega
  simp only [numClampE, numCmpE_int, h0, bind, Except.bind, pure, Except.pure, Bool.and_self, ite_true, ite_false]
  by_cases a1 : n = lo
  · simp only [cmpI_zero.2 a1, ite_true]; congr 2; omega
  · simp only [mt cmpI_zero.1 a1, ite_false]
    by_cases a2 : n < lo
    · simp only [cmpI_neg.2 a2, ite_true]; congr 2; omega
    · simp only [mt cmpI_neg.1 a2, ite_false]
      by_cases a3 : hi < n
      · simp only [cmpI_pos.2 a3, ite_true]; congr 2; omega
      · simp only [mt cmpI_pos.1 a3, ite_false]; congr 2; omega

/-- `n.between?(lo, hi)`（Integer の端）。 -/
theorem evalSend_int_between (n lo hi : Int) :
    evalSend m (.int n) "between?" [.int lo, .int hi] = .ok (.bool (decide (lo ≤ n ∧ n ≤ hi))) := by
  show numBetweenE m (.int n) (.int lo) (.int hi) = _
  simp only [numBetweenE, numCmpE_int, bind, Except.bind, pure, Except.pure]
  by_cases a2 : n < lo
  · simp only [cmpI_neg.2 a2, ite_true]; simp; omega
  · simp only [mt cmpI_neg.1 a2, ite_false]
    have : cmpI n hi ≤ 0 ↔ n ≤ hi := by rw [← Int.not_lt, cmpI_pos]; omega
    simp only [Except.ok.injEq, Value.bool.injEq, decide_eq_decide, this]; omega

end Send

/-- **`n.pow(e, m)` は `n ** e % m`**（e が 0 以上、m が 0 でなければ。`%` は Ruby の床除算の余り `Int.fmod` で、符号は m と同じ）。
くり返し2乗で大きな `n ** e` を作らずに計算しても、定義どおりの値になる。 -/
theorem intPowModE_eq (n e m : Int) (he : 0 ≤ e) (hm : m ≠ 0) :
    intPowModE n (.int e) (.int m) = .ok (.int ((n ^ e.toNat).fmod m)) := by
  have hk : 0 < m.natAbs := by omega
  simp only [intPowModE, show ¬e < 0 by omega, hm, ite_false]
  rw [natPowModAux_int hk, Int.fmod_eq_emod]
  have habs : n ^ e.toNat % (m.natAbs : Int) = n ^ e.toNat % m := by
    rcases Int.natAbs_eq m with h | h
    · rw [← h]
    · conv => rhs; rw [h, Int.emod_neg]
  rw [habs]
  simp only [Int.dvd_iff_emod_eq_zero]
  by_cases hneg : m < 0
  · by_cases h0 : n ^ e.toNat % m = 0
    · simp [h0]
    · simp [hneg, h0, show ¬0 ≤ m by omega]
  · simp [hneg, show 0 ≤ m by omega]

/-- `n.pow(e, k)` を `evalSend` に当てた形（CRuby モードでも Spinel モードでも同じ）。 -/
theorem evalSend_pow_mod (m : IntMode) (n e k : Int) (he : 0 ≤ e) (hk : k ≠ 0) :
    evalSend m (.int n) "pow" [.int e, .int k] = .ok (.int ((n ^ e.toNat).fmod k)) :=
  intPowModE_eq n e k he hk

end SpinelSem
