import SpinelSem.RubyMLemmas

namespace SpinelSem

/-!
# `break` で抜ける while の仕様の証明のための補題（実証: to_s と to_i の往復）

`whileLoop_of_inv`（`RubyMLemmas.lean`）は、本体が毎回成功する while の補題。ここでは、本体が `break` で抜けることもある形を足す。
本体は「成功して不変条件 `P` を保ち、減っていく量 `μ` が減る」か「`break w` で止まって `Q` が成り立つ」のどちらか。
条件が偽で終わるときも `Q` が成り立つ。while の値（nil か w）は使わないことが多いので、結論では値を区別しない。
-/

/-- 上限 `i` の繰り返しについての形。 -/
theorem whileLoop_of_inv_brk {cond body : RubyM Value} {c : Ctx} (P Q : St → Prop) (μ : St → Nat)
    (hstep : ∀ s, P s → ∃ vc s1, cond c s = (.ok vc, s1) ∧
      (vc.truthy = true →
        (∃ v s2, body c s1 = (.ok v, s2) ∧ P s2 ∧ μ s2 < μ s) ∨
        (∃ w s2, body c s1 = (.error (.brk w), s2) ∧ Q s2)) ∧
      (vc.truthy = false → Q s1)) :
    ∀ i s, P s → μ s < i → ∃ w s', whileLoop cond body c i s = (.ok w, s') ∧ Q s'
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | i + 1, s, hp, hμ => by
    obtain ⟨vc, s1, hc, ht, hf⟩ := hstep s hp
    rw [whileLoop_succ, hc, bindO_ok]
    cases hv : vc.truthy
    · exact ⟨.nil, s1, by simp, hf hv⟩
    · rcases ht hv with ⟨v, s2, hb, hp2, hμ2⟩ | ⟨w, s2, hb, hq⟩
      · simp only [ite_true, hb, handleO_ok]
        exact whileLoop_of_inv_brk P Q μ hstep i s2 hp2 (by omega)
      · simp only [ite_true, hb, handleO_brk]
        exact ⟨w, s2, rfl, hq⟩

/-- `generalize hW : whileM _ _ c _ = W` で取り出した while に、`break` を含む不変条件を当てる。 -/
theorem whileM_inv_brk_eq {cond body : RubyM Value} {c : Ctx} {s : St} {W : Outcome Value}
    (hW : whileM cond body c s = W) (P Q : St → Prop) (μ : St → Nat)
    (hstep : ∀ s, P s → ∃ vc s1, cond c s = (.ok vc, s1) ∧
      (vc.truthy = true →
        (∃ v s2, body c s1 = (.ok v, s2) ∧ P s2 ∧ μ s2 < μ s) ∨
        (∃ w s2, body c s1 = (.error (.brk w), s2) ∧ Q s2)) ∧
      (vc.truthy = false → Q s1))
    (hp : P s) (hμ : μ s < c.fuel) : ∃ w s', W = (.ok w, s') ∧ Q s' := by
  obtain ⟨w, s', h, hq⟩ := whileLoop_of_inv_brk P Q μ hstep c.fuel s hp hμ
  exact ⟨w, s', hW ▸ h, hq⟩

end SpinelSem
