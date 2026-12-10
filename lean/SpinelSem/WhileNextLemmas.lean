import SpinelSem.WhileBreakLemmas

/-!
# `next` と `break` を使う while の不変条件

docs/decisions/2026-12-11-while-next.md。`whileLoop_of_inv`（`RubyMLemmas`）は本体が毎回成功する while の補題で、
`whileLoop_of_inv_brk`（`WhileBreakLemmas`）は本体が `break` で抜けることもある形。どちらも、本体を途中で切り上げる `next` を
使う while には使えなかった。意味論の while は、本体の `next v` を成功と同じに扱って次の回へ進む（`whileLoop`）。

- `whileLoop_of_inv_next`: 本体の1回が「成功するか `next` で抜けて不変条件 `P` を保ち、減っていく量 `μ` が減る」か「`break w` で
  抜けて `Q w` が成り立つ」のどちらかで、条件が偽になったときは `Q nil` が成り立つなら、while は値 `w` で終わり `Q w` が成り立つ。
  `whileLoop_of_inv_brk` と違い、`Q` は while の値も受ける
- `whileM_inv_next_eq`: `generalize hW : whileM _ _ c _ = W` で取り出した while に当てる形
-/

namespace SpinelSem

/-- **`next` と `break` を使う while の不変条件**（上限 `i` の繰り返し）。 -/
theorem whileLoop_of_inv_next {cond body : RubyM Value} {c : Ctx} (P : St → Prop) (Q : Value → St → Prop) (μ : St → Nat)
    (hstep : ∀ s, P s → ∃ vc s1, cond c s = (.ok vc, s1) ∧
      (vc.truthy = true →
        (∃ v s2, (body c s1 = (.ok v, s2) ∨ body c s1 = (.error (.next v), s2)) ∧ P s2 ∧ μ s2 < μ s) ∨
        (∃ w s2, body c s1 = (.error (.brk w), s2) ∧ Q w s2)) ∧
      (vc.truthy = false → Q .nil s1)) :
    ∀ i s, P s → μ s < i → ∃ w s', whileLoop cond body c i s = (.ok w, s') ∧ Q w s'
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | i + 1, s, hp, hμ => by
    obtain ⟨vc, s1, hc, ht, hf⟩ := hstep s hp
    rw [whileLoop_succ, hc, bindO_ok]
    cases hv : vc.truthy
    · exact ⟨.nil, s1, by simp, hf hv⟩
    · rcases ht hv with ⟨v, s2, hb | hb, hp2, hμ2⟩ | ⟨w, s2, hb, hq⟩
      · simp only [ite_true, hb, handleO_ok]
        exact whileLoop_of_inv_next P Q μ hstep i s2 hp2 (by omega)
      · simp only [ite_true, hb, handleO_next]
        exact whileLoop_of_inv_next P Q μ hstep i s2 hp2 (by omega)
      · simp only [ite_true, hb, handleO_brk]
        exact ⟨w, s2, rfl, hq⟩

/-- `generalize hW : whileM _ _ c _ = W` で取り出した while に、`next` と `break` を含む不変条件を当てる。 -/
theorem whileM_inv_next_eq {cond body : RubyM Value} {c : Ctx} {s : St} {W : Outcome Value}
    (hW : whileM cond body c s = W) (P : St → Prop) (Q : Value → St → Prop) (μ : St → Nat)
    (hstep : ∀ s, P s → ∃ vc s1, cond c s = (.ok vc, s1) ∧
      (vc.truthy = true →
        (∃ v s2, (body c s1 = (.ok v, s2) ∨ body c s1 = (.error (.next v), s2)) ∧ P s2 ∧ μ s2 < μ s) ∨
        (∃ w s2, body c s1 = (.error (.brk w), s2) ∧ Q w s2)) ∧
      (vc.truthy = false → Q .nil s1))
    (hp : P s) (hμ : μ s < c.fuel) : ∃ w s', W = (.ok w, s') ∧ Q w s' := by
  obtain ⟨w, s', h, hq⟩ := whileLoop_of_inv_next P Q μ hstep c.fuel s hp hμ
  exact ⟨w, s', hW ▸ h, hq⟩

end SpinelSem
