import SpinelSem.DoWhileLemmas

/-!
# `next` と `break` を使う `begin ... end while` の不変条件

docs/decisions/2026-12-11-do-while-value.md。`doWhileM_of_inv`（`DoWhileLemmas`）は本体が毎回成功する形で、値は nil に決まっていた。
`x = (begin ... end while c)` のように値を使う形では、本体が `break w` で抜けたときの値 `w` を言いたい。

- `doWhileLoop_of_inv_next`: 不変条件は本体の直前の状態に置く。本体の1回が「成功するか `next` で抜けて、続く条件の計算が成功し、
  真なら不変条件 `P` を保ち減っていく量 `μ` が減り、偽なら `Q nil`」か「`break w` で抜けて `Q w`」のどちらかなら、
  繰り返しは値 `w` で終わり `Q w` が成り立つ
- `doWhileM_inv_next_eq`: `generalize hW : doWhileM _ _ c _ = W` で取り出した `begin ... end while` に当てる形
-/

namespace SpinelSem

/-- 本体の1回の約束（`begin ... end while` 用。不変条件は本体の直前の状態）。 -/
def DoWhileStep (body cond : RubyM Value) (c : Ctx) (P : St → Prop) (Q : Value → St → Prop) (μ : St → Nat) : Prop :=
  ∀ s, P s →
    (∃ v s1, (body c s = (.ok v, s1) ∨ body c s = (.error (.next v), s1)) ∧ ∃ vc s2, cond c s1 = (.ok vc, s2) ∧
      (vc.truthy = true → P s2 ∧ μ s2 < μ s) ∧ (vc.truthy = false → Q .nil s2)) ∨
    (∃ w s1, body c s = (.error (.brk w), s1) ∧ Q w s1)

/-- **`next` と `break` を使う `begin ... end while` の不変条件**（上限 `i` の繰り返し）。 -/
theorem doWhileLoop_of_inv_next {cond body : RubyM Value} {c : Ctx} (P : St → Prop) (Q : Value → St → Prop) (μ : St → Nat)
    (hstep : DoWhileStep body cond c P Q μ) :
    ∀ i s, P s → μ s < i →
      ∃ w s', handleO (body c s) (fun _ s1 => whileLoop cond body c i s1) (fun v s1 => (.ok v, s1)) = (.ok w, s') ∧ Q w s'
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | i + 1, s, hp, hμ => by
    rcases hstep s hp with ⟨v, s1, hb, vc, s2, hc, ht, hf⟩ | ⟨w, s1, hb, hq⟩
    · have hw : handleO (body c s) (fun _ s1 => whileLoop cond body c (i + 1) s1) (fun v s1 => (.ok v, s1)) =
          whileLoop cond body c (i + 1) s1 := by
        rcases hb with hb | hb <;> rw [hb] <;> rfl
      rw [hw, whileLoop_succ, hc, bindO_ok]
      cases hv : vc.truthy
      · exact ⟨.nil, s2, by simp, hf hv⟩
      · obtain ⟨hp2, hμ2⟩ := ht hv
        simp only [ite_true]
        exact doWhileLoop_of_inv_next P Q μ hstep i s2 hp2 (by omega)
    · rw [hb, handleO_brk]
      exact ⟨w, s1, rfl, hq⟩

/-- `generalize hW : doWhileM _ _ c _ = W` で取り出した `begin ... end while` に、`next` と `break` を含む不変条件を当てる。
本体の直前の状態で `P` が成り立ち、`μ` が文脈の fuel より小さければ、値 `w` で終わり `Q w` が成り立つ。 -/
theorem doWhileM_inv_next_eq {cond body : RubyM Value} {c : Ctx} {s : St} {W : Outcome Value}
    (hW : doWhileM body cond c s = W) (P : St → Prop) (Q : Value → St → Prop) (μ : St → Nat)
    (hstep : DoWhileStep body cond c P Q μ) (hp : P s) (hμ : μ s < c.fuel) : ∃ w s', W = (.ok w, s') ∧ Q w s' := by
  obtain ⟨w, s', h, hq⟩ := doWhileLoop_of_inv_next P Q μ hstep c.fuel s hp hμ
  exact ⟨w, s', hW ▸ h, hq⟩

end SpinelSem
