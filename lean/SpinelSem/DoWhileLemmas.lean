import SpinelSem.BlockReturnLemmas

namespace SpinelSem

/-!
# `begin ... end while` の仕様の証明のための補題（BalasRuby 段階15）

docs/decisions/2026-12-01-do-while-round15.md。

`doWhileM body cond` は、本体を1回実行してから `whileLoop cond body` に入る。不変条件は「本体を実行する直前の状態」に置く:
本体が成功して、続く条件の計算が成功し、真なら次の本体の直前の状態として不変条件を保ち（減っていく量 `μ` が減る）、
偽なら `Q` が成り立つ。ふつうの while の補題（`whileLoop_of_inv`）とは、本体と条件の順番が入れ替わっている。
-/

/-- `doWhileM` を状態を渡した形にする。 -/
theorem doWhileM_run (body cond : RubyM Value) (c : Ctx) (st : St) :
    doWhileM body cond c st =
      handleO (body c st) (fun _ st1 => whileLoop cond body c c.fuel st1) (fun v st1 => (.ok v, st1)) := rfl

/-- 本体が成功したら、そのあとは `while cond do body end` と同じ。 -/
theorem doWhileM_of_body_ok {body cond : RubyM Value} {c : Ctx} {st st1 : St} {v : Value}
    (h : body c st = (.ok v, st1)) : doWhileM body cond c st = whileLoop cond body c c.fuel st1 := by
  simp [doWhileM_run, h]

/-- 上限 `i` の繰り返しについての形（`doWhileM_of_inv` の中身）。 -/
theorem doWhileLoop_of_inv {cond body : RubyM Value} {c : Ctx} (P Q : St → Prop) (μ : St → Nat)
    (hstep : ∀ s, P s → ∃ v s1, body c s = (.ok v, s1) ∧ ∃ vc s2, cond c s1 = (.ok vc, s2) ∧
      (vc.truthy = true → P s2 ∧ μ s2 < μ s) ∧ (vc.truthy = false → Q s2)) :
    ∀ i s, P s → μ s < i →
      ∃ s', handleO (body c s) (fun _ s1 => whileLoop cond body c i s1) (fun v s1 => (.ok v, s1)) = (.ok .nil, s') ∧ Q s'
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | i + 1, s, hp, hμ => by
    obtain ⟨v, s1, hb, vc, s2, hc, ht, hf⟩ := hstep s hp
    rw [hb, handleO_ok, whileLoop_succ, hc, bindO_ok]
    cases hv : vc.truthy
    · exact ⟨s2, by simp, hf hv⟩
    · obtain ⟨hp2, hμ2⟩ := ht hv
      simp only [ite_true]
      exact doWhileLoop_of_inv P Q μ hstep i s2 hp2 (by omega)

/-- **`begin ... end while` の不変条件**: 本体の直前の状態で `P` が成り立ち、`μ` が文脈の fuel より小さければ、
nil を返して `Q` が成り立つ状態で終わる。 -/
theorem doWhileM_of_inv {cond body : RubyM Value} {c : Ctx} (P Q : St → Prop) (μ : St → Nat)
    (hstep : ∀ s, P s → ∃ v s1, body c s = (.ok v, s1) ∧ ∃ vc s2, cond c s1 = (.ok vc, s2) ∧
      (vc.truthy = true → P s2 ∧ μ s2 < μ s) ∧ (vc.truthy = false → Q s2))
    {s : St} (hp : P s) (hμ : μ s < c.fuel) :
    ∃ s', doWhileM body cond c s = (.ok .nil, s') ∧ Q s' :=
  doWhileLoop_of_inv P Q μ hstep c.fuel s hp hμ

/-- `generalize hW : doWhileM _ _ c _ = W` で取り出した `begin ... end while` に、不変条件を当てる。 -/
theorem doWhileM_inv_eq {cond body : RubyM Value} {c : Ctx} {s : St} {W : Outcome Value}
    (hW : doWhileM body cond c s = W) (P Q : St → Prop) (μ : St → Nat)
    (hstep : ∀ s, P s → ∃ v s1, body c s = (.ok v, s1) ∧ ∃ vc s2, cond c s1 = (.ok vc, s2) ∧
      (vc.truthy = true → P s2 ∧ μ s2 < μ s) ∧ (vc.truthy = false → Q s2))
    (hp : P s) (hμ : μ s < c.fuel) : ∃ s', W = (.ok .nil, s') ∧ Q s' := by
  obtain ⟨s', h, hq⟩ := doWhileM_of_inv P Q μ hstep hp hμ
  exact ⟨s', hW ▸ h, hq⟩

/-- 本体が `break v` で止まれば、`begin ... end while` は値 v で終わる。 -/
theorem doWhileM_of_body_brk {body cond : RubyM Value} {c : Ctx} {st st1 : St} {v : Value}
    (h : body c st = (.error (.brk v), st1)) : doWhileM body cond c st = (.ok v, st1) := by
  simp [doWhileM_run, h]

/-- 条件がはじめから偽でも、本体はちょうど1回実行される（本体が成功し、条件が偽なら、その状態で nil）。 -/
theorem doWhileM_once {body cond : RubyM Value} {c : Ctx} {st st1 st2 : St} {v vc : Value}
    (hb : body c st = (.ok v, st1)) (hc : cond c st1 = (.ok vc, st2)) (hf : vc.truthy = false) (hfuel : 0 < c.fuel) :
    doWhileM body cond c st = (.ok .nil, st2) := by
  rw [doWhileM_of_body_ok hb]
  obtain ⟨i, hi⟩ : ∃ i, c.fuel = i + 1 := ⟨c.fuel - 1, by omega⟩
  rw [hi, whileLoop_succ, hc, bindO_ok]
  simp [hf]

end SpinelSem
