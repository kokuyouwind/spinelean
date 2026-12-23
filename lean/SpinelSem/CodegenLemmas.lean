import SpinelSem.Codegen

namespace SpinelSem.DSL

open SpinelSem (IntMode Methods St eval evalLit evalBinOp intBinOp liftE inInt64 binopO)

/-!
# コード生成器の正しさのための補題（主張に依存しない部分）

式のレベルで「生成した Ruby の式を評価すると、モデルの値になる」ことを、
CRuby / Spinel の両モードでまとめて示す。モードごとの違いは `chkM` に閉じ込める。
-/

mutual
/-- モードつきのモデル。CRuby なら `some (denote ..)`、Spinel なら `denoteChecked` と同じ。 -/
def IExpr.denoteM (m : IntMode) (ρ : Env) (r : Int) : IExpr → Option Int
  | .lit n => chkM m n
  | .var x => some (ρ.get x)
  | .add a b => do chkM m ((← a.denoteM m ρ r) + (← b.denoteM m ρ r))
  | .sub a b => do chkM m ((← a.denoteM m ρ r) - (← b.denoteM m ρ r))
  | .mul a b => do chkM m ((← a.denoteM m ρ r) * (← b.denoteM m ρ r))
  | .ite c t e => do if (← c.denoteM m ρ r) then t.denoteM m ρ r else e.denoteM m ρ r
  | .recur => some r

def BExpr.denoteM (m : IntMode) (ρ : Env) (r : Int) : BExpr → Option Bool
  | .lt a b => do pure (decide ((← a.denoteM m ρ r) < (← b.denoteM m ρ r)))
  | .le a b => do pure (decide ((← a.denoteM m ρ r) ≤ (← b.denoteM m ρ r)))
  | .eq a b => do pure (decide ((← a.denoteM m ρ r) = (← b.denoteM m ρ r)))
end

theorem chkM_some {m : IntMode} {n v : Int} (h : chkM m n = some v) : v = n := by
  cases m <;> simp [chkM, chk] at h <;> (try split at h) <;> simp_all

theorem check_of_chkM {m : IntMode} {n v : Int} (h : chkM m n = some v) (op : String) :
    m.check op n = .ok (.int v) := by
  cases m <;> simp [chkM, chk, IntMode.check] at h ⊢
  · exact h
  · obtain ⟨h1, rfl⟩ := h; simp [h1]

theorem checkArgs_of_chkM {m : IntMode} {n v : Int} (h : chkM m n = some v) (op : String) (args : List Int) :
    m.checkArgs op args n = .ok (.int v) := by
  cases m
  · exact (checkArgs_cruby op args n).trans ((check_cruby op n).symm.trans (check_of_chkM h op))
  · rw [checkArgs_spinel]
    split
    · exact check_of_chkM h op
    · rw [chkM_some h]

theorem evalLit_of_chkM {m : IntMode} {n v : Int} (h : chkM m n = some v) :
    evalLit m n = .ok (.int v) := by
  rw [chkM_some h]; cases m <;> rfl

mutual
theorem IExpr.denoteM_spinel (ρ : Env) (r : Int) :
    (e : IExpr) → e.denoteM .spinel ρ r = e.denoteChecked ρ r
  | .lit _ => rfl
  | .var _ => rfl
  | .add a b | .sub a b | .mul a b => by
    simp only [IExpr.denoteM, IExpr.denoteChecked, a.denoteM_spinel ρ r, b.denoteM_spinel ρ r]; rfl
  | .ite c t e => by
    simp only [IExpr.denoteM, IExpr.denoteChecked, c.denoteM_spinel ρ r, t.denoteM_spinel ρ r,
      e.denoteM_spinel ρ r]
  | .recur => rfl

theorem BExpr.denoteM_spinel (ρ : Env) (r : Int) :
    (c : BExpr) → c.denoteM .spinel ρ r = c.denoteChecked ρ r
  | .lt a b | .le a b | .eq a b => by
    simp only [BExpr.denoteM, BExpr.denoteChecked, a.denoteM_spinel ρ r, b.denoteM_spinel ρ r]
end

mutual
theorem IExpr.denoteM_cruby (ρ : Env) (r : Int) :
    (e : IExpr) → e.denoteM .cruby ρ r = some (e.denote ρ r)
  | .lit _ => rfl
  | .var _ => rfl
  | .add a b | .sub a b | .mul a b => by
    simp [IExpr.denoteM, IExpr.denote, a.denoteM_cruby ρ r, b.denoteM_cruby ρ r, chkM]
  | .ite c t e => by
    simp only [IExpr.denoteM, IExpr.denote, c.denoteM_cruby ρ r, t.denoteM_cruby ρ r,
      e.denoteM_cruby ρ r]
    split <;> simp_all
  | .recur => rfl

theorem BExpr.denoteM_cruby (ρ : Env) (r : Int) :
    (c : BExpr) → c.denoteM .cruby ρ r = some (c.denote ρ r)
  | .lt a b | .le a b | .eq a b => by
    simp [BExpr.denoteM, BExpr.denote, a.denoteM_cruby ρ r, b.denoteM_cruby ρ r]
end

mutual
/-- 生成した式の評価はモデルの値になり、状態を変えない。
`recur` の位置に置いた式 `rE` が `r` に評価されることを仮定する（`recur` を含む式のときだけ）。 -/
theorem IExpr.eval_toExpr (m : IntMode) (ms : Methods) (st : St) (ρ : Env) (r : Int) (rE : Expr) :
    (e : IExpr) → (v : Int) →
    (∀ x ∈ e.vars, st.env.lookup x = .int (ρ.get x)) →
    (e.hasRec = true → ∃ M, ∀ fuel, M ≤ fuel → eval m ms fuel rE st = (.ok (.int r), st)) →
    e.denoteM m ρ r = some v →
    ∃ N, ∀ fuel, N ≤ fuel → eval m ms fuel (e.toExpr rE) st = (.ok (.int v), st)
  | .lit n, v, _, _, hv => ⟨1, fun fuel hf => by
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    simp [IExpr.toExpr, eval, chkM_some hv]⟩
  | .var x, v, hρ, _, hv => ⟨1, fun fuel hf => by
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    simp only [IExpr.denoteM, Option.some.injEq] at hv
    subst hv
    simp [IExpr.toExpr, eval, hρ x (by simp [IExpr.vars])]⟩
  | .add a b, v, hρ, hr, hv => by
    simp only [IExpr.denoteM, bind, Option.bind_eq_some_iff] at hv
    obtain ⟨va, ha, vb, hb, hv⟩ := hv
    obtain ⟨Na, hNa⟩ := a.eval_toExpr m ms st ρ r rE va
      (fun x hx => hρ x (by simp [IExpr.vars, hx])) (fun h => hr (by simp [IExpr.hasRec, h])) ha
    obtain ⟨Nb, hNb⟩ := b.eval_toExpr m ms st ρ r rE vb
      (fun x hx => hρ x (by simp [IExpr.vars, hx])) (fun h => hr (by simp [IExpr.hasRec, h])) hb
    refine ⟨max Na Nb + 1, fun fuel hf => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    simp only [IExpr.toExpr, eval, hNa k (by omega), hNb k (by omega)]
    simp [SpinelSem.binopO, liftE, evalBinOp, intBinOp, checkArgs_of_chkM hv]
  | .sub a b, v, hρ, hr, hv => by
    simp only [IExpr.denoteM, bind, Option.bind_eq_some_iff] at hv
    obtain ⟨va, ha, vb, hb, hv⟩ := hv
    obtain ⟨Na, hNa⟩ := a.eval_toExpr m ms st ρ r rE va
      (fun x hx => hρ x (by simp [IExpr.vars, hx])) (fun h => hr (by simp [IExpr.hasRec, h])) ha
    obtain ⟨Nb, hNb⟩ := b.eval_toExpr m ms st ρ r rE vb
      (fun x hx => hρ x (by simp [IExpr.vars, hx])) (fun h => hr (by simp [IExpr.hasRec, h])) hb
    refine ⟨max Na Nb + 1, fun fuel hf => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    simp only [IExpr.toExpr, eval, hNa k (by omega), hNb k (by omega)]
    simp [SpinelSem.binopO, liftE, evalBinOp, intBinOp, checkArgs_of_chkM hv]
  | .mul a b, v, hρ, hr, hv => by
    simp only [IExpr.denoteM, bind, Option.bind_eq_some_iff] at hv
    obtain ⟨va, ha, vb, hb, hv⟩ := hv
    obtain ⟨Na, hNa⟩ := a.eval_toExpr m ms st ρ r rE va
      (fun x hx => hρ x (by simp [IExpr.vars, hx])) (fun h => hr (by simp [IExpr.hasRec, h])) ha
    obtain ⟨Nb, hNb⟩ := b.eval_toExpr m ms st ρ r rE vb
      (fun x hx => hρ x (by simp [IExpr.vars, hx])) (fun h => hr (by simp [IExpr.hasRec, h])) hb
    refine ⟨max Na Nb + 1, fun fuel hf => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    simp only [IExpr.toExpr, eval, hNa k (by omega), hNb k (by omega)]
    simp [SpinelSem.binopO, liftE, evalBinOp, intBinOp, checkArgs_of_chkM hv]
  | .ite c t e, v, hρ, hr, hv => by
    simp only [IExpr.denoteM, bind, Option.bind_eq_some_iff] at hv
    obtain ⟨bc, hc, hv⟩ := hv
    obtain ⟨Nc, hNc⟩ := c.eval_toExpr m ms st ρ r rE bc
      (fun x hx => hρ x (by simp [IExpr.vars, hx])) (fun h => hr (by simp [IExpr.hasRec, h])) hc
    cases bc with
    | true =>
      obtain ⟨Nt, hNt⟩ := t.eval_toExpr m ms st ρ r rE v
        (fun x hx => hρ x (by simp [IExpr.vars, hx])) (fun h => hr (by simp [IExpr.hasRec, h])) (by simpa using hv)
      refine ⟨max Nc Nt + 1, fun fuel hf => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      simp only [IExpr.toExpr, eval, hNc k (by omega)]
      simpa [SpinelSem.Value.truthy] using hNt k (by omega)
    | false =>
      obtain ⟨Ne, hNe⟩ := e.eval_toExpr m ms st ρ r rE v
        (fun x hx => hρ x (by simp [IExpr.vars, hx])) (fun h => hr (by simp [IExpr.hasRec, h])) (by simpa using hv)
      refine ⟨max Nc Ne + 1, fun fuel hf => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      simp only [IExpr.toExpr, eval, hNc k (by omega)]
      simpa [SpinelSem.Value.truthy] using hNe k (by omega)
  | .recur, v, _, hr, hv => by
    simp only [IExpr.denoteM, Option.some.injEq] at hv
    subst hv
    exact hr rfl

theorem BExpr.eval_toExpr (m : IntMode) (ms : Methods) (st : St) (ρ : Env) (r : Int) (rE : Expr) :
    (c : BExpr) → (v : Bool) →
    (∀ x ∈ c.vars, st.env.lookup x = .int (ρ.get x)) →
    (c.hasRec = true → ∃ M, ∀ fuel, M ≤ fuel → eval m ms fuel rE st = (.ok (.int r), st)) →
    c.denoteM m ρ r = some v →
    ∃ N, ∀ fuel, N ≤ fuel → eval m ms fuel (c.toExpr rE) st = (.ok (.bool v), st)
  | .lt a b, v, hρ, hr, hv => by
    simp only [BExpr.denoteM, bind, pure, Option.bind_eq_some_iff] at hv
    obtain ⟨va, ha, vb, hb, hv⟩ := hv
    obtain ⟨Na, hNa⟩ := a.eval_toExpr m ms st ρ r rE va
      (fun x hx => hρ x (by simp [BExpr.vars, hx])) (fun h => hr (by simp [BExpr.hasRec, h])) ha
    obtain ⟨Nb, hNb⟩ := b.eval_toExpr m ms st ρ r rE vb
      (fun x hx => hρ x (by simp [BExpr.vars, hx])) (fun h => hr (by simp [BExpr.hasRec, h])) hb
    refine ⟨max Na Nb + 1, fun fuel hf => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    simp only [BExpr.toExpr, eval, hNa k (by omega), hNb k (by omega)]
    simp_all [SpinelSem.binopO, liftE, evalBinOp, intBinOp]
  | .le a b, v, hρ, hr, hv => by
    simp only [BExpr.denoteM, bind, pure, Option.bind_eq_some_iff] at hv
    obtain ⟨va, ha, vb, hb, hv⟩ := hv
    obtain ⟨Na, hNa⟩ := a.eval_toExpr m ms st ρ r rE va
      (fun x hx => hρ x (by simp [BExpr.vars, hx])) (fun h => hr (by simp [BExpr.hasRec, h])) ha
    obtain ⟨Nb, hNb⟩ := b.eval_toExpr m ms st ρ r rE vb
      (fun x hx => hρ x (by simp [BExpr.vars, hx])) (fun h => hr (by simp [BExpr.hasRec, h])) hb
    refine ⟨max Na Nb + 1, fun fuel hf => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    simp only [BExpr.toExpr, eval, hNa k (by omega), hNb k (by omega)]
    simp_all [SpinelSem.binopO, liftE, evalBinOp, intBinOp]
  | .eq a b, v, hρ, hr, hv => by
    simp only [BExpr.denoteM, bind, pure, Option.bind_eq_some_iff] at hv
    obtain ⟨va, ha, vb, hb, hv⟩ := hv
    obtain ⟨Na, hNa⟩ := a.eval_toExpr m ms st ρ r rE va
      (fun x hx => hρ x (by simp [BExpr.vars, hx])) (fun h => hr (by simp [BExpr.hasRec, h])) ha
    obtain ⟨Nb, hNb⟩ := b.eval_toExpr m ms st ρ r rE vb
      (fun x hx => hρ x (by simp [BExpr.vars, hx])) (fun h => hr (by simp [BExpr.hasRec, h])) hb
    refine ⟨max Na Nb + 1, fun fuel hf => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    simp only [BExpr.toExpr, eval, hNa k (by omega), hNb k (by omega)]
    simp_all [SpinelSem.binopO, liftE, evalBinOp, intBinOp]
end

end SpinelSem.DSL
