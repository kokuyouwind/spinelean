import SpinelSem.HashSliceConsEachLemmas

/-!
# 組の配列を `each` で回し、内のブロックが `break` で抜ける形

docs/decisions/2026-12-08-hash-slice-cons-direct.md。`pairs_each_add` の、内のブロックが `break if kv[bsel] > m` で抜けてよい形。
Hash の `each_slice`・`each_cons` を直接ブロックつきで呼ぶ仕様（`Specs/HashSliceConsDirect.lean`）で、区切り・窓の中を前から
足していき、条件に当たる組でその区切り・窓の残りを飛ばすのに使う。

- `leadCount p a n`: `p (a)`, `p (a + 1)`, … が前から何個続けて成り立つか（`n` 個まで）
- `sumEnv E base f a u`: `u` 個足したあとの環境（`u = 0` なら元のまま、ほかは `t` だけ書き換えたもの）
- `pairs_each_add_upto`: `ps.each { |kv| break if kv[bsel] > m; t += kv[sel] }` は、`kv[bsel]` が `m` を超える最初の組の前までの
  `sel` 番目を足す（`each_arr_stops` の当てはめ）
-/

namespace SpinelSem

/-- **前から続けて成り立つ個数**: `p a`, `p (a + 1)`, …, `p (a + n - 1)` のうち、前から続けて成り立つものの個数。 -/
def leadCount (p : Nat → Bool) (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => if leadCount p a n = n ∧ p (a + n) = true then n + 1 else leadCount p a n

theorem leadCount_le (p : Nat → Bool) (a : Nat) : ∀ n, leadCount p a n ≤ n
  | 0 => Nat.le_refl _
  | n + 1 => by
    have := leadCount_le p a n
    simp only [leadCount]
    split <;> omega

/-- `leadCount` 個までは成り立ち、`n` 個に届かなければ次は成り立たない。 -/
theorem leadCount_spec (p : Nat → Bool) (a : Nat) : ∀ n,
    (∀ t, t < leadCount p a n → p (a + t) = true) ∧ (leadCount p a n < n → p (a + leadCount p a n) = false)
  | 0 => ⟨fun t ht => absurd ht (Nat.not_lt_zero _), fun h => absurd h (Nat.lt_irrefl _)⟩
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := leadCount_spec p a n
    have hle := leadCount_le p a n
    simp only [leadCount]
    by_cases hc : leadCount p a n = n ∧ p (a + n) = true
    · simp only [hc, and_self, ↓reduceIte, Nat.lt_irrefl, false_imp_iff, and_true]
      intro t ht
      by_cases htn : t < n
      · exact ih1 t (by omega)
      · have : t = n := by omega
        subst this; exact hc.2
    · simp only [hc, ↓reduceIte]
      refine ⟨ih1, fun hlt => ?_⟩
      by_cases hn : leadCount p a n = n
      · rw [hn]; simpa [hn] using hc
      · exact ih2 (by omega)

/-- **`u` 個足したあとの環境**: `u = 0` なら `E` のまま、ほかは `t` を `base + rangeSum f a u` に書き換えたもの
（`Env.set` は鍵を先頭へ移すので、1回も足していないときだけ形が違う）。 -/
def sumEnv (E : Env) (base : Int) (f : Nat → Int) (a u : Nat) : Env :=
  if u = 0 then E else E.set "t" (.int (base + rangeSum f a u))

theorem sumEnv_cases (E : Env) (base : Int) (f : Nat → Int) (a u : Nat) :
    sumEnv E base f a u = E ∨ ∃ y, sumEnv E base f a u = E.set "t" y := by
  by_cases h : u = 0
  · exact .inl (by simp [sumEnv, h])
  · exact .inr ⟨.int (base + rangeSum f a u), by simp [sumEnv, h]⟩

theorem sumEnv_lookup_t {E : Env} {base : Int} (hE : E.lookup "t" = .int base) (f : Nat → Int) (a u : Nat) :
    (sumEnv E base f a u).lookup "t" = .int (base + rangeSum f a u) := by
  by_cases h : u = 0
  · subst h; simp [sumEnv, hE, rangeSum_zero]
  · simp [sumEnv, h, Env.lookup_set_self]

theorem sumEnv_lookup_ne {E : Env} {base : Int} {f : Nat → Int} {a u : Nat} {x : String} (hx : x ≠ "t") :
    (sumEnv E base f a u).lookup x = E.lookup x := by
  by_cases h : u = 0
  · simp [sumEnv, h]
  · simp only [sumEnv, h, ↓reduceIte]; exact Env.lookup_set_of_ne _ _ hx

/-- **組の配列を `each` で回し、条件に当たる組で `break` する**: 番地 `q` の配列 `ps` の `t` 番目が、`bsel` 番目が整数 `g (a + t)`、
`sel` 番目が整数 `f (a + t)` の配列のとき、`ps.each { |kv| break if kv[bsel] > m; t += kv[sel] }` は、`g` が `m` の値 `lim` を
超える最初の組の手前まで（`u0` 個）の `f` を足す。環境は `sumEnv E base f a u0`、ヒープ・出力・frames は変えない。結果の値は
回し切れば配列、`break` なら `nil`（ここでは値を言わない）。`kv` は外の環境にない名前、途中の和は整数のモードに収まること。 -/
theorem pairs_each_add_upto {call : Callee} {c : Ctx} {H : Heap} {q : Nat} {ps : List Value} {E : Env} {out : List String}
    {frames : List Env} {bsel sel lim base : Int} {g f : Nat → Int} {a u0 : Nat}
    (hq : arrGet H q = some ps)
    (hp : ∀ t (ht : t < ps.length), ∃ p xs, ps[t] = .ref "Array" p ∧ arrGet H p = some xs ∧
      arrIndex xs bsel = .int (g (a + t)) ∧ arrIndex xs sel = .int (f (a + t)))
    (hu0 : u0 ≤ ps.length) (hle : ∀ t, t < u0 → g (a + t) ≤ lim) (hgt : u0 < ps.length → lim < g (a + u0))
    (hbsel : Fits c.mode bsel) (hsel : Fits c.mode sel) (hE : E.lookup "t" = .int base) (hm : E.lookup "m" = .int lim)
    (hkv : ∀ x ∈ E, x.1 ≠ "kv")
    (hfit : ∀ u, u ≤ u0 → Fits c.mode (base + rangeSum f a u)) (hfuel : ps.length < c.fuel) :
    ∃ v, sendBlock call (.ref "Array" q) "each" [] (blockM ["kv"] ["kv"] (do
        let _ ← if (← binop .gt (← dispatch call (← var "kv") "[]" [← lit bsel]) (← var "m")).truthy then (do
            breakM .nil
          ) else (do
            pure .nil
          )
        assign "t" (← binop .add (← var "t") (← dispatch call (← var "kv") "[]" [← lit sel])))) c
      { env := E, out := out, heap := H, frames := frames } =
      (.ok v, { env := sumEnv E base f a u0, out := out, heap := H, frames := frames }) := by
  let Su : Nat → St := fun u => { env := sumEnv E base f a u, out := out, heap := H, frames := frames }
  let blk : List Value → St → Outcome Value := fun ws s =>
    (blockM ["kv"] ["kv"] (do
        let _ ← if (← binop .gt (← dispatch call (← var "kv") "[]" [← lit bsel]) (← var "m")).truthy then (do
            breakM .nil
          ) else (do
            pure .nil
          )
        assign "t" (← binop .add (← var "t") (← dispatch call (← var "kv") "[]" [← lit sel])))).run ws c s
  have hkvl : List.lookup "kv" (sumEnv E base f a 0) = none := by
    simp only [sumEnv, ↓reduceIte, List.lookup_eq_none_iff]
    intro z hz
    simpa using fun h => hkv z hz h.symm
  let I : Nat → St → Prop := fun u s => u ≤ u0 ∧ s = Su u
  let Q : Error → St → Prop := fun e s => e = .brk .nil ∧ s = Su u0
  have hstep : ∀ u (hu : u < ps.length) s, I u s →
      (∃ v s', blk [ps[u]] s = (.ok v, s') ∧ I (u + 1) s') ∨ (∃ e s', blk [ps[u]] s = (.error e, s') ∧ Q e s') := by
    intro u hu s ⟨hu0', hs⟩
    subst hs
    obtain ⟨p, xs, hpu, hpg, hib, hix⟩ := hp u hu
    have hk : ((sumEnv E base f a u).set "kv" (.ref "Array" p)).lookup "t" = .int (base + rangeSum f a u) := by
      rw [Env.lookup_set_of_ne _ _ (by decide), sumEnv_lookup_t hE]
    have hkm : ((sumEnv E base f a u).set "kv" (.ref "Array" p)).lookup "m" = .int lim := by
      rw [Env.lookup_set_of_ne _ _ (by decide), sumEnv_lookup_ne (by decide), hm]
    have hkp : ((sumEnv E base f a u).set "kv" (.ref "Array" p)).lookup "kv" = .ref "Array" p := Env.lookup_set_self _ _ _
    simp only [blk, Block.run, blockM, blockO, List.length_singleton, Nat.le_refl, and_self, true_or, ↓reduceIte,
      bindParams, List.headD_cons, RubyM.bind_run, var_run, hpu, Su]
    simp only [hkp, bindO_ok, lit_run hbsel, dispatch_array]
    rw [arr_index_run rfl hpg, hib]
    simp only [bindO_ok, hkm]
    rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_gt]
    simp only [liftE, bindO_ok]
    by_cases hbr : u = u0
    · -- 条件に当たる組: break で内の each を抜ける
      subst hbr
      have hg : g (a + u) > lim := hgt hu
      right
      simp only [decide_eq_true hg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, bindO_error, handleO_brk,
        excO_error]
      refine ⟨_, _, rfl, rfl, ?_⟩
      have hr : restoreVars (sumEnv E base f a u) ["kv"] ((sumEnv E base f a u).set "kv" (.ref "Array" p)) =
          sumEnv E base f a u := by
        apply restore_set_of_none
        rcases sumEnv_cases E base f a u with h | ⟨y, h⟩ <;> rw [h]
        · simpa [sumEnv] using hkvl
        · rw [List.lookup_eq_none_iff]
          intro z hz
          simp only [Env.set, List.mem_cons, List.mem_filter] at hz
          rcases hz with rfl | ⟨hz, -⟩
          · simp
          · simpa using fun h => hkv z hz h.symm
      simp [excFix, hr, Su]
    · -- 足して進む
      have hlt : u < u0 := by omega
      have hg : ¬ g (a + u) > lim := by have := hle u hlt; omega
      left
      have hadd : Fits c.mode (base + rangeSum f a u + f (a + u)) := by
        have := hfit (u + 1) (by omega); rwa [rangeSum_succ, ← Int.add_assoc] at this
      simp only [decide_eq_false hg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, RubyM.pure_run,
        bindO_ok, var_run, hk, hkp, lit_run hsel, dispatch_array]
      rw [arr_index_run rfl hpg, hix]
      simp only [bindO_ok]
      rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hadd]
      simp only [liftE, bindO_ok, assign_run, handleO, excO]
      refine ⟨_, _, rfl, by omega, ?_⟩
      have hr := restore_kv_set (E' := sumEnv E base f a u) hkv (sumEnv_cases E base f a u) (.ref "Array" p)
        (.int (base + rangeSum f a u + f (a + u)))
      rw [hr]
      simp [Su, sumEnv, rangeSum_succ, ← Int.add_assoc]
  have h0 : I 0 (Su 0) := ⟨Nat.zero_le _, rfl⟩
  rcases each_arr_stops (mode := c.mode) (blk := blk) (ys := ps) (bound := c.fuel) (st := Su 0) I Q
      (fun u s ⟨_, hs⟩ => by subst hs; exact hq) hstep hfuel h0 with ⟨s', h, hlen, hs'⟩ | ⟨e, s', h, he, hs'⟩
  · refine ⟨.ref "Array" q, ?_⟩
    rw [sendBlock_array]
    have h00 : Su 0 = { env := E, out := out, heap := H, frames := frames } := by simp [Su, sumEnv]
    rw [← h00]
    refine h.trans ?_
    have : u0 = ps.length := by omega
    rw [hs', this]
  · subst he
    refine ⟨.nil, ?_⟩
    rw [sendBlock_array]
    have h00 : Su 0 = { env := E, out := out, heap := H, frames := frames } := by simp [Su, sumEnv]
    rw [← h00]
    refine h.trans ?_
    rw [hs']
    rfl

end SpinelSem
