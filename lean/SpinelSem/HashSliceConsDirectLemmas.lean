import SpinelSem.HashSliceConsEachLemmas

/-!
# 組の配列を `each` で回し、内のブロックが `break` で抜ける形

docs/decisions/2026-12-08-hash-slice-cons-direct.md。`pairs_each_add` の、内のブロックが `break if kv[bsel] > m` で抜けてよい形。
Hash の `each_slice`・`each_cons` を直接ブロックつきで呼ぶ仕様（`Specs/HashSliceConsDirect.lean`）で、区切り・窓の中を前から
足していき、条件に当たる組でその区切り・窓の残りを飛ばすのに使う。

- `leadCount p a n`: `p (a)`, `p (a + 1)`, … が前から何個続けて成り立つか（`n` 個まで）
- `sumEnv E base f a u`: `u` 個足したあとの環境（`u = 0` なら元のまま、ほかは `t` だけ書き換えたもの）
- `elems_each_add_untilN`: `ps.each { |y| break w if cond; t += ge }` は、条件が成り立つ最初の要素の前までの `ge` の値を足し、
  `break` したら `w` を返す。要素は組でなくてよく、ブロックの引数の名前も一般（docs/decisions/2026-12-10-arr-slice-break-val.md）。
  `pairs_each_add_untilG` はその名前を `kv` にした系
- `pairs_each_add_until`: `ps.each { |kv| break w if cond; t += kv[sel] }` は、条件が成り立つ最初の組の前までの `sel` 番目を足し、
  `break` したら `w` を返す（`each_arr_stops` の当てはめ。条件と `break` の値は一般の式。
  docs/decisions/2026-12-10-hash-slice-break-val.md）
- `pairs_each_add_upto`: `ps.each { |kv| break if kv[bsel] > m; t += kv[sel] }` は、`kv[bsel]` が `m` を超える最初の組の前までの
  `sel` 番目を足す（`pairs_each_add_until` の系）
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

/-- 内のブロックの1回目の状態: `t` 個足したあとの環境に `kv` を束ねたもの。 -/
abbrev untilSt (E : Env) (base : Int) (f : Nat → Int) (a t : Nat) (kv : Value) (out : List String) (H : Heap)
    (frames : List Env) : St :=
  { env := (sumEnv E base f a t).set "kv" kv, out := out, heap := H, frames := frames }

/-- `t` 個足したあとの環境に、内のブロックの引数 `y` を束ねた状態（`untilSt` の引数の名前を一般にしたもの）。 -/
abbrev untilStN (y : String) (E : Env) (base : Int) (f : Nat → Int) (a t : Nat) (kv : Value) (out : List String) (H : Heap)
    (frames : List Env) : St :=
  { env := (sumEnv E base f a t).set y kv, out := out, heap := H, frames := frames }

/-- **配列を `each` で回し、一般の条件で値を持つ `break` をし、一般の式を足す**: 番地 `q` の配列 `ps`（要素は何でもよい）を
`ps.each { |y| break w if cond; t += ge }` で回すと、条件が成り立つ最初の要素（`u0` 番目）の手前までの `f` を足す。条件と `break` の
部分 `cb`（`if cond then break w else nil`）は、`u0` より前の要素では状態を変えずに値を返し、`u0` 番目の要素では状態を変えずに
`break w` すること。足す式 `ge` は、`u0` より前の `t` 番目の要素で、状態を変えずに整数 `f (a + t)` を返すこと。環境は
`sumEnv E base f a u0`、ヒープ・出力・frames は変えない。結果の値は、回し切れば（`u0 = ps.length`）配列、`break` したら `w`。
ブロックの引数の名前 `y` は `t` でなく外の環境にない名前、途中の和は整数のモードに収まること。 -/
theorem elems_each_add_untilN {y : String} (hy : y ≠ "t") {call : Callee} {c : Ctx} {H : Heap} {q : Nat} {ps : List Value} {E : Env} {out : List String}
    {frames : List Env} {base : Int} {f : Nat → Int} {a u0 : Nat} {cb ge : RubyM Value} {w : Value}
    (hq : arrGet H q = some ps)
    (hu0 : u0 ≤ ps.length)
    (hgo : ∀ t (ht : t < ps.length), t < u0 →
      ∃ v, cb c (untilStN y E base f a t ps[t] out H frames) = (.ok v, untilStN y E base f a t ps[t] out H frames))
    (hstop : ∀ (h : u0 < ps.length),
      cb c (untilStN y E base f a u0 ps[u0] out H frames) = (.error (.brk w), untilStN y E base f a u0 ps[u0] out H frames))
    (hge : ∀ t (ht : t < ps.length), t < u0 →
      ge c (untilStN y E base f a t ps[t] out H frames) = (.ok (.int (f (a + t))), untilStN y E base f a t ps[t] out H frames))
    (hE : E.lookup "t" = .int base) (hkv : ∀ x ∈ E, x.1 ≠ y)
    (hfit : ∀ u, u ≤ u0 → Fits c.mode (base + rangeSum f a u)) (hfuel : ps.length < c.fuel) :
    ∃ v, sendBlock call (.ref "Array" q) "each" [] (blockM [y] [y] (do
        let _ ← cb
        assign "t" (← binop .add (← var "t") (← ge)))) c
      { env := E, out := out, heap := H, frames := frames } =
      (.ok v, { env := sumEnv E base f a u0, out := out, heap := H, frames := frames }) ∧
      (u0 = ps.length → v = .ref "Array" q) ∧ (u0 < ps.length → v = w) := by
  let Su : Nat → St := fun u => { env := sumEnv E base f a u, out := out, heap := H, frames := frames }
  let blk : List Value → St → Outcome Value := fun ws s =>
    (blockM [y] [y] (do
        let _ ← cb
        assign "t" (← binop .add (← var "t") (← ge)))).run ws c s
  have hkvl : List.lookup y (sumEnv E base f a 0) = none := by
    simp only [sumEnv, ↓reduceIte, List.lookup_eq_none_iff]
    intro z hz
    simpa using fun h => hkv z hz h.symm
  let I : Nat → St → Prop := fun u s => u ≤ u0 ∧ s = Su u
  let Q : Error → St → Prop := fun e s => e = .brk w ∧ s = Su u0 ∧ u0 < ps.length
  have hstep : ∀ u (hu : u < ps.length) s, I u s →
      (∃ v s', blk [ps[u]] s = (.ok v, s') ∧ I (u + 1) s') ∨ (∃ e s', blk [ps[u]] s = (.error e, s') ∧ Q e s') := by
    intro u hu s ⟨hu0', hs⟩
    subst hs
    have hk : ((sumEnv E base f a u).set y ps[u]).lookup "t" = .int (base + rangeSum f a u) := by
      rw [Env.lookup_set_of_ne _ _ (Ne.symm hy), sumEnv_lookup_t hE]
    simp only [blk, Block.run, blockM, blockO, List.length_singleton, Nat.le_refl, and_self, true_or, ↓reduceIte,
      bindParams, List.headD_cons, RubyM.bind_run, Su]
    by_cases hbr : u = u0
    · -- 条件に当たる組: break で内の each を抜ける
      subst hbr
      right
      rw [hstop hu]
      simp only [bindO_error, handleO_brk, excO_error]
      refine ⟨_, _, rfl, rfl, ?_, hu⟩
      have hr : restoreVars (sumEnv E base f a u) [y] ((sumEnv E base f a u).set y ps[u]) =
          sumEnv E base f a u := by
        apply restore_set_of_none
        rcases sumEnv_cases E base f a u with h | ⟨v0, h⟩ <;> rw [h]
        · simpa [sumEnv] using hkvl
        · rw [List.lookup_eq_none_iff]
          intro z hz
          simp only [Env.set, List.mem_cons, List.mem_filter] at hz
          rcases hz with rfl | ⟨hz, -⟩
          · simpa using fun h => hy h
          · simpa using fun h => hkv z hz h.symm
      simp [excFix, hr, Su]
    · -- 足して進む
      have hlt : u < u0 := by omega
      obtain ⟨v0, hcb⟩ := hgo u hu hlt
      left
      have hadd : Fits c.mode (base + rangeSum f a u + f (a + u)) := by
        have := hfit (u + 1) (by omega); rwa [rangeSum_succ, ← Int.add_assoc] at this
      rw [hcb]
      simp only [bindO_ok, var_run, hk]
      rw [hge u hu hlt]
      simp only [bindO_ok]
      rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hadd]
      simp only [liftE, bindO_ok, assign_run, handleO, excO]
      refine ⟨_, _, rfl, by omega, ?_⟩
      have hr := restore_name_set hy (E' := sumEnv E base f a u) hkv (sumEnv_cases E base f a u) ps[u]
        (.int (base + rangeSum f a u + f (a + u)))
      rw [hr]
      simp [Su, sumEnv, rangeSum_succ, ← Int.add_assoc]
  have h0 : I 0 (Su 0) := ⟨Nat.zero_le _, rfl⟩
  have h00 : Su 0 = { env := E, out := out, heap := H, frames := frames } := by simp [Su, sumEnv]
  rcases each_arr_stops (mode := c.mode) (blk := blk) (ys := ps) (bound := c.fuel) (st := Su 0) I Q
      (fun u s ⟨_, hs⟩ => by subst hs; exact hq) hstep hfuel h0 with ⟨s', h, hlen, hs'⟩ | ⟨e, s', h, he, hs'⟩
  · have : u0 = ps.length := by omega
    refine ⟨.ref "Array" q, ?_, fun _ => rfl, fun h => absurd h (by omega)⟩
    rw [sendBlock_array, ← h00]
    refine h.trans ?_
    rw [hs', this]
  · obtain ⟨hs', hlt⟩ := hs'
    subst he
    refine ⟨w, ?_, fun h => absurd h (by omega), fun _ => rfl⟩
    rw [sendBlock_array, ← h00]
    refine h.trans ?_
    rw [hs']
    rfl

/-- **組の配列を `each` で回し、一般の条件で値を持つ `break` をし、一般の式を足す**: 番地 `q` の配列 `ps` を
`ps.each { |kv| break w if cond; t += ge }` で回すと、条件が成り立つ最初の組（`u0` 番目）の手前までの `f` を足す。条件と `break` の
部分 `cb`（`if cond then break w else nil`）は、`u0` より前の組では状態を変えずに値を返し、`u0` 番目の組では状態を変えずに
`break w` すること。足す式 `ge` は、`u0` より前の `t` 番目の組で、状態を変えずに整数 `f (a + t)` を返すこと。環境は
`sumEnv E base f a u0`、ヒープ・出力・frames は変えない。結果の値は、回し切れば（`u0 = ps.length`）配列、`break` したら `w`。
`kv` は外の環境にない名前、途中の和は整数のモードに収まること。`elems_each_add_untilN` の引数の名前を `kv` にした系。 -/
theorem pairs_each_add_untilG {call : Callee} {c : Ctx} {H : Heap} {q : Nat} {ps : List Value} {E : Env} {out : List String}
    {frames : List Env} {base : Int} {f : Nat → Int} {a u0 : Nat} {cb ge : RubyM Value} {w : Value}
    (hq : arrGet H q = some ps)
    (hu0 : u0 ≤ ps.length)
    (hgo : ∀ t (ht : t < ps.length), t < u0 →
      ∃ v, cb c (untilSt E base f a t ps[t] out H frames) = (.ok v, untilSt E base f a t ps[t] out H frames))
    (hstop : ∀ (h : u0 < ps.length),
      cb c (untilSt E base f a u0 ps[u0] out H frames) = (.error (.brk w), untilSt E base f a u0 ps[u0] out H frames))
    (hge : ∀ t (ht : t < ps.length), t < u0 →
      ge c (untilSt E base f a t ps[t] out H frames) = (.ok (.int (f (a + t))), untilSt E base f a t ps[t] out H frames))
    (hE : E.lookup "t" = .int base) (hkv : ∀ x ∈ E, x.1 ≠ "kv")
    (hfit : ∀ u, u ≤ u0 → Fits c.mode (base + rangeSum f a u)) (hfuel : ps.length < c.fuel) :
    ∃ v, sendBlock call (.ref "Array" q) "each" [] (blockM ["kv"] ["kv"] (do
        let _ ← cb
        assign "t" (← binop .add (← var "t") (← ge)))) c
      { env := E, out := out, heap := H, frames := frames } =
      (.ok v, { env := sumEnv E base f a u0, out := out, heap := H, frames := frames }) ∧
      (u0 = ps.length → v = .ref "Array" q) ∧ (u0 < ps.length → v = w) :=
  elems_each_add_untilN (by decide) hq hu0 hgo hstop hge hE hkv hfit hfuel

/-- **組の配列を `each` で回し、一般の条件で値を持つ `break` をする**: 番地 `q` の配列 `ps` の `t` 番目が、`sel` 番目が整数
`f (a + t)` の配列のとき、`ps.each { |kv| break w if cond; t += kv[sel] }` は、条件が成り立つ最初の組（`u0` 番目）の手前までの
`f` を足す。`pairs_each_add_untilG` の足す式を `kv[sel]` にした系。 -/
theorem pairs_each_add_until {call : Callee} {c : Ctx} {H : Heap} {q : Nat} {ps : List Value} {E : Env} {out : List String}
    {frames : List Env} {sel base : Int} {f : Nat → Int} {a u0 : Nat} {cb : RubyM Value} {w : Value}
    (hq : arrGet H q = some ps)
    (hp : ∀ t (ht : t < ps.length), ∃ p xs, ps[t] = .ref "Array" p ∧ arrGet H p = some xs ∧
      arrIndex xs sel = .int (f (a + t)))
    (hu0 : u0 ≤ ps.length)
    (hgo : ∀ t (ht : t < ps.length), t < u0 →
      ∃ v, cb c (untilSt E base f a t ps[t] out H frames) = (.ok v, untilSt E base f a t ps[t] out H frames))
    (hstop : ∀ (h : u0 < ps.length),
      cb c (untilSt E base f a u0 ps[u0] out H frames) = (.error (.brk w), untilSt E base f a u0 ps[u0] out H frames))
    (hsel : Fits c.mode sel) (hE : E.lookup "t" = .int base) (hkv : ∀ x ∈ E, x.1 ≠ "kv")
    (hfit : ∀ u, u ≤ u0 → Fits c.mode (base + rangeSum f a u)) (hfuel : ps.length < c.fuel) :
    ∃ v, sendBlock call (.ref "Array" q) "each" [] (blockM ["kv"] ["kv"] (do
        let _ ← cb
        assign "t" (← binop .add (← var "t") (← dispatch call (← var "kv") "[]" [← lit sel])))) c
      { env := E, out := out, heap := H, frames := frames } =
      (.ok v, { env := sumEnv E base f a u0, out := out, heap := H, frames := frames }) ∧
      (u0 = ps.length → v = .ref "Array" q) ∧ (u0 < ps.length → v = w) := by
  let ge : RubyM Value := do dispatch call (← var "kv") "[]" [← lit sel]
  have hge : ∀ t (ht : t < ps.length), t < u0 →
      ge c (untilSt E base f a t ps[t] out H frames) = (.ok (.int (f (a + t))), untilSt E base f a t ps[t] out H frames) := by
    intro t ht _
    obtain ⟨p, xs, hpu, hpg, hix⟩ := hp t ht
    have hkp : ((sumEnv E base f a t).set "kv" (.ref "Array" p)).lookup "kv" = .ref "Array" p := Env.lookup_set_self _ _ _
    simp only [ge, untilSt, hpu, RubyM.bind_run, var_run, hkp, bindO_ok, lit_run hsel, dispatch_array]
    rw [arr_index_run rfl hpg, arrIndexE_of_eq hix]
  obtain ⟨v, hv, h1, h2⟩ := pairs_each_add_untilG (ge := ge) (call := call) hq hu0 hgo hstop hge hE hkv hfit hfuel
  refine ⟨v, ?_, h1, h2⟩
  rw [← hv]
  simp only [ge, bind_assoc]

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
  let cb : RubyM Value := do
    if (← binop .gt (← dispatch call (← var "kv") "[]" [← lit bsel]) (← var "m")).truthy then breakM .nil else pure .nil
  have heval : ∀ t (ht : t < ps.length), cb c (untilSt E base f a t ps[t] out H frames) =
      if g (a + t) > lim then (.error (.brk .nil), untilSt E base f a t ps[t] out H frames)
      else (.ok .nil, untilSt E base f a t ps[t] out H frames) := by
    intro t ht
    obtain ⟨p, xs, hpu, hpg, hib, -⟩ := hp t ht
    have hkm : ((sumEnv E base f a t).set "kv" (.ref "Array" p)).lookup "m" = .int lim := by
      rw [Env.lookup_set_of_ne _ _ (by decide), sumEnv_lookup_ne (by decide), hm]
    have hkp : ((sumEnv E base f a t).set "kv" (.ref "Array" p)).lookup "kv" = .ref "Array" p := Env.lookup_set_self _ _ _
    simp only [cb, untilSt, hpu, RubyM.bind_run, var_run, hkp, bindO_ok, lit_run hbsel, dispatch_array]
    rw [arr_index_run rfl hpg, arrIndexE_of_eq hib]
    simp only [bindO_ok, hkm]
    rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_gt]
    simp only [liftE, bindO_ok]
    by_cases hg : g (a + t) > lim
    · simp [hg, Value.truthy, breakM_run]
    · simp [hg, Value.truthy, RubyM.pure_run]
  obtain ⟨v, hv, -, -⟩ := pairs_each_add_until (cb := cb) (w := .nil) (call := call) hq
    (fun t ht => by obtain ⟨p, xs, h1, h2, -, h4⟩ := hp t ht; exact ⟨p, xs, h1, h2, h4⟩) hu0
    (fun t ht hlt => ⟨.nil, by rw [heval t ht]; simp [show ¬ g (a + t) > lim by have := hle t hlt; omega]⟩)
    (fun h => by rw [heval u0 h]; simp [hgt h]) hsel hE hkv hfit hfuel
  refine ⟨v, ?_⟩
  rw [← hv]
  simp only [cb, bind_assoc, RubyM.ite_bind]

end SpinelSem
