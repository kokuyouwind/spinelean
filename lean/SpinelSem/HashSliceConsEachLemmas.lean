import SpinelSem.HashSliceConsWiRevLemmas

/-!
# Hash の `each_slice`・`each_cons` の区切り・窓を、ブロックの中で `each` で回して組を全部読む

docs/decisions/2026-12-08-hash-slice-cons-each.md。`hash_slice_wi_reverse_each_stopsE`・`hash_cons_wi_reverse_each_stopsE` の
利用者のブロックが、渡された区切り・窓 `s` をさらに `s.each { |kv| ... }` で回すときに使う形。

- `rangeSum f a u`: 前から `u` 個の和 `f a + … + f (a + u - 1)`（区切り・窓を `each` で前から足していく和）
- `assocSliceR_get`・`assocConsR_get`: 区切り・窓の配列の中身 `ps` の `t` 番目（`ps[t]`）は、Hash の `j * n + t` 番目（窓は
  `j + t` 番目）の組を中身に持つ配列。`each` が渡す要素を読む形（長さも返す）
- `restore_kv_set`: ブロックの変数 `kv` を外したあとの環境
- `pairs_each_add`: 組の配列 `ps` を `ps.each { |kv| t += kv[sel] }` で回すと、外の変数 `t` が組の `sel` 番目の和だけ進む
  （入れ子のブロックの不変条件を、外のブロックの1回ぶんに使える形にまとめたもの）
-/

namespace SpinelSem

/-- **前から `u` 個の和**: `f a + f (a + 1) + … + f (a + u - 1)`。`each` で前から順に足すと、`u` 回目のあとの和がこれになる。 -/
def rangeSum (f : Nat → Int) (a : Nat) : Nat → Int
  | 0 => 0
  | u + 1 => rangeSum f a u + f (a + u)

theorem rangeSum_zero (f : Nat → Int) (a : Nat) : rangeSum f a 0 = 0 := rfl

theorem rangeSum_succ (f : Nat → Int) (a u : Nat) : rangeSum f a (u + 1) = rangeSum f a u + f (a + u) := rfl

/-- **区切りの中身**: `assocSliceR` の `j` 番目の区切り `v` は配列 `q` で、中身 `ps` の長さは `min n (es.length - j * n)`、
`t` 番目は番地 `p` の配列で、中身は `es` の `j * n + t` 番目の組 `[k, v]`。 -/
theorem assocSliceR_get {es : List (Value × Value)} {n L0 j : Nat} {H : Heap} {v : Value}
    (hr : assocSliceR es n L0 j H v) :
    ∃ q ps, v = .ref "Array" q ∧ arrGet H q = some ps ∧ ps.length = min n (es.length - j * n) ∧
      ∀ t (ht : t < ps.length), ∃ p, ps[t] = .ref "Array" p ∧
        ∃ hjt : j * n + t < es.length, arrGet H p = some [es[j * n + t].1, es[j * n + t].2] := by
  obtain ⟨q, ps, hv, -, hg, hl, hp⟩ := hr
  refine ⟨q, ps, hv, hg, hl, fun t ht => ?_⟩
  obtain ⟨p, kv, he, hv', -, hg'⟩ := hp t ht
  have hjt : j * n + t < es.length := (List.getElem?_eq_some_iff.1 he).1
  have hkv : kv = es[j * n + t] := by
    rw [List.getElem?_eq_getElem hjt] at he
    exact (Option.some.inj he).symm
  subst hkv
  exact ⟨p, hv', hjt, hg'⟩

/-- **窓の中身**: `assocConsR` の `j` 番目の窓 `v` は配列 `q` で、中身 `ps` の長さは `n`、`t` 番目は番地 `p` の配列で、
中身は `es` の `j + t` 番目の組 `[k, v]`。 -/
theorem assocConsR_get {es : List (Value × Value)} {n L0 j : Nat} {H : Heap} {v : Value}
    (hr : assocConsR es n L0 j H v) :
    ∃ q ps, v = .ref "Array" q ∧ arrGet H q = some ps ∧ ps.length = n ∧
      ∀ t (ht : t < ps.length), ∃ p, ps[t] = .ref "Array" p ∧
        ∃ hjt : j + t < es.length, arrGet H p = some [es[j + t].1, es[j + t].2] := by
  obtain ⟨q, ps, hv, -, hg, hl, hp⟩ := hr
  refine ⟨q, ps, hv, hg, hl, fun t ht => ?_⟩
  obtain ⟨p, kv, he, hv', -, hg'⟩ := hp t ht
  have hjt : j + t < es.length := (List.getElem?_eq_some_iff.1 he).1
  have hkv : kv = es[j + t] := by
    rw [List.getElem?_eq_getElem hjt] at he
    exact (Option.some.inj he).symm
  subst hkv
  exact ⟨p, hv', hjt, hg'⟩

/-- `y`（`t` でない名前）を持たない環境 `E` で、`t` を書き換えたあと `y` を外すと、`E` の `t` を書き換えたものになる
（`t` を書いた環境から始めても同じ）。 -/
theorem restore_name_set {y : String} (hy : y ≠ "t") {E E' : Env} (hkv : ∀ x ∈ E, x.1 ≠ y)
    (hE' : E' = E ∨ ∃ v, E' = E.set "t" v) (p x : Value) :
    restoreVars E' [y] (((E'.set y p).set "t" x)) = E.set "t" x := by
  have hnone : ∀ E0 : Env, (∀ z ∈ E0, z.1 ≠ y) → List.lookup y E0 = none := fun E0 h0 => by
    rw [List.lookup_eq_none_iff]
    intro z hz
    have := h0 z hz
    simp only [bne_iff_ne, ne_eq]
    exact fun h => this h.symm
  have hne : ∀ z ∈ E, (z.1 != y) = true := fun z hz => by simpa using hkv z hz
  have hyt : (y != "t") = true := bne_iff_ne.2 hy
  have hty : ("t" != y) = true := bne_iff_ne.2 (Ne.symm hy)
  rcases hE' with rfl | ⟨v, rfl⟩
  · simp only [restoreVars, hnone _ hkv, Env.set, List.filter_cons, List.filter_filter]
    simp only [hyt, ↓reduceIte, List.filter_cons, List.filter_filter, hty, bne_self_eq_false, Bool.false_eq_true]
    exact congrArg _ (List.filter_congr (fun z hz => by simp [hne z hz]))
  · have hl' : List.lookup y (("t", v) :: List.filter (fun x => x.fst != "t") E) = none := by
      apply hnone
      intro z hz
      simp only [List.mem_cons, List.mem_filter] at hz
      rcases hz with rfl | ⟨hz, -⟩
      · exact Ne.symm hy
      · exact hkv z hz
    simp only [restoreVars, Env.set, List.filter_cons, List.filter_filter, hl']
    simp only [hyt, ↓reduceIte, List.filter_cons, List.filter_filter, hty, bne_self_eq_false, Bool.false_eq_true]
    exact congrArg _ (List.filter_congr (fun z hz => by simp [hne z hz]))

/-- `kv` を持たない環境 `E` で、`t` を書き換えたあと `kv` を外すと、`E` の `t` を書き換えたものになる（`t` を書いた環境から始めても同じ）。 -/
theorem restore_kv_set {E E' : Env} (hkv : ∀ x ∈ E, x.1 ≠ "kv") (hE' : E' = E ∨ ∃ y, E' = E.set "t" y) (p x : Value) :
    restoreVars E' ["kv"] (((E'.set "kv" p).set "t" x)) = E.set "t" x :=
  restore_name_set (by decide) hkv hE' p x

/-- **組の配列を `each` で回して組の `sel` 番目を足す**: 番地 `q` の配列 `ps`（空でない）の `t` 番目が、`sel` 番目が整数
`f (a + t)` の配列のとき、`ps.each { |kv| t += kv[sel] }` は配列を返し、環境の `t` を `base` から `base + rangeSum f a ps.length`
に進める。ヒープ・出力・frames は変えない。`kv` は外の環境にない名前、途中の和は整数のモードに収まること。 -/
theorem pairs_each_add {call : Callee} {c : Ctx} {H : Heap} {q : Nat} {ps : List Value} {E : Env} {out : List String}
    {frames : List Env} {sel : Int} {f : Nat → Int} {a : Nat} {base : Int}
    (hq : arrGet H q = some ps) (hne : 0 < ps.length)
    (hp : ∀ t (ht : t < ps.length), ∃ p xs, ps[t] = .ref "Array" p ∧ arrGet H p = some xs ∧ arrIndex xs sel = .int (f (a + t)))
    (hsel : Fits c.mode sel) (hE : E.lookup "t" = .int base) (hkv : ∀ x ∈ E, x.1 ≠ "kv")
    (hfit : ∀ u, u ≤ ps.length → Fits c.mode (base + rangeSum f a u)) (hfuel : ps.length < c.fuel) :
    sendBlock call (.ref "Array" q) "each" [] (blockM ["kv"] ["kv"] (do
        assign "t" (← binop .add (← var "t") (← dispatch call (← var "kv") "[]" [← lit sel])))) c
      { env := E, out := out, heap := H, frames := frames } =
      (.ok (.ref "Array" q),
        { env := E.set "t" (.int (base + rangeSum f a ps.length)), out := out, heap := H, frames := frames }) := by
  let Eu : Nat → Env := fun u => if u = 0 then E else E.set "t" (.int (base + rangeSum f a u))
  have hEu : ∀ u, Eu u = E ∨ ∃ y, Eu u = E.set "t" y := fun u => by
    by_cases h : u = 0
    · exact .inl (by simp [Eu, h])
    · exact .inr ⟨.int (base + rangeSum f a u), by simp [Eu, h]⟩
  have hlt : ∀ u, (Eu u).lookup "t" = .int (base + rangeSum f a u) := fun u => by
    by_cases h : u = 0
    · subst h; simp [Eu, hE, rangeSum_zero]
    · simp [Eu, h, Env.lookup_set_self]
  let Su : Nat → St := fun u => { env := Eu u, out := out, heap := H, frames := frames }
  let blk : List Value → St → Outcome Value := fun ws s =>
    (blockM ["kv"] ["kv"] (do
        assign "t" (← binop .add (← var "t") (← dispatch call (← var "kv") "[]" [← lit sel])))).run ws c s
  have hstep : ∀ u (hu : u < ps.length) (s : St), s = Su u → ∃ v s', blk [ps[u]] s = (.ok v, s') ∧ s' = Su (u + 1) := by
    intro u hu s hs
    subst hs
    obtain ⟨p, xs, hpu, hpg, hix⟩ := hp u hu
    have hadd : Fits c.mode (base + rangeSum f a u + f (a + u)) := by
      have := hfit (u + 1) (by omega); rwa [rangeSum_succ, ← Int.add_assoc] at this
    refine ⟨.int (base + rangeSum f a u + f (a + u)), Su (u + 1), ?_, rfl⟩
    simp only [blk, Block.run, blockM, blockO, List.length_singleton, Nat.le_refl, and_self, true_or, ↓reduceIte,
      bindParams, List.headD_cons, RubyM.bind_run, var_run, hpu, Su]
    have hk : ((Eu u).set "kv" (.ref "Array" p)).lookup "t" = .int (base + rangeSum f a u) := by
      rw [Env.lookup_set_of_ne _ _ (by decide), hlt]
    have hkp : ((Eu u).set "kv" (.ref "Array" p)).lookup "kv" = .ref "Array" p := Env.lookup_set_self _ _ _
    simp only [hk, hkp, bindO_ok, lit_run hsel, dispatch_array]
    rw [arr_index_run rfl hpg, arrIndexE_of_eq hix]
    simp only [bindO_ok]
    rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hadd]
    simp only [liftE, bindO_ok, assign_run, handleO, excO]
    have hr := restore_kv_set (E' := Eu u) hkv (hEu u) (.ref "Array" p) (.int (base + rangeSum f a u + f (a + u)))
    simp only [Eu] at hr
    rw [hr]
    simp only [Eu, Nat.add_one_ne_zero, ↓reduceIte, rangeSum_succ, ← Int.add_assoc]
  obtain ⟨s', h, hs'⟩ := each_arr_inv (blk := blk) (ys := ps) (bound := c.fuel) (st := Su 0) (fun u s => s = Su u)
    (fun u s hs => by subst hs; exact hq) hstep hfuel rfl
  rw [sendBlock_array]
  have h0 : Su 0 = { env := E, out := out, heap := H, frames := frames } := by simp [Su, Eu]
  rw [← h0]
  refine h.trans ?_
  rw [hs']
  simp [Su, Eu, Nat.pos_iff_ne_zero.1 hne]

end SpinelSem
