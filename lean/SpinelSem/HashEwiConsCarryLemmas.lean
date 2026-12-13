import SpinelSem.EnumrConsCarryLemmas
import SpinelSem.HashEwiConsMutateLemmas

/-!
# Hash の `each_with_index.each_cons` で窓の値の組の配列をブロックが書き換えて持ち越す形

docs/decisions/2026-12-13-hash-cons-pair-carry.md。`EnumrConsCarryLemmas` の `enumr_each_cons_stopsETXSGVF`（版つきの値の関係と、値が持つ
番地 `Fv`）を、Hash の `each_with_index` の Enumerator に `each_cons` を重ねた形に当てはめる。値 `[組の配列, 番号]` の組の配列
（`s[1][0]`）は、窓の中の値の配列ではないので、`consSRV` では書き換えられない。値が持つ番地を `pairArrs`（値の配列と、その中の配列）にした。

- `pairArrs H v x`: 値 `v` が番地 `p` の配列で、`x` は `p` か、`p` の配列の中の配列の番地
- `hashEwiCR cv len`: 版 `j` の `i` 番目の値は `[組の配列, i]` の配列で、組の配列の中身は `cv j i`
- `hash_ewi_cons_chunkStopsETXSGV`: `h.each_with_index.each_cons(n)` の Enumerator の `%each_pack` を `ChunkStopsETXSG`（`SR` は `consSRVF`）で
- `heldHashEwiCR_at`: 窓の `t` 番目の値の中身
- `consSRVF_hashEwiCR_set1`: ブロックが窓の2番目の値の組の配列だけを書き換えたときの `consSRVF`
-/

namespace SpinelSem

/-- **値が持つ配列の番地**: 値 `v` が番地 `p` の配列で、`x` は `p` か、`p` の配列の中の配列の番地。 -/
def pairArrs (H : Heap) (v : Value) (x : Nat) : Prop :=
  ∃ p, v = .ref "Array" p ∧ (x = p ∨ ∃ vs, arrGet H p = some vs ∧ Value.ref "Array" x ∈ vs)

/-- **版つきの Hash の `each_with_index` の値**: 版 `j` の `i` 番目の値は、番地 `M` 以上の配列 `[組の配列, i]`（`i < len`）で、組の配列も
番地 `M` 以上、中身は `cv j i`。 -/
def hashEwiCR (cv : Nat → Nat → List Value) (len : Nat) : Nat → Nat → Nat → Heap → Value → Prop :=
  fun j i M H v => ∃ p q, v = .ref "Array" p ∧ M ≤ p ∧ M ≤ q ∧ i < len ∧
    arrGet H p = some [.ref "Array" q, .int (i : Int)] ∧ arrGet H q = some (cv j i)

theorem arrGet_take_of_lt {H : Heap} {L p : Nat} (hp : p < L) : arrGet (H.take L) p = arrGet H p := by
  unfold SpinelSem.arrGet; rw [List.getElem?_take_of_lt hp]

theorem arrGet_of_take {H : Heap} {L p : Nat} {vs : List Value} (hg : arrGet (H.take L) p = some vs) :
    arrGet H p = some vs := by
  have hl := arrGet_lt hg
  simp only [List.length_take] at hl
  rw [← arrGet_take_of_lt (L := L) (by omega)]; exact hg

theorem hashEwiCR_loc {cv : Nat → Nat → List Value} {len j i M : Nat} {H H' : Heap} {v : Value}
    (hr : hashEwiCR cv len j i M H v) (hag : ∀ p, M ≤ p → p < H.length → H'[p]? = H[p]?) : hashEwiCR cv len j i M H' v := by
  obtain ⟨p, q, hv, hp, hq, hi, hg1, hg2⟩ := hr
  refine ⟨p, q, hv, hp, hq, hi, ?_, ?_⟩
  · unfold SpinelSem.arrGet at hg1 ⊢; rw [hag p hp (arrGet_lt hg1)]; exact hg1
  · unfold SpinelSem.arrGet at hg2 ⊢; rw [hag q hq (arrGet_lt hg2)]; exact hg2

theorem hashEwiCR_pos {cv : Nat → Nat → List Value} {len j i M : Nat} {H : Heap} {v : Value}
    (hr : hashEwiCR cv len j i M H v) : ∃ p, v = .ref "Array" p ∧ M ≤ p ∧ p < H.length := by
  obtain ⟨p, q, hv, hp, _, _, hg, _⟩ := hr
  exact ⟨p, hv, hp, arrGet_lt hg⟩

/-- `hashEwiCR` の値が持つ配列（`pairArrs`）は、番地 `M` 以上で、関係が成り立つヒープの長さ未満。 -/
theorem hashEwiCR_fp {cv : Nat → Nat → List Value} {len j i M L x : Nat} {H : Heap} {v : Value}
    (hr : hashEwiCR cv len j i M (H.take L) v) (hf : pairArrs H v x) : M ≤ x ∧ x < L := by
  obtain ⟨p, q, hv, hp, hq, -, hg1, hg2⟩ := hr
  obtain ⟨p', hv', hx⟩ := hf
  rw [hv] at hv'; cases hv'
  have h1 := arrGet_lt hg1
  have h2 := arrGet_lt hg2
  simp only [List.length_take] at h1 h2
  rcases hx with rfl | ⟨vs, hvs, hm⟩
  · exact ⟨hp, by omega⟩
  · rw [arrGet_of_take hg1] at hvs; cases hvs
    simp at hm
    subst hm
    exact ⟨hq, by omega⟩

theorem hashEwiCR_of_hashEwiR {cv : Nat → Nat → List Value} {es : List (Value × Value)} {n M i : Nat} {H : Heap} {v : Value}
    (hcv : ∀ i (hi : i < es.length), cv (i + 1 - n) i = [es[i].1, es[i].2]) (hr : hashEwiR es M i H v) :
    hashEwiCR cv es.length (i + 1 - n) i M H v := by
  obtain ⟨p, q, kv, he, hv, hp, hq, hg1, hg2⟩ := hr
  have hi : i < es.length := (List.getElem?_eq_some_iff.1 he).1
  have hkv : es[i] = kv := (List.getElem?_eq_some_iff.1 he).2
  exact ⟨p, q, hv, hp, hq, hi, hg1, by rw [hcv i hi, hkv]; exact hg2⟩

/-- **`h.each_with_index.each_cons(n)` の Enumerator の `%each_pack`（ブロックが窓の値の組の配列を書き換えて次の窓に持ち越す形）**:
`hash_ewi_cons_chunkStopsETXSG` の値の関係を版つきの `hashEwiCR cv` にし、ブロックが書き換えてよい番地を値の組の配列まで広げたもの
（`consSRVF pairArrs`）。`cv (i + 1 - n) i` は元の組 `[キー, 値]`（`hcv`）。 -/
theorem hash_ewi_cons_chunkStopsETXSGV {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a b ha n : Nat}
    {fs : List (String × Value)} {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    {cv : Nat → Nat → List Value}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Hash#each_with_index&")
    (hms2 : NoDef ms "Enumerator#each_cons&") (haW : ¬ W a) (hbW : ¬ W b) (hhW : ¬ W ha)
    (hO : EnumObj h b (.ref "Hash" ha) (.sym "each_with_index") .nil)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hh : hashGet h ha = some (es, d, m)) (hfuel : es.length < c.fuel) (hfit : ∀ j : Nat, j ≤ es.length → Fits c.mode j)
    (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hcv : ∀ i (hi : i < es.length), cv (i + 1 - n) i = [es[i].1, es[i].2]) :
    ChunkStopsETXSG B X W (· = ha) (consSRVF pairArrs (hashEwiCR cv es.length) h.length) (fun _ _ => True) (fun _ _ => True)
      (fun y s => table ms (k + 6) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (es.length + 1 - n)
      (heldConsLRV (hashEwiCR cv es.length) n h.length) := by
  have hbl : b < h.length := by obtain ⟨_, hfb, -⟩ := hO; exact fieldsGet_lt hfb
  have hal : ha < h.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  exact enumr_cons_enumr_chunkStopsETXSG (k := k + 2) hms0 haW hf hrecv hmeth harg
    (enumr_each_cons_stopsETXSGVF (k := k + 2) hms2 hn hn' (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hfuel)
      (fun j hj => hj ▸ hal)
      (fun _ _ _ _ _ _ hr _ hag => hashEwiCR_loc hr hag) (fun _ _ _ _ _ hr => hashEwiCR_pos hr)
      (fun _ _ _ _ _ _ _ hr hf => hashEwiCR_fp hr hf)
      (chunkStopsETXM_mono_R (fun _ _ _ _ hr => hashEwiCR_of_hashEwiR hcv hr.1.1)
        (hash_ewi_pack_stopsETXIM (k := k) (L0 := h.length) hms0 hms1 (fun hx => hx.elim hbW (fun h => by omega))
          (fun hx => hx.elim hhW (fun h => by omega)) hO hh hfuel hfit)))

/-- 窓（`heldConsLRV (hashEwiCR cv len)`）の `t` 番目の値は、番地 `L` 以上の配列 `[組の配列, j + t]` で、組の配列も番地 `L` 以上、
中身は `cv j (j + t)`。 -/
theorem heldHashEwiCR_at {cv : Nat → Nat → List Value} {len n L j : Nat} {H : Heap} {v : Value}
    (hr : heldConsLRV (hashEwiCR cv len) n L j H v) {t : Nat} (ht : t < n) :
    ∃ q ps p r, v = .ref "Array" q ∧ q + 1 = H.length ∧ arrGet H q = some ps ∧ ps.length = n ∧
      arrIndex ps t = .ref "Array" p ∧ L ≤ p ∧ L ≤ r ∧ j + t < len ∧
      arrGet H p = some [.ref "Array" r, .int ((j + t : Nat) : Int)] ∧ arrGet H r = some (cv j (j + t)) := by
  obtain ⟨⟨q, ps, hv, -, hg, hl, hp⟩, hql⟩ := hr
  have htl : t < ps.length := by rw [hl]; exact ht
  obtain ⟨M, hLM, p, r, hv', hpM, hrM, hjt, hg1, hg2⟩ := hp t htl
  exact ⟨q, ps, p, r, hv, hql q hv, hg, hl, by rw [arrIndex_of_lt ps htl]; exact hv', by omega, by omega, hjt, hg1, hg2⟩

/-- **窓の2番目の値の組の配列だけを書き換えたときの `consSRVF`**: ヒープの最後の番地 `q` の窓 `ws` の2番目が番地 `p1` の配列
`[組の配列 r1, i1]` で、ほかの値はどれも `r1` を持たないとき（`pairArrs`）、`r1` を `x` に書き換えたヒープは
`consSRVF pairArrs (hashEwiCR cv len)` を満たす。`x` は、窓が `j` 番目（`j + 1 = i1`）なら版 `j + 1` の組 `cv (j + 1) i1`（`hx`）。
3番目より後ろの値は、版が進んでも `cv` が変わらないこと（`hcv`）。 -/
theorem consSRVF_hashEwiCR_set1 {cv : Nat → Nat → List Value} {len L q p1 r1 i1 : Nat} {H : Heap} {ws x : List Value}
    (hq : q + 1 = H.length) (hg : arrGet H q = some ws) (hw1 : ws[1]? = some (.ref "Array" p1))
    (hp1 : arrGet H p1 = some [.ref "Array" r1, .int (i1 : Int)]) (hpr : p1 ≠ r1)
    (hne : ∀ t (ht : t < ws.length), t ≠ 1 → ¬ pairArrs H ws[t] r1)
    (hx : ∀ j, j + 1 = i1 → x = cv (j + 1) i1) (hcv : ∀ j t, 2 ≤ t → cv (j + 1) (j + t) = cv j (j + t)) :
    consSRVF pairArrs (hashEwiCR cv len) L H (H.set r1 (.arr x)) := by
  have hlast := getLast_of_arrGet hq hg
  refine ⟨fun p _ _ hnc => ?_, fun j ws' hl t ht ht0 M L' _ _ hL' hr => ?_⟩
  · by_cases hpp : r1 = p
    · subst hpp
      exact absurd ⟨ws, hlast, _, List.mem_of_getElem? hw1, p1, rfl, .inr ⟨_, hp1, by simp⟩⟩ hnc
    · exact List.getElem?_set_ne hpp
  · rw [hlast] at hl
    cases hl
    obtain ⟨p, r, hv, hMp, hMr, hlt, hgp, hgr⟩ := hr
    have hpL : p < (H.take L').length := arrGet_lt hgp
    have hrL : r < (H.take L').length := arrGet_lt hgr
    have hgp' := arrGet_of_take hgp
    refine ⟨p, r, hv, hMp, hMr, hlt, ?_, ?_⟩
    · rw [List.take_set]
      by_cases ht1 : t = 1
      · subst ht1
        have hp : p = p1 := by
          rw [List.getElem?_eq_getElem ht, hv] at hw1; cases hw1; rfl
        subst hp
        rw [arrGet_set_ne (Ne.symm hpr)]; exact hgp
      · have hne' : r1 ≠ p := fun he => hne t ht ht1 ⟨p, hv, .inl he⟩
        rw [arrGet_set_ne hne']; exact hgp
    · rw [List.take_set]
      by_cases ht1 : t = 1
      · subst ht1
        have hp : p = p1 := by
          rw [List.getElem?_eq_getElem ht, hv] at hw1; cases hw1; rfl
        subst hp
        rw [hp1] at hgp'
        simp only [Option.some.injEq, List.cons.injEq, Value.ref.injEq, Value.int.injEq, and_true, true_and] at hgp'
        obtain ⟨rfl, hji⟩ := hgp'
        have hji' : j + 1 = i1 := by omega
        rw [arrGet_set_self hrL, hx j hji', hji']
      · have hne' : r1 ≠ r := fun he => hne t ht ht1 ⟨p, hv, .inr ⟨_, hgp', by rw [he]; simp⟩⟩
        rw [arrGet_set_ne hne', hgr, hcv j t (by omega)]

end SpinelSem
