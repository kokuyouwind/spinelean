import SpinelSem.HashEwiConsCarryLemmas

/-!
# Hash の `each_with_object.each_cons` で窓の値の組の配列をブロックが書き換えて持ち越す形

docs/decisions/2026-12-13-hash-ewo-cons-carry.md。`HashEwiConsCarryLemmas` の `each_with_index` 版を `each_with_object(g)` の Enumerator に
写したもの。値は `[組の配列, memo]` で、memo は呼び出しより前の番地なので、値が持つ番地を値の配列と組の配列（最初の要素の配列）に絞る
（`headArrs`。`pairArrs` だと memo の番地も入り、`enumr_each_cons_stopsETXSGVF` の前提 `hfp` を満たさない）。

- `headArrs H v x`: 値 `v` が番地 `p` の配列で、`x` は `p` か、`p` の配列の先頭の配列の番地
- `hashEwoCR cv g len`: 版 `j` の `i` 番目の値は `[組の配列, g]` の配列で、組の配列の中身は `cv j i`
- `hash_ewo_cons_chunkStopsETXSGV`: `h.each_with_object(g).each_cons(n)` の Enumerator の `%each_pack` を `ChunkStopsETXSG`（`SR` は `consSRVF headArrs`）で
- `heldHashEwoCR_at`: 窓の `t` 番目の値の中身
- `consSRVF_hashEwoCR_set1`: ブロックが窓の2番目の値の組の配列だけを書き換えたときの `consSRVF`
-/

namespace SpinelSem

/-- **値が持つ配列の番地（先頭の要素まで）**: 値 `v` が番地 `p` の配列で、`x` は `p` か、`p` の配列の先頭の要素の配列の番地。 -/
def headArrs (H : Heap) (v : Value) (x : Nat) : Prop :=
  ∃ p, v = .ref "Array" p ∧ (x = p ∨ ∃ vs, arrGet H p = some vs ∧ vs[0]? = some (.ref "Array" x))

/-- **版つきの Hash の `each_with_object(g)` の値**: 版 `j` の `i` 番目の値は、番地 `M` 以上の配列 `[組の配列, g]`（`i < len`）で、
組の配列も番地 `M` 以上、中身は `cv j i`。 -/
def hashEwoCR (cv : Nat → Nat → List Value) (g : Value) (len : Nat) : Nat → Nat → Nat → Heap → Value → Prop :=
  fun j i M H v => ∃ p q, v = .ref "Array" p ∧ M ≤ p ∧ M ≤ q ∧ i < len ∧
    arrGet H p = some [.ref "Array" q, g] ∧ arrGet H q = some (cv j i)

theorem hashEwoCR_loc {cv : Nat → Nat → List Value} {g : Value} {len j i M : Nat} {H H' : Heap} {v : Value}
    (hr : hashEwoCR cv g len j i M H v) (hag : ∀ p, M ≤ p → p < H.length → H'[p]? = H[p]?) :
    hashEwoCR cv g len j i M H' v := by
  obtain ⟨p, q, hv, hp, hq, hi, hg1, hg2⟩ := hr
  refine ⟨p, q, hv, hp, hq, hi, ?_, ?_⟩
  · unfold SpinelSem.arrGet at hg1 ⊢; rw [hag p hp (arrGet_lt hg1)]; exact hg1
  · unfold SpinelSem.arrGet at hg2 ⊢; rw [hag q hq (arrGet_lt hg2)]; exact hg2

theorem hashEwoCR_pos {cv : Nat → Nat → List Value} {g : Value} {len j i M : Nat} {H : Heap} {v : Value}
    (hr : hashEwoCR cv g len j i M H v) : ∃ p, v = .ref "Array" p ∧ M ≤ p ∧ p < H.length := by
  obtain ⟨p, q, hv, hp, _, _, hg, _⟩ := hr
  exact ⟨p, hv, hp, arrGet_lt hg⟩

/-- `hashEwoCR` の値が持つ配列（`headArrs`）は、番地 `M` 以上で、関係が成り立つヒープの長さ未満。 -/
theorem hashEwoCR_fp {cv : Nat → Nat → List Value} {g : Value} {len j i M L x : Nat} {H : Heap} {v : Value}
    (hr : hashEwoCR cv g len j i M (H.take L) v) (hf : headArrs H v x) : M ≤ x ∧ x < L := by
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

theorem hashEwoCR_of_hashEwoR {cv : Nat → Nat → List Value} {es : List (Value × Value)} {g : Value} {n M i : Nat} {H : Heap}
    {v : Value} (hcv : ∀ i (hi : i < es.length), cv (i + 1 - n) i = [es[i].1, es[i].2]) (hr : hashEwoR es g M i H v) :
    hashEwoCR cv g es.length (i + 1 - n) i M H v := by
  obtain ⟨p, q, kv, he, hv, hp, hq, hg1, hg2⟩ := hr
  have hi : i < es.length := (List.getElem?_eq_some_iff.1 he).1
  have hkv : es[i] = kv := (List.getElem?_eq_some_iff.1 he).2
  exact ⟨p, q, hv, hp, hq, hi, hg1, by rw [hcv i hi, hkv]; exact hg2⟩

/-- **`h.each_with_object(g).each_cons(n)` の Enumerator の `%each_pack`（ブロックが窓の値の組の配列を書き換えて次の窓に持ち越す形）**:
`hash_ewo_cons_chunkStopsETXSG` の値の関係を版つきの `hashEwoCR cv g` にし、ブロックが書き換えてよい番地を値の組の配列まで広げたもの
（`consSRVF headArrs`）。`cv (i + 1 - n) i` は元の組 `[キー, 値]`（`hcv`）。 -/
theorem hash_ewo_cons_chunkStopsETXSGV {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a b ha n : Nat} {g : Value}
    {fs : List (String × Value)} {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    {cv : Nat → Nat → List Value}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Hash#each_with_object&")
    (hms2 : NoDef ms "Enumerator#each_cons&") (haW : ¬ W a) (hbW : ¬ W b) (hhW : ¬ W ha)
    (hO : EnumObj h b (.ref "Hash" ha) (.sym "each_with_object") g)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hh : hashGet h ha = some (es, d, m)) (hfuel : es.length < c.fuel) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hcv : ∀ i (hi : i < es.length), cv (i + 1 - n) i = [es[i].1, es[i].2]) :
    ChunkStopsETXSG B X W (· = ha) (consSRVF headArrs (hashEwoCR cv g es.length) h.length) (fun _ _ => True)
      (fun _ _ => True)
      (fun y s => table ms (k + 6) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (es.length + 1 - n)
      (heldConsLRV (hashEwoCR cv g es.length) n h.length) := by
  have hbl : b < h.length := by obtain ⟨_, hfb, -⟩ := hO; exact fieldsGet_lt hfb
  have hal : ha < h.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  exact enumr_cons_enumr_chunkStopsETXSG (k := k + 2) hms0 haW hf hrecv hmeth harg
    (enumr_each_cons_stopsETXSGVF (k := k + 2) hms2 hn hn' (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hfuel)
      (fun j hj => hj ▸ hal)
      (fun _ _ _ _ _ _ hr _ hag => hashEwoCR_loc hr hag) (fun _ _ _ _ _ hr => hashEwoCR_pos hr)
      (fun _ _ _ _ _ _ _ hr hf => hashEwoCR_fp hr hf)
      (chunkStopsETXM_mono_R (fun _ _ _ _ hr => hashEwoCR_of_hashEwoR hcv hr.1.1)
        (hash_ewo_pack_stopsETXIM (k := k) (L0 := h.length) hms0 hms1 (fun hx => hx.elim hbW (fun h => by omega))
          (fun hx => hx.elim hhW (fun h => by omega)) hO hh hfuel)))

/-- 窓（`heldConsLRV (hashEwoCR cv g len)`）の `t` 番目の値は、番地 `L` 以上の配列 `[組の配列, g]` で、組の配列も番地 `L` 以上、
中身は `cv j (j + t)`。 -/
theorem heldHashEwoCR_at {cv : Nat → Nat → List Value} {g : Value} {len n L j : Nat} {H : Heap} {v : Value}
    (hr : heldConsLRV (hashEwoCR cv g len) n L j H v) {t : Nat} (ht : t < n) :
    ∃ q ps p r, v = .ref "Array" q ∧ q + 1 = H.length ∧ arrGet H q = some ps ∧ ps.length = n ∧
      arrIndex ps t = .ref "Array" p ∧ L ≤ p ∧ L ≤ r ∧ j + t < len ∧
      arrGet H p = some [.ref "Array" r, g] ∧ arrGet H r = some (cv j (j + t)) := by
  obtain ⟨⟨q, ps, hv, -, hg, hl, hp⟩, hql⟩ := hr
  have htl : t < ps.length := by rw [hl]; exact ht
  obtain ⟨M, hLM, p, r, hv', hpM, hrM, hjt, hg1, hg2⟩ := hp t htl
  exact ⟨q, ps, p, r, hv, hql q hv, hg, hl, by rw [arrIndex_of_lt ps htl]; exact hv', by omega, by omega, hjt, hg1, hg2⟩

/-- **窓の2番目の値の組の配列だけを書き換えたときの `consSRVF`**: ヒープの最後の番地 `q` の窓 `ws` の2番目が番地 `p1` の配列
`[組の配列 r1, g]` で、ほかの値はどれも `r1` を持たないとき（`headArrs`）、`r1` を `x` に書き換えたヒープは
`consSRVF headArrs (hashEwoCR cv g len)` を満たす。`x` は、窓が `j` 番目なら版 `j + 1` の組 `cv (j + 1) (j + 1)`（`hx`。窓の番号は
組の中身から決める。`j + 1 < len`）。3番目より後ろの値は、版が進んでも `cv` が変わらないこと（`hcv`）。 -/
theorem consSRVF_hashEwoCR_set1 {cv : Nat → Nat → List Value} {g : Value} {len L q p1 r1 : Nat} {H : Heap}
    {ws x : List Value}
    (hq : q + 1 = H.length) (hg : arrGet H q = some ws) (hw1 : ws[1]? = some (.ref "Array" p1))
    (hp1 : arrGet H p1 = some [.ref "Array" r1, g]) (hpr : p1 ≠ r1)
    (hne : ∀ t (ht : t < ws.length), t ≠ 1 → ¬ headArrs H ws[t] r1)
    (hx : ∀ j, j + 1 < len → arrGet H r1 = some (cv j (j + 1)) → x = cv (j + 1) (j + 1))
    (hcv : ∀ j t, 2 ≤ t → cv (j + 1) (j + t) = cv j (j + t)) :
    consSRVF headArrs (hashEwoCR cv g len) L H (H.set r1 (.arr x)) := by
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
        simp only [Option.some.injEq, List.cons.injEq, Value.ref.injEq, true_and, and_true] at hgp'
        subst hgp'
        rw [arrGet_set_self hrL, hx j hlt (arrGet_of_take hgr)]
      · have hne' : r1 ≠ r := fun he => hne t ht ht1 ⟨p, hv, .inr ⟨_, hgp', by rw [he]; simp⟩⟩
        rw [arrGet_set_ne hne', hgr, hcv j t (by omega)]

end SpinelSem
