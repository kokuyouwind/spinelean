import SpinelSem.EnumrConsFreshLemmas
import SpinelSem.HashEwiPackLemmas

/-!
# Hash の `each_with_index` の Enumerator に重ねた `each_slice`・`each_cons`

docs/decisions/2026-12-12-hash-ewi-slice-cons.md。`h.each_with_object(g).each_slice(n)`・`each_cons(n)`（`EnumrSliceFreshLemmas`・
`EnumrConsFreshLemmas`）の memo を番号にした形。Hash の `each_with_index` の Enumerator の `%each_pack` も、回すたびに新しい配列
`[組の配列, i]` を作って渡す（`hash_ewi_pack_stopsETXIM`）ので、同じ `ChunkStopsETXM` の補題に入れられる。

- `hashEwiR_stab`: `hashEwiR es M` は、ヒープの `M` より前の番地だけの書き換えで崩れない
- `hash_ewi_slice_chunkStopsETX`: `h.each_with_index.each_slice(n)` の Enumerator の `%each_pack`。`heldEwi_at` はその区切りの中身
- `hash_ewi_cons_chunkStopsETX`: `h.each_with_index.each_cons(n)` の Enumerator の `%each_pack`。`heldEwiC_at` はその窓の中身
-/

namespace SpinelSem

/-- `hashEwiR es M` は、ヒープの `M` より前の番地だけの書き換えで崩れない（渡す2つの配列は `M` 以上）。 -/
theorem hashEwiR_stab {es : List (Value × Value)} {M i : Nat} {H H' : Heap} {v : Value} {Xw : Nat → Prop}
    (hr : hashEwiR es M i H v) (hu : HeapUpd Xw H H') (hX : ∀ p, p < H.length → Xw p → p < M) :
    hashEwiR es M i H' v := by
  obtain ⟨p, q, kv, he, hv, hp, hq, hg1, hg2⟩ := hr
  have hp' : ¬ Xw p := fun hx => by have := hX p (arrGet_lt hg1) hx; omega
  have hq' : ¬ Xw q := fun hx => by have := hX q (arrGet_lt hg2) hx; omega
  exact ⟨p, q, kv, he, hv, hp, hq, hu.arrGet hp' hg1, hu.arrGet hq' hg2⟩

/-- **`h.each_with_index.each_slice(n)` の Enumerator の `%each_pack`**: `hash_ewo_slice_chunkStopsETX` の `each_with_index` 版。
番地 `b` の Enumerator が番地 `ha` の Hash（組の列 `es`）の `each_with_index` を覚え、番地 `a` の Enumerator が `b` の `each_slice(n)`
（`0 < n < 2^62`）を覚えていれば、`a` の `%each_pack` は、`[組の配列, 番号]` を `n` 個ずつに区切った、呼び出しより後ろの新しい配列を
順に渡す（`heldSliceR`。`j` 番目の区切りの `t` 番目の値は `hashEwiR es M (j * n + t)`）。回しているあいだだけ Hash の番地を書き換え、
`break`・例外で抜けても戻す。利用者のブロックは、呼び出しより前の番地のうち Enumerator と Hash のほかの番地 `W` を書き換えてよい。
番号（組の数まで）が整数のモードに収まること。 -/
theorem hash_ewi_slice_chunkStopsETX {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a b ha n : Nat}
    {fs : List (String × Value)} {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Hash#each_with_index&")
    (hms2 : NoDef ms "Enumerator#each_slice&") (hWt : ∀ j, W j → j < h.length) (haW : ¬ W a) (hbW : ¬ W b) (hhW : ¬ W ha)
    (hO : EnumObj h b (.ref "Hash" ha) (.sym "each_with_index") .nil)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_slice") (harg : Env.lookup fs enumrArg = .int n)
    (hh : hashGet h ha = some (es, d, m)) (hfuel : es.length < c.fuel) (hfit : ∀ j : Nat, j ≤ es.length → Fits c.mode j)
    (hn : 0 < n) (hn' : n < 2 ^ 62) :
    ChunkStopsETX B X W (· = ha) (fun y s => table ms (k + 6) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (sliceLen es.length n)
      (heldSliceR (fun i M H v => hashEwiR es M i H v ∧ h.length ≤ M) es.length n h.length) := by
  have hbl : b < h.length := by obtain ⟨_, hfb, -⟩ := hO; exact fieldsGet_lt hfb
  have hal : ha < h.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  exact enumr_slice_enumr_chunkStopsETX (k := k + 2) hms0 haW hf hrecv hmeth harg
    (enumr_each_slice_stopsETXM (k := k + 2) hms2 hn hn' hWt (fun j hj => hj ▸ hal)
      (fun _ _ _ _ _ _ ⟨hr, hM⟩ hu hX => ⟨hashEwiR_stab hr hu hX, hM⟩)
      (chunkStopsETXM_mono_R (fun _ _ _ _ hr => hr.1)
        (hash_ewi_pack_stopsETXIM (k := k) (L0 := h.length) hms0 hms1 (fun hx => hx.elim hbW (fun h => by omega))
          (fun hx => hx.elim hhW (fun h => by omega)) hO hh hfuel hfit)))

/-- **区切りの `t` 番目の `[組の配列, 番号]`**: `hash_ewi_slice_chunkStopsETX` が渡す `j` 番目の区切り `v` は番地 `L` 以上の配列 `q` で、
その `t` 番目（`t` は区切りの長さより前）は番地 `L` 以上の配列 `p` の `[組の配列, j * n + t]`、組の配列 `qq` も番地 `L` 以上で、中身は
`es` の `j * n + t` 番目の組 `[k, v]`。 -/
theorem heldEwi_at {es : List (Value × Value)} {N n L j : Nat} {H : Heap} {v : Value}
    (hr : heldSliceR (fun i M H v => hashEwiR es M i H v ∧ L ≤ M) N n L j H v) {t : Nat} (ht : t < min n (N - j * n)) :
    ∃ q ps p qq, v = .ref "Array" q ∧ L ≤ q ∧ arrGet H q = some ps ∧ arrIndex ps t = .ref "Array" p ∧ L ≤ p ∧ L ≤ qq ∧
      arrGet H p = some [.ref "Array" qq, .int ((j * n + t : Nat) : Int)] ∧
      ∃ hjt : j * n + t < es.length, arrGet H qq = some [es[j * n + t].1, es[j * n + t].2] := by
  obtain ⟨q, ps, hv, hq, hg, hl, hp⟩ := hr
  have htl : t < ps.length := by rw [hl]; exact ht
  obtain ⟨M, -, ⟨p, qq, kv, he, hv', hpM, hqM, hg1, hg2⟩, hLM⟩ := hp t htl
  have hjt : j * n + t < es.length := (List.getElem?_eq_some_iff.1 he).1
  have hkv : kv = es[j * n + t] := by
    rw [List.getElem?_eq_getElem hjt] at he
    exact (Option.some.inj he).symm
  subst hkv
  exact ⟨q, ps, p, qq, hv, hq, hg, by rw [arrIndex_of_lt ps htl]; exact hv', by omega, by omega, hg1, hjt, hg2⟩

/-- **`h.each_with_index.each_cons(n)` の Enumerator の `%each_pack`**: `hash_ewi_slice_chunkStopsETX` の `each_cons` 版。
`a` の `%each_pack` は、`[組の配列, 番号]` の長さ `n` の窓を、呼び出しより後ろの新しい配列にして順に渡す（`heldConsR`。`j` 番目の窓の
`t` 番目の値は `hashEwiR es M (j + t)`）。 -/
theorem hash_ewi_cons_chunkStopsETX {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a b ha n : Nat}
    {fs : List (String × Value)} {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Hash#each_with_index&")
    (hms2 : NoDef ms "Enumerator#each_cons&") (hWt : ∀ j, W j → j < h.length) (haW : ¬ W a) (hbW : ¬ W b) (hhW : ¬ W ha)
    (hO : EnumObj h b (.ref "Hash" ha) (.sym "each_with_index") .nil)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hh : hashGet h ha = some (es, d, m)) (hfuel : es.length < c.fuel) (hfit : ∀ j : Nat, j ≤ es.length → Fits c.mode j)
    (hn : 0 < n) (hn' : n < 2 ^ 62) :
    ChunkStopsETX B X W (· = ha) (fun y s => table ms (k + 6) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (es.length + 1 - n)
      (heldConsR (fun i M H v => hashEwiR es M i H v ∧ h.length ≤ M) n h.length) := by
  have hbl : b < h.length := by obtain ⟨_, hfb, -⟩ := hO; exact fieldsGet_lt hfb
  have hal : ha < h.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  exact enumr_cons_enumr_chunkStopsETX (k := k + 2) hms0 haW hf hrecv hmeth harg
    (enumr_each_cons_stopsETXM (k := k + 2) hms2 hn hn' (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hfuel) hWt
      (fun j hj => hj ▸ hal)
      (fun _ _ _ _ _ _ ⟨hr, hM⟩ hu hX => ⟨hashEwiR_stab hr hu hX, hM⟩)
      (chunkStopsETXM_mono_R (fun _ _ _ _ hr => hr.1)
        (hash_ewi_pack_stopsETXIM (k := k) (L0 := h.length) hms0 hms1 (fun hx => hx.elim hbW (fun h => by omega))
          (fun hx => hx.elim hhW (fun h => by omega)) hO hh hfuel hfit)))

/-- **窓の `t` 番目の `[組の配列, 番号]`**: `hash_ewi_cons_chunkStopsETX` が渡す `j` 番目の窓 `v` は番地 `L` 以上の配列 `q` で、
その `t` 番目（`t < n`）は番地 `L` 以上の配列 `p` の `[組の配列, j + t]`、組の配列 `qq` も番地 `L` 以上で、中身は `es` の `j + t` 番目の組。 -/
theorem heldEwiC_at {es : List (Value × Value)} {n L j : Nat} {H : Heap} {v : Value}
    (hr : heldConsR (fun i M H v => hashEwiR es M i H v ∧ L ≤ M) n L j H v) {t : Nat} (ht : t < n) :
    ∃ q ps p qq, v = .ref "Array" q ∧ L ≤ q ∧ arrGet H q = some ps ∧ arrIndex ps t = .ref "Array" p ∧ L ≤ p ∧ L ≤ qq ∧
      arrGet H p = some [.ref "Array" qq, .int ((j + t : Nat) : Int)] ∧
      ∃ hjt : j + t < es.length, arrGet H qq = some [es[j + t].1, es[j + t].2] := by
  obtain ⟨q, ps, hv, hq, hg, hl, hp⟩ := hr
  have htl : t < ps.length := by rw [hl]; exact ht
  obtain ⟨M, -, ⟨p, qq, kv, he, hv', hpM, hqM, hg1, hg2⟩, hLM⟩ := hp t htl
  have hjt : j + t < es.length := (List.getElem?_eq_some_iff.1 he).1
  have hkv : kv = es[j + t] := by
    rw [List.getElem?_eq_getElem hjt] at he
    exact (Option.some.inj he).symm
  subst hkv
  exact ⟨q, ps, p, qq, hv, hq, hg, by rw [arrIndex_of_lt ps htl]; exact hv', by omega, by omega, hg1, hjt, hg2⟩

end SpinelSem
