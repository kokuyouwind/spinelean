import SpinelSem.EnumrConsMutateLemmas
import SpinelSem.HashEwiSliceConsLemmas

/-!
# Hash の `each_with_index.each_cons` で窓の配列をブロックが書き換える形

docs/decisions/2026-12-13-enumr-cons-head-mutate.md。`EnumrConsMutateLemmas` の `enumr_each_cons_stopsETXSG`（窓の回ごとの約束 `consSR`）を、
Hash の `each_with_index` の Enumerator に `each_cons` を重ねた形に当てはめる。値の関係 `hashEwiR es M` は、ヒープの `M` 以上の番地
（渡す `[組の配列, 番号]` と組の配列）だけで決まる（`hashEwiR_loc`）。

- `hashEwiR_loc`・`hashEwiR_pos`: `hashEwiR es M` は、ヒープの `M` 以上・長さ未満の番地だけで決まり、値の配列はその範囲にある
- `hash_ewi_cons_chunkStopsETXSG`: `h.each_with_index.each_cons(n)` の Enumerator の `%each_pack` を `ChunkStopsETXSG`（`SR` は `consSR`）で
-/

namespace SpinelSem

/-- `hashEwiR es M` は、番地 `M` 以上でヒープの長さ未満の番地だけで決まる。 -/
theorem hashEwiR_loc {es : List (Value × Value)} {M i : Nat} {H H' : Heap} {v : Value}
    (hr : hashEwiR es M i H v) (hag : ∀ p, M ≤ p → p < H.length → H'[p]? = H[p]?) : hashEwiR es M i H' v := by
  obtain ⟨p, q, kv, he, hv, hp, hq, hg1, hg2⟩ := hr
  refine ⟨p, q, kv, he, hv, hp, hq, ?_, ?_⟩
  · unfold SpinelSem.arrGet at hg1 ⊢; rw [hag p hp (arrGet_lt hg1)]; exact hg1
  · unfold SpinelSem.arrGet at hg2 ⊢; rw [hag q hq (arrGet_lt hg2)]; exact hg2

/-- `hashEwiR` の値の配列は、番地 `M` 以上でヒープの長さ未満。 -/
theorem hashEwiR_pos {es : List (Value × Value)} {M i p : Nat} {H : Heap} {v : Value}
    (hr : hashEwiR es M i H v) (hv : v = .ref "Array" p) : M ≤ p ∧ p < H.length := by
  obtain ⟨p', q, kv, he, hv', hp, hq, hg1, hg2⟩ := hr
  rw [hv'] at hv; cases hv
  exact ⟨hp, arrGet_lt hg1⟩

/-- **`h.each_with_index.each_cons(n)` の Enumerator の `%each_pack`（ブロックが窓の配列を書き換えてよい形）**:
`hash_ewi_cons_chunkStopsETX` の `ChunkStopsETXSG` 版。利用者のブロックは、Enumerator と Hash のほかの番地 `W`（呼び出しより後ろの番地を
入れてもよい）を書き換えてよいが、窓の回ごとに、渡された窓の配列とそれより後ろの番地と窓の先頭の `[組の配列, 番号]` のほかは、
呼び出しより後ろの番地を書き換えない（`consSR`）。 -/
theorem hash_ewi_cons_chunkStopsETXSG {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a b ha n : Nat}
    {fs : List (String × Value)} {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Hash#each_with_index&")
    (hms2 : NoDef ms "Enumerator#each_cons&") (haW : ¬ W a) (hbW : ¬ W b) (hhW : ¬ W ha)
    (hO : EnumObj h b (.ref "Hash" ha) (.sym "each_with_index") .nil)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hh : hashGet h ha = some (es, d, m)) (hfuel : es.length < c.fuel) (hfit : ∀ j : Nat, j ≤ es.length → Fits c.mode j)
    (hn : 0 < n) (hn' : n < 2 ^ 62) :
    ChunkStopsETXSG B X W (· = ha) (consSR h.length) (fun _ _ => True) (fun _ _ => True)
      (fun y s => table ms (k + 6) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (es.length + 1 - n)
      (heldConsLR (fun i M H v => hashEwiR es M i H v ∧ h.length ≤ M) n h.length) := by
  have hbl : b < h.length := by obtain ⟨_, hfb, -⟩ := hO; exact fieldsGet_lt hfb
  have hal : ha < h.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  exact enumr_cons_enumr_chunkStopsETXSG (k := k + 2) hms0 haW hf hrecv hmeth harg
    (enumr_each_cons_stopsETXSG (k := k + 2) hms2 hn hn' (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hfuel)
      (fun j hj => hj ▸ hal)
      (fun _ _ _ _ _ ⟨hr, hM⟩ _ hag => ⟨hashEwiR_loc hr hag, hM⟩)
      (fun _ _ _ _ _ ⟨hr, _⟩ hv => hashEwiR_pos hr hv)
      (chunkStopsETXM_mono_R (fun _ _ _ _ hr => hr.1)
        (hash_ewi_pack_stopsETXIM (k := k) (L0 := h.length) hms0 hms1 (fun hx => hx.elim hbW (fun h => by omega))
          (fun hx => hx.elim hhW (fun h => by omega)) hO hh hfuel hfit)))

end SpinelSem
