import SpinelSem.EnumrConsMutateLemmas
import SpinelSem.ArrEwiSliceConsLemmas

/-!
# 配列・Range の `each_with_index.each_cons` で窓の配列をブロックが書き換える形

docs/decisions/2026-12-13-arr-ewi-mutate.md。`EnumrConsMutateLemmas` の `enumr_each_cons_stopsETXSG`（窓の回ごとの約束 `consSR`）を、
配列・Range の `each_with_index` の Enumerator に `each_cons` を重ねた形に当てはめる。値の関係 `ewiR ys M` は、ヒープの `M` 以上の番地
（渡す `[x, 番号]` の配列）だけで決まる（`ewiR_loc`）ので、そのまま入る。

- `ewiR_loc`: `ewiR ys M` は、ヒープの `M` 以上・長さ未満の番地だけで決まる
- `arr_ewi_cons_chunkStopsETXSG`・`range_ewi_cons_chunkStopsETXSG`: `xs.each_with_index.each_cons(n)`・`(lo..up).each_with_index.each_cons(n)`
  の Enumerator の `%each_pack` を `ChunkStopsETXSG`（`SR` は `consSR`）で
-/

namespace SpinelSem

/-- `ewiR ys M` は、番地 `M` 以上でヒープの長さ未満の番地だけで決まる。 -/
theorem ewiR_loc {ys : List Value} {M i : Nat} {H H' : Heap} {v : Value}
    (hr : ewiR ys M i H v) (hag : ∀ p, M ≤ p → p < H.length → H'[p]? = H[p]?) : ewiR ys M i H' v := by
  obtain ⟨p, hv, hp, hi, hg⟩ := hr
  refine ⟨p, hv, hp, hi, ?_⟩
  unfold SpinelSem.arrGet at hg ⊢; rw [hag p hp (arrGet_lt hg)]; exact hg

/-- `ewiR ys M` の値の配列は、番地 `M` 以上でヒープの長さ未満。 -/
theorem ewiR_pos {ys : List Value} {M i p : Nat} {H : Heap} {v : Value} (hr : ewiR ys M i H v) (hv : v = .ref "Array" p) :
    M ≤ p ∧ p < H.length := by
  obtain ⟨p', hv', hp, hi, hg⟩ := hr
  rw [hv'] at hv; cases hv
  exact ⟨hp, arrGet_lt hg⟩

/-- **`xs.each_with_index.each_cons(n)` の Enumerator の `%each_pack`（ブロックが窓の配列を書き換えてよい形）**:
`arr_ewi_cons_chunkStopsETX` の `ChunkStopsETXSG` 版。利用者のブロックは、Enumerator と配列のほかの番地 `W`（呼び出しより後ろの番地を
入れてもよい）を書き換えてよいが、窓の回ごとに、渡された窓の配列とそれより後ろの番地のほかは呼び出しより後ろの番地を書き換えない
（`consSR`）。 -/
theorem arr_ewi_cons_chunkStopsETXSG {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a b ba n : Nat}
    {fs : List (String × Value)} {ys : List Value} {g : Value} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hms2 : NoDef ms "Enumerator#each_cons&")
    (haW : ¬ W a) (hbW : ¬ W b) (hyW : ¬ W ba)
    (hO : EnumObj h b (.ref "Array" ba) (.sym "each_with_index") g) (hya : arrGet h ba = some ys)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hfuel : ys.length < c.fuel) (hn : 0 < n) (hn' : n < 2 ^ 62) :
    ChunkStopsETXSG B X W (fun _ => False) (consSR h.length) (fun _ _ => True) (fun _ _ => True)
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (ys.length + 1 - n)
      (heldConsLR (fun i M H v => ewiR ys M i H v) n h.length) :=
  enumr_cons_enumr_chunkStopsETXSG (hms "Enumerator#%each_pack&" (by decide)) haW hf hrecv hmeth harg
    (enumr_each_cons_stopsETXSG hms2 hn hn' (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hfuel) (fun _ hj => hj.elim)
      (fun _ _ _ _ _ hr _ hag => ewiR_loc hr hag) (fun _ _ _ _ _ hr hv => ewiR_pos hr hv)
      (arr_ewi_pack_stopsETXM (k := k) hms (fun hx => hx.elim hbW (fun h => by have := hO.lt; omega))
        (fun hx => hx.elim hyW (fun h => by have := arrGet_lt hya; omega)) hO hya hfuel))

/-- **`(lo..up).each_with_index.each_cons(n)` の Enumerator の `%each_pack`（ブロックが窓の配列を書き換えてよい形）**:
`arr_ewi_cons_chunkStopsETXSG` の受け手が Range の形。 -/
theorem range_ewi_cons_chunkStopsETXSG {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a b n : Nat}
    {fs : List (String × Value)} {lo up : Int} {x : Bool} {g : Value} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hms2 : NoDef ms "Enumerator#each_cons&")
    (haW : ¬ W a) (hbW : ¬ W b)
    (hO : EnumObj h b (.range lo up x) (.sym "each_with_index") g)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hfuel : rangeLen lo up x < c.fuel) (hn : 0 < n) (hn' : n < 2 ^ 62) :
    ChunkStopsETXSG B X W (fun _ => False) (consSR h.length) (fun _ _ => True) (fun _ _ => True)
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h ((rangeVals lo up x).length + 1 - n)
      (heldConsLR (fun i M H v => ewiR (rangeVals lo up x) M i H v) n h.length) :=
  enumr_cons_enumr_chunkStopsETXSG (hms "Enumerator#%each_pack&" (by decide)) haW hf hrecv hmeth harg
    (enumr_each_cons_stopsETXSG hms2 hn hn'
      (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by simpa using hfuel)) (fun _ hj => hj.elim)
      (fun _ _ _ _ _ hr _ hag => ewiR_loc hr hag) (fun _ _ _ _ _ hr hv => ewiR_pos hr hv)
      (range_ewi_pack_stopsETXM (k := k) hms (fun hx => hx.elim hbW (fun h => by have := hO.lt; omega)) hO hfuel))

end SpinelSem
