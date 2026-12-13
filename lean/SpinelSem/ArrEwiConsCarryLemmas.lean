import SpinelSem.EnumrConsCarryLemmas
import SpinelSem.ArrEwiConsMutateLemmas

/-!
# 配列・Range の `each_with_index.each_cons` で窓の2番目より後ろの値をブロックが書き換える形

docs/decisions/2026-12-13-enumr-cons-carry.md。`EnumrConsCarryLemmas` の `enumr_each_cons_stopsETXSGV`（版つきの値の関係）を、配列・Range の
`each_with_index` の Enumerator に `each_cons` を重ねた形に当てはめる。

- `ewiCR cv len`: 版 `j` の `i` 番目の値は `[cv j i, i]` の配列（`cv` は版ごとの値。ブロックが書き換えた値を `cv` で言う）
- `arr_ewi_cons_chunkStopsETXSGV`・`range_ewi_cons_chunkStopsETXSGV`: `xs.each_with_index.each_cons(n)`・`(lo..up).each_with_index.each_cons(n)`
  の Enumerator の `%each_pack` を `ChunkStopsETXSG`（`SR` は `consSRV`）で
- `heldEwiCR_at`: 窓の `t` 番目の値の中身
- `consSRV_ewiCR_set1`: ブロックが窓の2番目の値（`s[1]`）の配列だけを書き換えたときの `consSRV`
-/

namespace SpinelSem

/-- **版つきの `each_with_index` の値**: 版 `j` の `i` 番目の値は、番地 `M` 以上の配列 `[cv j i, i]`（`i < len`）。 -/
def ewiCR (cv : Nat → Nat → Value) (len : Nat) : Nat → Nat → Nat → Heap → Value → Prop :=
  fun j i M H v => ∃ p, v = .ref "Array" p ∧ M ≤ p ∧ i < len ∧ arrGet H p = some [cv j i, .int (i : Int)]

theorem ewiCR_loc {cv : Nat → Nat → Value} {len j i M : Nat} {H H' : Heap} {v : Value}
    (hr : ewiCR cv len j i M H v) (hag : ∀ p, M ≤ p → p < H.length → H'[p]? = H[p]?) : ewiCR cv len j i M H' v := by
  obtain ⟨p, hv, hp, hi, hg⟩ := hr
  refine ⟨p, hv, hp, hi, ?_⟩
  unfold SpinelSem.arrGet at hg ⊢; rw [hag p hp (arrGet_lt hg)]; exact hg

theorem ewiCR_pos {cv : Nat → Nat → Value} {len j i M : Nat} {H : Heap} {v : Value} (hr : ewiCR cv len j i M H v) :
    ∃ p, v = .ref "Array" p ∧ M ≤ p ∧ p < H.length := by
  obtain ⟨p, hv, hp, -, hg⟩ := hr
  exact ⟨p, hv, hp, arrGet_lt hg⟩

theorem ewiCR_of_ewiR {cv : Nat → Nat → Value} {ys : List Value} {n M i : Nat} {H : Heap} {v : Value}
    (hcv : ∀ i (hi : i < ys.length), cv (i + 1 - n) i = ys[i]) (hr : ewiR ys M i H v) :
    ewiCR cv ys.length (i + 1 - n) i M H v := by
  obtain ⟨p, hv, hp, hi, hg⟩ := hr
  exact ⟨p, hv, hp, hi, by rw [hcv i hi]; exact hg⟩

/-- **`xs.each_with_index.each_cons(n)` の Enumerator の `%each_pack`（ブロックが窓の中の値を書き換えて次の窓に持ち越す形）**:
`arr_ewi_cons_chunkStopsETXSG` の値の関係を版つきの `ewiCR cv` にしたもの。`cv (i + 1 - n) i` は元の値 `ys[i]`（`hcv`）。 -/
theorem arr_ewi_cons_chunkStopsETXSGV {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a b ba n : Nat}
    {fs : List (String × Value)} {ys : List Value} {g : Value} {c : Ctx} {h : Heap} {cv : Nat → Nat → Value}
    (hms : EnumrFree ms) (hms2 : NoDef ms "Enumerator#each_cons&")
    (haW : ¬ W a) (hbW : ¬ W b) (hyW : ¬ W ba)
    (hO : EnumObj h b (.ref "Array" ba) (.sym "each_with_index") g) (hya : arrGet h ba = some ys)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hfuel : ys.length < c.fuel) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hcv : ∀ i (hi : i < ys.length), cv (i + 1 - n) i = ys[i]) :
    ChunkStopsETXSG B X W (fun _ => False) (consSRV (ewiCR cv ys.length) h.length) (fun _ _ => True) (fun _ _ => True)
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (ys.length + 1 - n)
      (heldConsLRV (ewiCR cv ys.length) n h.length) :=
  enumr_cons_enumr_chunkStopsETXSG (hms "Enumerator#%each_pack&" (by decide)) haW hf hrecv hmeth harg
    (enumr_each_cons_stopsETXSGV hms2 hn hn' (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hfuel) (fun _ hj => hj.elim)
      (fun _ _ _ _ _ _ hr _ hag => ewiCR_loc hr hag) (fun _ _ _ _ _ hr => ewiCR_pos hr)
      (chunkStopsETXM_mono_R (fun _ _ _ _ hr => ewiCR_of_ewiR hcv hr)
        (arr_ewi_pack_stopsETXM (k := k) hms (fun hx => hx.elim hbW (fun h => by have := hO.lt; omega))
          (fun hx => hx.elim hyW (fun h => by have := arrGet_lt hya; omega)) hO hya hfuel)))

/-- **`(lo..up).each_with_index.each_cons(n)` の Enumerator の `%each_pack`（ブロックが窓の中の値を書き換えて次の窓に持ち越す形）**:
`arr_ewi_cons_chunkStopsETXSGV` の受け手が Range の形。 -/
theorem range_ewi_cons_chunkStopsETXSGV {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a b n : Nat}
    {fs : List (String × Value)} {lo up : Int} {x : Bool} {g : Value} {c : Ctx} {h : Heap} {cv : Nat → Nat → Value}
    (hms : EnumrFree ms) (hms2 : NoDef ms "Enumerator#each_cons&")
    (haW : ¬ W a) (hbW : ¬ W b)
    (hO : EnumObj h b (.range lo up x) (.sym "each_with_index") g)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hfuel : rangeLen lo up x < c.fuel) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hcv : ∀ i (hi : i < (rangeVals lo up x).length), cv (i + 1 - n) i = (rangeVals lo up x)[i]) :
    ChunkStopsETXSG B X W (fun _ => False) (consSRV (ewiCR cv (rangeVals lo up x).length) h.length)
      (fun _ _ => True) (fun _ _ => True)
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h ((rangeVals lo up x).length + 1 - n)
      (heldConsLRV (ewiCR cv (rangeVals lo up x).length) n h.length) :=
  enumr_cons_enumr_chunkStopsETXSG (hms "Enumerator#%each_pack&" (by decide)) haW hf hrecv hmeth harg
    (enumr_each_cons_stopsETXSGV hms2 hn hn'
      (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by simpa using hfuel)) (fun _ hj => hj.elim)
      (fun _ _ _ _ _ _ hr _ hag => ewiCR_loc hr hag) (fun _ _ _ _ _ hr => ewiCR_pos hr)
      (chunkStopsETXM_mono_R (fun _ _ _ _ hr => ewiCR_of_ewiR hcv hr)
        (range_ewi_pack_stopsETXM (k := k) hms (fun hx => hx.elim hbW (fun h => by have := hO.lt; omega)) hO hfuel)))

/-- 窓（`heldConsLRV (ewiCR cv len)`）の `t` 番目の値は、番地 `L` 以上の配列 `[cv j (j + t), j + t]`。 -/
theorem heldEwiCR_at {cv : Nat → Nat → Value} {len n L j : Nat} {H : Heap} {v : Value}
    (hr : heldConsLRV (ewiCR cv len) n L j H v) {t : Nat} (ht : t < n) :
    ∃ q ps p, v = .ref "Array" q ∧ q + 1 = H.length ∧ arrGet H q = some ps ∧ ps.length = n ∧ arrIndex ps t = .ref "Array" p ∧
      L ≤ p ∧ j + t < len ∧ arrGet H p = some [cv j (j + t), .int ((j + t : Nat) : Int)] := by
  obtain ⟨⟨q, ps, hv, -, hg, hl, hp⟩, hql⟩ := hr
  have htl : t < ps.length := by rw [hl]; exact ht
  obtain ⟨M, hLM, p, hv', hpM, hjt, hg1⟩ := hp t htl
  exact ⟨q, ps, p, hv, hql q hv, hg, hl, by rw [arrIndex_of_lt ps htl]; exact hv', by omega, hjt, hg1⟩

/-- **窓の2番目の値の配列だけを書き換えたときの `consSRV`**: ヒープの最後の番地 `q` の窓 `ws` の2番目が番地 `p1` の配列
`[y, i1]` で、ほかの値はどれも `p1` でないとき、`p1` を `[x, i1]` に書き換えたヒープは `consSRV (ewiCR cv len)` を満たす。
`x` は、窓が `j` 番目（`j + 1 = i1`）なら版 `j + 1` の値 `cv (j + 1) i1`（`hx`）。3番目より後ろの値は、版が進んでも `cv` が変わらない
こと（`hcv`）。 -/
theorem consSRV_ewiCR_set1 {cv : Nat → Nat → Value} {len L q p1 i1 : Nat} {H : Heap} {ws : List Value} {x y : Value}
    (hq : q + 1 = H.length) (hg : arrGet H q = some ws) (hw1 : ws[1]? = some (.ref "Array" p1))
    (hne : ∀ t (ht : t < ws.length), t ≠ 1 → ws[t] ≠ .ref "Array" p1)
    (hp1 : arrGet H p1 = some [y, .int (i1 : Int)])
    (hx : ∀ j, j + 1 = i1 → x = cv (j + 1) i1) (hcv : ∀ j t, 2 ≤ t → cv (j + 1) (j + t) = cv j (j + t)) :
    consSRV (ewiCR cv len) L H (H.set p1 (.arr [x, .int (i1 : Int)])) := by
  have hlast := getLast_of_arrGet hq hg
  refine ⟨fun p _ _ hnc => ?_, fun j ws' hl t ht ht0 M L' _ _ hL' hr => ?_⟩
  · by_cases hpp : p1 = p
    · subst hpp
      exact absurd ⟨ws, hlast, List.mem_of_getElem? hw1⟩ hnc
    · exact List.getElem?_set_ne hpp
  · rw [hlast] at hl
    cases hl
    obtain ⟨p, hv, hMp, hlt, hgp⟩ := hr
    have hpL : p < (H.take L').length := arrGet_lt hgp
    refine ⟨p, hv, hMp, hlt, ?_⟩
    rw [List.take_set]
    by_cases ht1 : t = 1
    · subst ht1
      have hp : p = p1 := by
        rw [List.getElem?_eq_getElem ht, hv] at hw1; cases hw1; rfl
      subst hp
      have hgp' : arrGet (H.take L') p = arrGet H p := by
        unfold SpinelSem.arrGet; rw [List.getElem?_take_of_lt (by simp at hpL; omega)]
      rw [hgp', hp1] at hgp
      simp only [Option.some.injEq, List.cons.injEq, Value.int.injEq, and_true] at hgp
      have hji : j + 1 = i1 := by omega
      rw [arrGet_set_self hpL, hx j hji, hji]
    · have hne' : p1 ≠ p := fun he => hne t ht ht1 (by rw [hv, he])
      rw [arrGet_set_ne hne', hgp, hcv j t (by omega)]

end SpinelSem
