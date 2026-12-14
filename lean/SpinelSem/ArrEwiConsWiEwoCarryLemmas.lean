import SpinelSem.ArrEwiConsWiCarryLemmas

/-!
# 配列・Range の `each_with_index.each_cons(n).with_index(off)` に重ねた `each_with_object(g)` で窓の書き換えを持ち越す形

docs/decisions/2026-12-14-ewi-cons-wi-ewo-carry.md。`xs.each_with_index.each_cons(n).with_index(off).each_with_object(g)` の
`%each_pack` は、窓ごとに `with_index` の組の配列 `[窓, off + i]` と、`each_with_object` の組の配列 `[[窓, off + i], g]` を順に
ヒープの末尾に足してから利用者のブロックに渡す。組の配列が2段になるので、外の約束は「ヒープの最後の2つの番地を除いたヒープ」で言う。
`ewo_enumr_chunkStopsETXSGL` を `wi_enumr_chunkStopsETXSGL` の上にそのまま重ねれば、この形になる。

- `arr_ewi_cons_wi_ewo_chunkStopsETXSGV`・`range_ewi_cons_wi_ewo_chunkStopsETXSGV`: 中が配列・Range の
  `each_with_index.each_cons(n).with_index(off)` の場合
- `consSRV_set_of_dropLast2`: 最後の2つの番地を除いたヒープの `consSRV` を、2つを残したヒープの書き換えに移す
-/

namespace SpinelSem

/-- 最後の2つの番地を除いたヒープで `consSRV` を満たす書き換えは、2つの番地（組の配列）を残したヒープを書き換えても `consSRV` を満たす。 -/
theorem consSRV_set_of_dropLast2 {Rv : Nat → Nat → Nat → Heap → Value → Prop} {L p : Nat} {H : Heap} {o : HeapObj}
    (hs : consSRV Rv L H.dropLast.dropLast (H.dropLast.dropLast.set p o)) (hp : p < H.dropLast.dropLast.length) :
    consSRV Rv L H.dropLast.dropLast (H.set p o) := by
  have h1 := consSRV_set_of_dropLast hs hp
  have hp1 : p < H.dropLast.length := by simp at hp ⊢; omega
  have hne : H ≠ [] := by intro h; simp [h] at hp1
  have hset : H.set p o = H.dropLast.set p o ++ [H.getLast hne] := by
    conv => lhs; rw [← List.dropLast_concat_getLast hne]
    exact List.set_append_left _ _ hp1
  rw [hset]
  exact consSRV_append_right _ h1 (by simp)

/-- **`xs.each_with_index.each_cons(n).with_index(off).each_with_object(g)` の Enumerator の `%each_pack`（ブロックが窓の値の配列を
書き換えて次の窓に持ち越す形）**: 番地 `e` の Enumerator が番地 `ba` の配列 `ys` の `each_with_index` を、番地 `b` の Enumerator が
`e` の `each_cons(n)`（`0 < n < 2^62`）を、番地 `d` の Enumerator が `b` の `with_index(off)` を、番地 `a` の Enumerator が `d` の
`each_with_object(g)` を覚えていれば、`a` の `%each_pack` は `i` 番目に組の配列 `[[窓, off + i], g]` を渡し、ブロックが守る約束は
2つの組を除いたヒープから見た `consSRV`。 -/
theorem arr_ewi_cons_wi_ewo_chunkStopsETXSGV {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a d b e ba n : Nat}
    {fs : List (String × Value)} {ys : List Value} {off : Int} {g g0 : Value} {c : Ctx} {h : Heap} {cv : Nat → Nat → Value}
    (hms : EnumrFree ms) (hwo : NoDef ms "Enumerator#each_with_object&") (hwi : NoDef ms "Enumerator#with_index&")
    (hms2 : NoDef ms "Enumerator#each_cons&")
    (hbW : ¬ W b) (heW : ¬ W e) (hyW : ¬ W ba)
    (hOe : EnumObj h e (.ref "Array" ba) (.sym "each_with_index") g0) (hya : arrGet h ba = some ys)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" e)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hfuel : ys.length < c.fuel) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfit : ∀ j : Nat, j ≤ ys.length + 1 - n → Fits c.mode (off + j))
    (hcv : ∀ i (hi : i < ys.length), cv (i + 1 - n) i = ys[i]) :
    ChunkStopsETXSG B X W (fun _ => False)
      (fun H H' => consSRV (ewiCR cv ys.length) h.length H.dropLast.dropLast H')
      (fun _ _ => True) (fun _ _ => True)
      (fun y s => table ms (k + 8) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun st => EnumObj st.heap a (.ref "Enumerator" d) (.sym "each_with_object") g ∧ (WiRecv st.heap d b off ∧ True)) h
      (ys.length + 1 - n)
      (ewoLRF (wiLRF (heldConsLRV (ewiCR cv ys.length) n h.length) off) g) :=
  ewo_enumr_chunkStopsETXSGL (k := k + 4) (Pb := fun H => WiRecv H d b off ∧ True) hms hwo
    (arr_ewi_cons_wi_chunkStopsETXSGV (k := k) hms hwi hms2 hbW heW hyW hOe hya hf hrecv hmeth harg hfuel hn hn' hfit hcv)
    (fun _ _ => consSRV_of_le (by simp)) (fun _ _ => consSRV_of_le (by simp; omega)) (fun _ _ => trivial)

/-- **`(lo..up).each_with_index.each_cons(n).with_index(off).each_with_object(g)` の Enumerator の `%each_pack`**:
`arr_ewi_cons_wi_ewo_chunkStopsETXSGV` の受け手が Range の形。 -/
theorem range_ewi_cons_wi_ewo_chunkStopsETXSGV {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a d b e n : Nat}
    {fs : List (String × Value)} {lo up : Int} {x : Bool} {off : Int} {g g0 : Value} {c : Ctx} {h : Heap}
    {cv : Nat → Nat → Value}
    (hms : EnumrFree ms) (hwo : NoDef ms "Enumerator#each_with_object&") (hwi : NoDef ms "Enumerator#with_index&")
    (hms2 : NoDef ms "Enumerator#each_cons&")
    (hbW : ¬ W b) (heW : ¬ W e)
    (hOe : EnumObj h e (.range lo up x) (.sym "each_with_index") g0)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" e)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hfuel : rangeLen lo up x < c.fuel) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfit : ∀ j : Nat, j ≤ (rangeVals lo up x).length + 1 - n → Fits c.mode (off + j))
    (hcv : ∀ i (hi : i < (rangeVals lo up x).length), cv (i + 1 - n) i = (rangeVals lo up x)[i]) :
    ChunkStopsETXSG B X W (fun _ => False)
      (fun H H' => consSRV (ewiCR cv (rangeVals lo up x).length) h.length H.dropLast.dropLast H')
      (fun _ _ => True) (fun _ _ => True)
      (fun y s => table ms (k + 8) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun st => EnumObj st.heap a (.ref "Enumerator" d) (.sym "each_with_object") g ∧ (WiRecv st.heap d b off ∧ True)) h
      ((rangeVals lo up x).length + 1 - n)
      (ewoLRF (wiLRF (heldConsLRV (ewiCR cv (rangeVals lo up x).length) n h.length) off) g) :=
  ewo_enumr_chunkStopsETXSGL (k := k + 4) (Pb := fun H => WiRecv H d b off ∧ True) hms hwo
    (range_ewi_cons_wi_chunkStopsETXSGV (k := k) hms hwi hms2 hbW heW hOe hf hrecv hmeth harg hfuel hn hn' hfit hcv)
    (fun _ _ => consSRV_of_le (by simp)) (fun _ _ => consSRV_of_le (by simp; omega)) (fun _ _ => trivial)

end SpinelSem
