import SpinelSem.ArrEwiConsWiEwoCarryLemmas

/-!
# 配列・Range の `each_with_index.each_cons(n).each_with_object(g)` に重ねた `with_index(off)` で窓の書き換えを持ち越す形

docs/decisions/2026-12-14-ewi-cons-ewo-wi-carry.md。`xs.each_with_index.each_cons(n).each_with_object(g).with_index(off)` の
`%each_pack` は、窓ごとに `each_with_object` の組の配列 `[窓, g]` と、`with_index` の組の配列 `[[窓, g], off + i]` を順に
ヒープの末尾に足してから利用者のブロックに渡す。`ArrEwiConsWiEwoCarryLemmas` と重ねる順が逆で、`wi_enumr_chunkStopsETXSGL` を
`arr_ewi_cons_ewo_chunkStopsETXSGV` の上にそのまま重ねれば、外の約束は「ヒープの最後の2つの番地を除いたヒープ」で言う形になる。

- `arr_ewi_cons_ewo_wi_chunkStopsETXSGV`・`range_ewi_cons_ewo_wi_chunkStopsETXSGV`: 中が配列・Range の
  `each_with_index.each_cons(n).each_with_object(g)` の場合
-/

namespace SpinelSem

/-- **`xs.each_with_index.each_cons(n).each_with_object(g).with_index(off)` の Enumerator の `%each_pack`（ブロックが窓の値の配列を
書き換えて次の窓に持ち越す形）**: 番地 `e` の Enumerator が番地 `ba` の配列 `ys` の `each_with_index` を、番地 `b` の Enumerator が
`e` の `each_cons(n)`（`0 < n < 2^62`）を、番地 `d` の Enumerator が `b` の `each_with_object(g)` を、番地 `a` の Enumerator が `d` の
`with_index(off)` を覚えていれば、`a` の `%each_pack` は `i` 番目に組の配列 `[[窓, g], off + i]` を渡し、ブロックが守る約束は
2つの組を除いたヒープから見た `consSRV`。 -/
theorem arr_ewi_cons_ewo_wi_chunkStopsETXSGV {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a d b e ba n : Nat}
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
      (fun st => WiRecv st.heap a d off ∧ (EnumObj st.heap d (.ref "Enumerator" b) (.sym "each_with_object") g ∧ True)) h
      (ys.length + 1 - n)
      (wiLRF (ewoLRF (heldConsLRV (ewiCR cv ys.length) n h.length) g) off) :=
  wi_enumr_chunkStopsETXSGL (k := k + 4)
    (Pb := fun H => EnumObj H d (.ref "Enumerator" b) (.sym "each_with_object") g ∧ True) hms hwi
    (arr_ewi_cons_ewo_chunkStopsETXSGV (k := k) hms hwo hms2 hbW heW hyW hOe hya hf hrecv hmeth harg hfuel hn hn' hcv)
    (fun _ _ => consSRV_of_le (by simp)) (fun _ _ => consSRV_of_le (by simp; omega)) hfit (fun _ _ => trivial)

/-- **`(lo..up).each_with_index.each_cons(n).each_with_object(g).with_index(off)` の Enumerator の `%each_pack`**:
`arr_ewi_cons_ewo_wi_chunkStopsETXSGV` の受け手が Range の形。 -/
theorem range_ewi_cons_ewo_wi_chunkStopsETXSGV {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a d b e n : Nat}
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
      (fun st => WiRecv st.heap a d off ∧ (EnumObj st.heap d (.ref "Enumerator" b) (.sym "each_with_object") g ∧ True)) h
      ((rangeVals lo up x).length + 1 - n)
      (wiLRF (ewoLRF (heldConsLRV (ewiCR cv (rangeVals lo up x).length) n h.length) g) off) :=
  wi_enumr_chunkStopsETXSGL (k := k + 4)
    (Pb := fun H => EnumObj H d (.ref "Enumerator" b) (.sym "each_with_object") g ∧ True) hms hwi
    (range_ewi_cons_ewo_chunkStopsETXSGV (k := k) hms hwo hms2 hbW heW hOe hf hrecv hmeth harg hfuel hn hn' hcv)
    (fun _ _ => consSRV_of_le (by simp)) (fun _ _ => consSRV_of_le (by simp; omega)) hfit (fun _ _ => trivial)

end SpinelSem
