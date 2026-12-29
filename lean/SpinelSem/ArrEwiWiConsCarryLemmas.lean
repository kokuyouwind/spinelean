import SpinelSem.EnumrCallLemmas
import SpinelSem.ArrEwiSliceConsLemmas
import SpinelSem.HashEwoConsCarryLemmas

/-!
# 配列・Range の `each_with_index.with_index(off).each_cons` で窓の値の組の配列をブロックが書き換えて持ち越す形

docs/decisions/2026-12-14-ewi-wi-cons-carry.md。`xs.each_with_index.with_index(off).each_cons(n)` の Enumerator は、配列・Range の
`each_with_index` の Enumerator（値は新しい配列 `[x, i]`）に `with_index(off)`（値は新しい配列 `[[x, i], off + i]`）と `each_cons(n)` を
重ねたもの。`ArrEwiEwoConsCarryLemmas` の `each_with_object(g)` の版とは、組の2番目が決まった値 `g` でなく番号で変わる `off + i` なのが違う。

- `wiRFM`・`wi_enumr_chunkStopsETXM`: Enumerator に重ねた `with_index(off)` の `%each_pack` を、値の番地をその回の始まりで言う形
  （`ChunkStopsETXM`）で（`ewo_enumr_chunkStopsETXM` に `wi_chunkStopsETXSG` の番号の足し算を入れた写し）
- `pairGCR cv gf len`: `hashEwoCR` の2番目を `i` で決まる値 `gf i` にした版つきの値の関係。`hashEwoCR` の補題
  （`_loc`・`_pos`・`_fp`・`heldPairGCR_at`・`consSRVF_pairGCR_set1`）を写した
- `arr_ewi_wi_cons_chunkStopsETXSGV`・`range_ewi_wi_cons_chunkStopsETXSGV`: `arr_ewi_pack_stopsETXM`・`range_ewi_pack_stopsETXM` に
  `wi_enumr_chunkStopsETXM` と `enumr_each_cons_stopsETXSGVF` を重ねたもの（`SR` は `consSRVF headArrs (pairGCR cv (off + ·) len)`）
-/

namespace SpinelSem

/-- `with_index(off)` の Enumerator（中は Enumerator）の `%each_pack` が `i` 番目に渡す値: その回の始まりのヒープの長さ `M` 以上の
番地の組の配列 `[x, off + i]`。`x` は中の Enumerator が `i` 番目に渡す値（`R0 i M`）。 -/
def wiRFM (R0 : Nat → Nat → Heap → Value → Prop) (off : Int) : Nat → Nat → Heap → Value → Prop :=
  fun i M H v => ∃ p x, v = .ref "Array" p ∧ M ≤ p ∧ arrGet H p = some [x, .int (off + i)] ∧ R0 i M H x

/-- **Enumerator に重ねた `with_index(off)` の Enumerator の `%each_pack`（値の番地をその回の始まりで言う形）**:
`ewo_enumr_chunkStopsETXM` の `with_index(off)` 版（ブロックに渡す組の2番目が `off + i`）。 -/
theorem wi_enumr_chunkStopsETXM {B X : Prop} {W T : Nat → Prop} {ms : Methods}
    {k a b n : Nat} {off : Int} {c : Ctx} {h : Heap} {Pb : Heap → Prop} {R0 : Nat → Nat → Heap → Value → Prop}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (haW : ¬ W a)
    (hO : EnumObj h a (.ref "Enumerator" b) (.sym "with_index") (.int off))
    (hb : ChunkStopsETXM B X W T (fun y st => table ms (k + 2) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" b] { c with blk := some y } st) (fun st => Pb st.heap) h n R0)
    (hmono : ∀ i M (H t : Heap) v, R0 i M H v → R0 i M (H ++ t) v) (hfit : ∀ j : Nat, j ≤ n → Fits c.mode (off + j)) :
    ChunkStopsETXM B X W T (fun y st => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } st) (fun st => Pb st.heap) h n (wiRFM R0 off) := by
  intro y st J Q hPb hst hJ hJT hQT h0 hy
  obtain ⟨fs, hf0, hrecv, hmeth, harg⟩ := hO
  have hf := hst.fieldsGet haW hf0
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#%each_pack&" (by decide)
  show ∃ r s', table ms ((k + 3) + 1) _ _ _ st = (r, s') ∧ _
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName]
  rw [builtinEnumTarget_pack]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, enumrEachE, Methods.find?]
  have hpr : (Expr.blockGiven.ite
                    ((Expr.ivar enumrMeth).caseWhen (List.map (fun k => [CasePat.sym k.fst]) enumrKinds)
                      (List.map (enumrCallE true) enumrKinds ++ [outOfModelE "Enumerator of this method"]))
                    Expr.self).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf, hmeth]
  have hcs : caseSelect c.mode (Value.sym "with_index") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 17 := by
    cases c.mode <;> rfl
  simp only [hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE true)) _ 17 (by decide)]
  rw [show (enumrKinds.map (enumrCallE true))[17]'_ = _ from enumrCallE_with_index]
  simp [denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, harg, denoteArgs_cons,
    denoteArgs_nil, List.lookup]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  generalize hY : yieldBlkO _ _ _ = Y
  obtain ⟨w1, w2, w3⟩ := hwi
  simp only [callBlockO]
  rw [show k + 3 = (k + 2) + 1 by omega, table_succ]
  simp only [blockName, methodKey] at w1 w2 w3 ⊢
  simp [invokeO, w1, w2, w3, procCallName]
  rw [builtinEnumTarget_withIndex]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, Methods.find?]
  have hpr2 : (enumrWithIndexE ((Expr.var enumU).ite (Expr.int 0) (Expr.var cmpA))).hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [enumrWithIndexE, denote, rubym, selfKey, cmpA, enumU, blockGivenM, blockMarker, isAM]
  simp [enumI, Env.set, Env.lookup, List.lookup, List.filter, selfVal, evalSelf, liftE, denoteArgs_nil]
  simp [selfKey]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  generalize hY2 : yieldBlkO _ _ _ = Y2
  simp only [callBlockO]
  let W1 : Env := [("%i", Value.int off), ("%block", Value.bool true), ("self", Value.ref "Enumerator" b), ("%a", Value.int off)]
  let P0 : Env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  let S2 : St := { env := W1, out := st.out, heap := st.heap, frames := W1 :: P0 :: st.frames }
  let J' : Nat → St → Prop := fun i s => i ≤ n ∧ ∃ V P F, s.frames = V :: P :: F ∧
    List.lookup "%i" V = some (.int (off + i)) ∧ List.lookup "%block" V = some (.bool true) ∧
    List.lookup enumX V = none ∧ List.lookup enumY V = none ∧ List.lookup cmpVar V = none ∧
    List.lookup "%block" P = some (.bool true) ∧ List.lookup enumX P = none ∧ List.lookup enumY P = none ∧
    J i { s with frames := F }
  let Q' : Error → St → Prop := fun e s => (∃ d w, e = .brkOut d w ∧ d < st.frames.length ∧
      ∀ E : Env, Q e { s with env := E, frames := s.frames.tail.tail }) ∨
    (∃ cl m rv, e = .exc cl m rv ∧ ∀ E : Env, Q e { s with env := E, frames := s.frames.tail.tail })
  have hstep : ∀ i (_ : i < n) s0 (e : Env) (H : Heap) v, J' i s0 → HeapUpd T s0.heap H → HeapUpd (fun j => W j ∨ T j) h H →
      R0 i s0.heap.length H v →
      (∃ v' s', Y2 [v] { s0 with env := e, heap := H } = (.ok v', s') ∧ s'.env = e ∧ HeapUpd W H s'.heap ∧ J' (i + 1) s') ∨
      (∃ d w s', Y2 [v] { s0 with env := e, heap := H } = (.error (.brkOut d w), s') ∧ d < S2.frames.length ∧
        (B → HeapUpd W H s'.heap) ∧ ∀ E : Env, Q' (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y2 [v] { s0 with env := e, heap := H } = (.error (.exc cl m rv), s') ∧ (X → HeapUpd W H s'.heap) ∧
        ∀ E : Env, Q' (.exc cl m rv) { s' with env := E }) := by
    intro i hi s0 e H v ⟨hin, V, P, F, hsf, hWa, hWb, hWx, hWy, hWc, hPb, hPx, hPy, hJF⟩ hT hus hR
    let s : St := { s0 with env := e, heap := H }
    have hsf : s.frames = V :: P :: F := hsf
    let arrO : HeapObj := .arr [v, .int (off + i)]
    let Ey : Env := (P.set enumX v).set enumY (.int (off + i))
    let Sy : St := { env := Ey, out := s.out, heap := s.heap ++ [arrO], frames := F }
    have hRy : wiRFM R0 off i s0.heap.length Sy.heap (.ref "Array" s.heap.length) :=
      ⟨s.heap.length, v, rfl, hT.1, by simp [Sy, s, arrO], hmono _ _ _ _ _ hR⟩
    have hYv : ∀ r : Outcome Value, y [.ref "Array" s.heap.length] Sy = r →
        Y [v, .int (off + i)] { env := V.set enumX v, out := s.out, heap := s.heap, frames := P :: F } =
          excO (fun s1 => { s1 with env := V.set enumX v, frames := restoreVars P [enumX, enumY] s1.env :: s1.frames })
            (handleO (retToO (.retOut F.length) r)
              (fun u s1 => (.ok u, { s1 with env := V.set enumX v, frames := restoreVars P [enumX, enumY] s1.env :: s1.frames }))
              (fun u s1 => (.error (.brkOut F.length u), s1))) := by
      intro r hr
      subst hY hr
      rw [yieldBlkO_cons rfl]
      have hb1 : List.lookup blockMarker ((P.set enumX v).set enumY (Value.int (off + i))) = some (.bool true) := by
        simp [lookup_set_ite, blockMarker, enumX, enumY]; simpa [blockMarker] using hPb
      have hx1 : ((P.set enumX v).set enumY (Value.int (off + i))).lookup enumX = v := by
        rw [Env.lookup_set_of_ne _ _ (by decide), Env.lookup_set_self]
      simp [blockM, bindParams, yieldArgs, denoteArgs_cons, denoteArgs_nil, denote, rubym, var, arrLit, allocO, yieldM, yieldO,
        hb1, hx1]
      rfl
    have hWb' : List.lookup blockMarker (V.set enumX v) = some (.bool true) := by
      simp [lookup_set_ite, blockMarker, enumX]; simpa [blockMarker] using hWb
    have hWi' : (V.set enumX v).lookup "%i" = .int (off + i) := by
      rw [Env.lookup_set_of_ne _ _ (by decide)]; simp [env_lookup_eq, hWa]
    have hfi : Fits c.mode (off + i + 1) := by have := hfit (i + 1) (by omega); simpa [Int.add_assoc] using this
    have huy : HeapUpd (fun j => W j ∨ T j) h Sy.heap := hus.trans (HeapUpd.append _ _ _)
    have hTy : HeapUpd T ({ s0 with frames := F } : St).heap Sy.heap := hT.trans (HeapUpd.append _ _ _)
    rcases hy i hi { s0 with frames := F } Ey Sy.heap (.ref "Array" s.heap.length) hJF hTy huy hRy with
      ⟨v', s', h1, he1, hu1, hJ1⟩ | ⟨dd, w, s', h1, hdd, hB1, hQ⟩ | ⟨cl, m, rv, s', h1, hX1, hQ⟩
    · left
      have hYc := hYv _ h1
      simp only [retToO_ok, handleO_ok, excO_ok] at hYc
      subst hY2
      rw [yieldBlkO_cons hsf]
      simp [blockM, bindParams, yieldArgs_one, denoteArgs_cons, denoteArgs_nil, denote, rubym, var, yieldM, yieldO, hWb', hWi', hYc,
        assign_run, binop, binopO]
      have hWi2 : ((V.set enumX v).set enumY v').lookup "%i" = .int (off + i) := by
        rw [Env.lookup_set_of_ne _ _ (by decide), hWi']
      simp [hWi2, evalBinOp_add hfi, liftE, Env.lookup_set_of_ne _ _ (show enumY ≠ "%i" by decide), Env.lookup_set_self]
      have hJ1' : J (i + 1) { s' with env := s.env } := hJ _ _ _ hJ1
      refine ⟨_, _, ⟨rfl, rfl⟩, rfl, (HeapUpd.append _ _ _).trans hu1, by omega, _, _, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hJ1'⟩
      all_goals simp only [restoreVars, hWx, hWy, hWc, hPx, hPy, he1, Ey]
      all_goals simp only [lookup_filter_ite, lookup_set_ite]
      all_goals simp [enumX, enumY, cmpVar]
      all_goals first | omega | exact hWb | exact hPb
    · right; left
      have hYc := hYv _ h1
      simp only [retToO, handleO, excO, excFix] at hYc
      subst hY2
      rw [yieldBlkO_cons hsf]
      simp [blockM, bindParams, yieldArgs_one, denoteArgs_cons, denoteArgs_nil, denote, rubym, var, yieldM, yieldO, hWb', hWi', hYc]
      refine ⟨_, _, _, ⟨⟨rfl, rfl⟩, rfl⟩, by simp [S2]; omega,
        fun hb => (HeapUpd.append _ _ _).trans (hB1 hb), fun _ => .inl ⟨_, _, rfl, hdd, fun E' => by simpa using hQ E'⟩⟩
    · right; right
      have hYc := hYv _ h1
      simp only [retToO, handleO, excO, excFix] at hYc
      subst hY2
      rw [yieldBlkO_cons hsf]
      simp [blockM, bindParams, yieldArgs_one, denoteArgs_cons, denoteArgs_nil, denote, rubym, var, yieldM, yieldO, hWb', hWi', hYc]
      refine ⟨_, _, _, _, ⟨⟨rfl, rfl, rfl⟩, rfl⟩,
        fun hx => (HeapUpd.append _ _ _).trans (hX1 hx), fun E => .inr ⟨_, _, _, rfl, fun E' => by simpa using hQ E'⟩⟩
  have hJ0 : J' 0 S2 := ⟨Nat.zero_le _, W1, P0, st.frames, rfl, by simp [W1], rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hJ 0 st W1 h0⟩
  have hJe : ∀ i s (e : Env), J' i s → J' i { s with env := e } := by
    intro i s e ⟨hin, V, P, F, hsf, r1, r2, r3, r4, r5, r6, r7, r8, hJF⟩
    exact ⟨hin, V, P, F, hsf, r1, r2, r3, r4, r5, r6, r7, r8, hJ _ _ e hJF⟩
  have hJT' : ∀ i s (H : Heap), J' i s → HeapUpd T s.heap H → J' i { s with heap := H } := by
    intro i s H ⟨hin, V, P, F, hsf, r1, r2, r3, r4, r5, r6, r7, r8, hJF⟩ hu
    exact ⟨hin, V, P, F, hsf, r1, r2, r3, r4, r5, r6, r7, r8, hJT _ _ H hJF hu⟩
  have hQT' : ∀ e s (H : Heap), Q' e s → HeapUpd T s.heap H → H.length = s.heap.length →
      Q' e { s with heap := H } := by
    intro e s H hq hu hl
    rcases hq with ⟨d, w, rfl, hd, hQ⟩ | ⟨cl, m, rv, rfl, hQ⟩
    · exact .inl ⟨d, w, rfl, hd, fun E => hQT _ _ H (hQ E) hu hl⟩
    · exact .inr ⟨cl, m, rv, rfl, fun E => hQT _ _ H (hQ E) hu hl⟩
  obtain ⟨r, sf, hcall, hcase⟩ := hb Y2 S2 J' Q' hPb hst hJe hJT' hQT' hJ0 hstep
  have hcall' : table ms (k + 2) (blockName (methodKey "Enumerator" "%each_pack")) [Value.ref "Enumerator" b]
      { mode := c.mode, fuel := c.fuel, blk := some Y2 }
      { env := W1, out := st.out, heap := st.heap, frames := W1 :: P0 :: st.frames } = (r, sf) := hcall
  rw [hcall']
  rcases hcase with ⟨v', rfl, hse, hu, hin, W, P, F, hsf, -, -, -, -, -, -, -, -, hJF⟩ |
      ⟨e, rfl, ⟨d', w, rfl, hdd, hQ⟩ | ⟨cl, m, rv, rfl, hQ⟩, hBr, hXr⟩
  · simp [popFrameO, hsf]
    exact ⟨_, _, ⟨rfl, rfl⟩, .inl ⟨⟨_, rfl⟩, rfl, hu, hJ _ _ _ hJF⟩⟩
  · have n1 : ¬ d' = st.frames.length + 1 := by omega
    have n2 : ¬ d' = st.frames.length := by omega
    simp [n1, n2]
    exact ⟨_, _, ⟨rfl, rfl⟩, .inr ⟨_, rfl, hQ _, hBr, hXr⟩⟩
  · simp [popFrameSt]
    exact ⟨_, _, ⟨rfl, rfl⟩, .inr ⟨_, rfl, by simpa using hQ _, hBr, hXr⟩⟩


/-- **版つきの、組の配列と `i` で決まる値 `gf i` の配列の値**（`hashEwoCR` の、2番目を `gf i` にしたもの）: 版 `j` の `i` 番目の値は、番地 `M` 以上の配列 `[組の配列, gf i]`（`i < len`）で、
組の配列も番地 `M` 以上、中身は `cv j i`。 -/
def pairGCR (cv : Nat → Nat → List Value) (gf : Nat → Value) (len : Nat) : Nat → Nat → Nat → Heap → Value → Prop :=
  fun j i M H v => ∃ p q, v = .ref "Array" p ∧ M ≤ p ∧ M ≤ q ∧ i < len ∧
    arrGet H p = some [.ref "Array" q, gf i] ∧ arrGet H q = some (cv j i)

theorem pairGCR_loc {cv : Nat → Nat → List Value} {gf : Nat → Value} {len j i M : Nat} {H H' : Heap} {v : Value}
    (hr : pairGCR cv gf len j i M H v) (hag : ∀ p, M ≤ p → p < H.length → H'[p]? = H[p]?) :
    pairGCR cv gf len j i M H' v := by
  obtain ⟨p, q, hv, hp, hq, hi, hg1, hg2⟩ := hr
  refine ⟨p, q, hv, hp, hq, hi, ?_, ?_⟩
  · unfold SpinelSem.arrGet at hg1 ⊢; rw [hag p hp (arrGet_lt hg1)]; exact hg1
  · unfold SpinelSem.arrGet at hg2 ⊢; rw [hag q hq (arrGet_lt hg2)]; exact hg2

theorem pairGCR_pos {cv : Nat → Nat → List Value} {gf : Nat → Value} {len j i M : Nat} {H : Heap} {v : Value}
    (hr : pairGCR cv gf len j i M H v) : ∃ p, v = .ref "Array" p ∧ M ≤ p ∧ p < H.length := by
  obtain ⟨p, q, hv, hp, _, _, hg, _⟩ := hr
  exact ⟨p, hv, hp, arrGet_lt hg⟩

/-- `pairGCR` の値が持つ配列（`headArrs`）は、番地 `M` 以上で、関係が成り立つヒープの長さ未満。 -/
theorem pairGCR_fp {cv : Nat → Nat → List Value} {gf : Nat → Value} {len j i M L x : Nat} {H : Heap} {v : Value}
    (hr : pairGCR cv gf len j i M (H.take L) v) (hf : headArrs H v x) : M ≤ x ∧ x < L := by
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

/-- 窓（`heldConsLRV (pairGCR cv gf len)`）の `t` 番目の値は、番地 `L` 以上の配列 `[組の配列, gf (j + t)]` で、組の配列も番地 `L` 以上、
中身は `cv j (j + t)`。 -/
theorem heldPairGCR_at {cv : Nat → Nat → List Value} {gf : Nat → Value} {len n L j : Nat} {H : Heap} {v : Value}
    (hr : heldConsLRV (pairGCR cv gf len) n L j H v) {t : Nat} (ht : t < n) :
    ∃ q ps p r, v = .ref "Array" q ∧ q + 1 = H.length ∧ arrGet H q = some ps ∧ ps.length = n ∧
      arrIndex ps t = .ref "Array" p ∧ L ≤ p ∧ L ≤ r ∧ j + t < len ∧
      arrGet H p = some [.ref "Array" r, gf (j + t)] ∧ arrGet H r = some (cv j (j + t)) := by
  obtain ⟨⟨q, ps, hv, -, hg, hl, hp⟩, hql⟩ := hr
  have htl : t < ps.length := by rw [hl]; exact ht
  obtain ⟨M, hLM, p, r, hv', hpM, hrM, hjt, hg1, hg2⟩ := hp t htl
  exact ⟨q, ps, p, r, hv, hql q hv, hg, hl, by rw [arrIndex_of_lt ps htl]; exact hv', by omega, by omega, hjt, hg1, hg2⟩

/-- **窓の2番目の値の組の配列だけを書き換えたときの `consSRVF`**: ヒープの最後の番地 `q` の窓 `ws` の2番目が番地 `p1` の配列
`[組の配列 r1, g1]` で、ほかの値はどれも `r1` を持たないとき（`headArrs`）、`r1` を `x` に書き換えたヒープは
`consSRVF headArrs (pairGCR cv gf len)` を満たす。`x` は、窓が `j` 番目なら版 `j + 1` の組 `cv (j + 1) (j + 1)`（`hx`。窓の番号は
組の中身から決める。`j + 1 < len`）。3番目より後ろの値は、版が進んでも `cv` が変わらないこと（`hcv`）。 -/
theorem consSRVF_pairGCR_set1 {cv : Nat → Nat → List Value} {gf : Nat → Value} {len L q p1 r1 : Nat} {H : Heap}
    {ws x : List Value} {g1 : Value}
    (hq : q + 1 = H.length) (hg : arrGet H q = some ws) (hw1 : ws[1]? = some (.ref "Array" p1))
    (hp1 : arrGet H p1 = some [.ref "Array" r1, g1]) (hpr : p1 ≠ r1)
    (hne : ∀ t (ht : t < ws.length), t ≠ 1 → ¬ headArrs H ws[t] r1)
    (hx : ∀ j, j + 1 < len → arrGet H r1 = some (cv j (j + 1)) → x = cv (j + 1) (j + 1))
    (hcv : ∀ j t, 2 ≤ t → cv (j + 1) (j + t) = cv j (j + t)) :
    consSRVF headArrs (pairGCR cv gf len) L H (H.set r1 (.arr x)) := by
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
        obtain ⟨rfl, -⟩ := hgp'
        rw [arrGet_set_self hrL, hx j hlt (arrGet_of_take hgr)]
      · have hne' : r1 ≠ r := fun he => hne t ht ht1 ⟨p, hv, .inr ⟨_, hgp', by rw [he]; simp⟩⟩
        rw [arrGet_set_ne hne', hgr, hcv j t (by omega)]

/-- `each_with_index` の値に重ねた `wiRFM` の値は、組の中身を `cv (i + 1 - n) i = [ys[i], i]`（`hcv`）にした `pairGCR` を満たす。 -/
theorem wiRFM_ewi_pairGCR {cv : Nat → Nat → List Value} {ys : List Value} {off : Int} {n i M : Nat} {H : Heap} {v : Value}
    (hcv : ∀ i (hi : i < ys.length), cv (i + 1 - n) i = [ys[i], .int (i : Int)])
    (hr : wiRFM (fun i M H v => ewiR ys M i H v) off i M H v) :
    pairGCR cv (fun i => .int (off + i)) ys.length (i + 1 - n) i M H v := by
  obtain ⟨p, x, hv, hp, hg, q, hx, hq, hi, hgq⟩ := hr
  subst hx
  exact ⟨p, q, hv, hp, hq, hi, hg, by rw [hcv i hi]; exact hgq⟩

/-- **`xs.each_with_index.with_index(off).each_cons(n)` の Enumerator の `%each_pack`（ブロックが窓の値の組の配列を書き換えて
次の窓に持ち越す形）**: 番地 `e` の Enumerator が番地 `ba` の配列 `ys` の `each_with_index` を、番地 `b` の Enumerator が `e` の
`with_index(off)` を、番地 `a` の Enumerator が `b` の `each_cons(n)`（`0 < n < 2^62`）を覚えていれば、`a` の `%each_pack` は
`hash_ewo_cons_chunkStopsETXSGV` の memo `g` を `off + i` にした約束を満たす。`cv (i + 1 - n) i` は元の組 `[ys[i], i]`（`hcv`）。 -/
theorem arr_ewi_wi_cons_chunkStopsETXSGV {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a b e ba n : Nat}
    {fs : List (String × Value)} {ys : List Value} {off : Int} {g0 : Value} {c : Ctx} {h : Heap} {cv : Nat → Nat → List Value}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (hms2 : NoDef ms "Enumerator#each_cons&")
    (haW : ¬ W a) (hbW : ¬ W b) (heW : ¬ W e) (hyW : ¬ W ba)
    (hOe : EnumObj h e (.ref "Array" ba) (.sym "each_with_index") g0) (hya : arrGet h ba = some ys)
    (hOb : EnumObj h b (.ref "Enumerator" e) (.sym "with_index") (.int off))
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hfuel : ys.length < c.fuel) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfit : ∀ j : Nat, j ≤ ys.length → Fits c.mode (off + j))
    (hcv : ∀ i (hi : i < ys.length), cv (i + 1 - n) i = [ys[i], .int (i : Int)]) :
    ChunkStopsETXSG B X W (fun _ => False) (consSRVF headArrs (pairGCR cv (fun i => .int (off + i)) ys.length) h.length) (fun _ _ => True)
      (fun _ _ => True)
      (fun y s => table ms (k + 6) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (ys.length + 1 - n)
      (heldConsLRV (pairGCR cv (fun i => .int (off + i)) ys.length) n h.length) :=
  enumr_cons_enumr_chunkStopsETXSG (k := k + 2) (hms "Enumerator#%each_pack&" (by decide)) haW hf hrecv hmeth harg
    (enumr_each_cons_stopsETXSGVF (k := k + 2) hms2 hn hn' (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hfuel)
      (fun _ hj => hj.elim)
      (fun _ _ _ _ _ _ hr _ hag => pairGCR_loc hr hag) (fun _ _ _ _ _ hr => pairGCR_pos hr)
      (fun _ _ _ _ _ _ _ hr hf => pairGCR_fp hr hf)
      (chunkStopsETXM_mono_R (fun _ _ _ _ hr => wiRFM_ewi_pairGCR hcv hr)
        (wi_enumr_chunkStopsETXM (k := k) (Pb := fun H => h.length ≤ H.length) hms hwi
          (fun hx => hx.elim hbW (fun h => by have := hOb.lt; omega)) hOb
          (arr_ewi_pack_stopsETXM (k := k) hms (fun hx => hx.elim heW (fun h => by have := hOe.lt; omega))
            (fun hx => hx.elim hyW (fun h => by have := arrGet_lt hya; omega)) hOe hya hfuel)
          (fun i M _ t _ hr => ewiR_mono ys M i _ t _ hr) hfit)))

/-- **`(lo..up).each_with_index.with_index(off).each_cons(n)` の Enumerator の `%each_pack`**: `arr_ewi_wi_cons_chunkStopsETXSGV` の
受け手が Range の形。 -/
theorem range_ewi_wi_cons_chunkStopsETXSGV {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a b e n : Nat}
    {fs : List (String × Value)} {lo up : Int} {x : Bool} {off : Int} {g0 : Value} {c : Ctx} {h : Heap} {cv : Nat → Nat → List Value}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (hms2 : NoDef ms "Enumerator#each_cons&")
    (haW : ¬ W a) (hbW : ¬ W b) (heW : ¬ W e)
    (hOe : EnumObj h e (.range lo up x) (.sym "each_with_index") g0)
    (hOb : EnumObj h b (.ref "Enumerator" e) (.sym "with_index") (.int off))
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hfuel : rangeLen lo up x < c.fuel) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfit : ∀ j : Nat, j ≤ (rangeVals lo up x).length → Fits c.mode (off + j))
    (hcv : ∀ i (hi : i < (rangeVals lo up x).length), cv (i + 1 - n) i = [(rangeVals lo up x)[i], .int (i : Int)]) :
    ChunkStopsETXSG B X W (fun _ => False) (consSRVF headArrs (pairGCR cv (fun i => .int (off + i)) (rangeVals lo up x).length) h.length)
      (fun _ _ => True) (fun _ _ => True)
      (fun y s => table ms (k + 6) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h ((rangeVals lo up x).length + 1 - n)
      (heldConsLRV (pairGCR cv (fun i => .int (off + i)) (rangeVals lo up x).length) n h.length) :=
  enumr_cons_enumr_chunkStopsETXSG (k := k + 2) (hms "Enumerator#%each_pack&" (by decide)) haW hf hrecv hmeth harg
    (enumr_each_cons_stopsETXSGVF (k := k + 2) hms2 hn hn'
      (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by simpa using hfuel)) (fun _ hj => hj.elim)
      (fun _ _ _ _ _ _ hr _ hag => pairGCR_loc hr hag) (fun _ _ _ _ _ hr => pairGCR_pos hr)
      (fun _ _ _ _ _ _ _ hr hf => pairGCR_fp hr hf)
      (chunkStopsETXM_mono_R (fun _ _ _ _ hr => wiRFM_ewi_pairGCR hcv hr)
        (wi_enumr_chunkStopsETXM (k := k) (Pb := fun H => h.length ≤ H.length) hms hwi
          (fun hx => hx.elim hbW (fun h => by have := hOb.lt; omega)) hOb
          (range_ewi_pack_stopsETXM (k := k) hms (fun hx => hx.elim heW (fun h => by have := hOe.lt; omega)) hOe hfuel)
          (fun i M _ t _ hr => ewiR_mono _ M i _ t _ hr) hfit)))

end SpinelSem
