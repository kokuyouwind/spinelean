import SpinelSem.EnumrCallLemmas
import SpinelSem.ArrEwiConsEwoCarryLemmas

/-!
# 配列・Range の `each_with_index.each_cons(n)` に重ねた `with_index(off)` で窓の書き換えを持ち越す形

docs/decisions/2026-12-14-ewi-cons-wi-carry.md。`xs.each_with_index.each_cons(n).with_index(off)` の `%each_pack` は、窓ごとに
組の配列 `[窓, off + i]` をヒープの末尾に足してから利用者のブロックに渡す。`ArrEwiConsEwoCarryLemmas` の `each_with_object(g)` の版と
同じく、外の約束を「ヒープの最後の番地（組の配列）を除いたヒープ」で言う。違うのは組の2番目が決まった値 `g` でなく番号で変わる
`off + i` なところ。

- `wiLRF R0 off`: `i` 番目に渡す値は `ewoLRF R0 (.int (off + i))` の `i` 番目（ヒープの最後の番地の組の配列 `[x, off + i]`）
- `wi_enumr_chunkStopsETXSGL`: **中の Enumerator の `%each_pack` の約束（`SR`）から、`with_index(off)` の Enumerator の
  `%each_pack` の約束（`SR` を最後の番地を除いたヒープで言う形）を出す**。`ewo_enumr_chunkStopsETXSGL` に `wi_chunkStopsETXSG` の
  番号の足し算を入れた写し
- `arr_ewi_cons_wi_chunkStopsETXSGV`・`range_ewi_cons_wi_chunkStopsETXSGV`: 中が配列・Range の `each_with_index.each_cons(n)` の場合
-/

namespace SpinelSem

/-- `with_index(off)` の Enumerator（中は Enumerator）の `%each_pack` が `i` 番目に渡す値（組の配列を最後の番地で言う形）:
ヒープの最後の番地の組の配列 `[x, off + i]`。`x` は、その番地を除いたヒープで中の Enumerator が `i` 番目に渡す値（`R0 i`）。 -/
def wiLRF (R0 : Nat → Heap → Value → Prop) (off : Int) : Nat → Heap → Value → Prop :=
  fun i => ewoLRF R0 (.int (off + i)) i

/-- **Enumerator に重ねた `with_index(off)` の Enumerator の `%each_pack`（中の約束を組を除いたヒープで言う形）**: 番地 `a` の
Enumerator が番地 `b` の Enumerator の `with_index(off)` を覚えていて、`b` の `%each_pack` が値 `R0 i` を順に渡す
（`ChunkStopsETXSG`、ヒープの関係 `SR`）なら、`a` の `%each_pack` は `i` 番目にヒープの末尾に足した組の配列 `[x, off + i]` を渡す
（`wiLRF`）。利用者のブロックが守るヒープの関係は、組の配列を除いたヒープから見た `SR`。`ewo_enumr_chunkStopsETXSGL` の
`with_index(off)` 版で、番号 `off + n` までがモードに収まること（`hfit`）を足した。 -/
theorem wi_enumr_chunkStopsETXSGL {B X : Prop} {W T : Nat → Prop} {SR TR : Heap → Heap → Prop} {G : Nat → Heap → Prop} {ms : Methods}
    {k a b n : Nat} {off : Int} {c : Ctx} {h : Heap} {Pb : Heap → Prop} {R0 : Nat → Heap → Value → Prop}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&")
    (hb : ChunkStopsETXSG B X W T SR TR G (fun y st => table ms (k + 2) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" b] { c with blk := some y } st) (fun st => Pb st.heap) h n R0)
    (hs0 : ∀ H, SR h.dropLast H → SR h H) (hs1 : ∀ H, SR h H → SR h.dropLast H)
    (hfit : ∀ j : Nat, j ≤ n → Fits c.mode (off + j)) (hTRa : ∀ (H : Heap) o, TR H (H ++ [o])) :
    ChunkStopsETXSG B X W T (fun H H' => SR H.dropLast H') TR G (fun y st => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } st) (fun st => WiRecv st.heap a b off ∧ Pb st.heap) h n (wiLRF R0 off) := by
  intro y st J Q ⟨⟨fs, hf, hrecv, hmeth, harg⟩, hPb⟩ hst hsr hJ hJT hQT hG h0 hy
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
  have hstep : ∀ i (_ : i < n) s v, J' i s → HeapUpd (fun j => W j ∨ T j) h s.heap → R0 i s.heap v →
      (∃ v' s', Y2 [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ SR s.heap s'.heap ∧ J' (i + 1) s') ∨
      (∃ d w s', Y2 [v] s = (.error (.brkOut d w), s') ∧ d < S2.frames.length ∧
        (B → HeapUpd W s.heap s'.heap ∧ SR s.heap s'.heap) ∧ ∀ E : Env, Q' (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y2 [v] s = (.error (.exc cl m rv), s') ∧ (X → HeapUpd W s.heap s'.heap ∧ SR s.heap s'.heap) ∧
        ∀ E : Env, Q' (.exc cl m rv) { s' with env := E }) := by
    intro i hi s v ⟨hin, V, P, F, hsf, hWi, hWb, hWx, hWy, hWc, hPb, hPx, hPy, hJF⟩ hus hR
    let arrO : HeapObj := .arr [v, .int (off + i)]
    let Ey : Env := (P.set enumX v).set enumY (.int (off + i))
    let Sy : St := { env := Ey, out := s.out, heap := s.heap ++ [arrO], frames := F }
    have hJy : J i Sy := by
      have := hJT i _ (s.heap ++ [arrO]) (hJ i _ Ey hJF) (HeapUpd.append _ _ _) (hTRa _ _)
      exact this
    have hRy : wiLRF R0 off i Sy.heap (.ref "Array" s.heap.length) :=
      ⟨s.heap.length, v, rfl, by simp [Sy], by simp [Sy, arrO], by simpa [Sy] using hR⟩
    have hdl : ∀ H', SR (Sy.heap).dropLast H' → SR s.heap H' := fun H' h => by simpa [Sy] using h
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
      rw [Env.lookup_set_of_ne _ _ (by decide)]; simp [env_lookup_eq, hWi]
    have hfi : Fits c.mode (off + i + 1) := by have := hfit (i + 1) (by omega); simpa [Int.add_assoc] using this
    have huy : HeapUpd (fun j => W j ∨ T j) h Sy.heap := hus.trans (HeapUpd.append _ _ _)
    rcases hy i hi Sy (.ref "Array" s.heap.length) hJy huy hRy with
      ⟨v', s', h1, he1, hu1, hsr1, hJ1⟩ | ⟨dd, w, s', h1, hdd, hB1, hQ⟩ | ⟨cl, m, rv, s', h1, hX1, hQ⟩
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
      refine ⟨_, _, ⟨rfl, rfl⟩, rfl, (HeapUpd.append _ _ _).trans hu1, hdl _ hsr1, by omega, _, _, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hJ1'⟩
      all_goals simp only [restoreVars, hWx, hWy, hWc, hPx, hPy, he1, Sy, Ey]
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
        fun hb => ⟨(HeapUpd.append _ _ _).trans (hB1 hb).1, hdl _ (hB1 hb).2⟩, fun _ => .inl ⟨_, _, rfl, hdd, fun E' => by simpa using hQ E'⟩⟩
    · right; right
      have hYc := hYv _ h1
      simp only [retToO, handleO, excO, excFix] at hYc
      subst hY2
      rw [yieldBlkO_cons hsf]
      simp [blockM, bindParams, yieldArgs_one, denoteArgs_cons, denoteArgs_nil, denote, rubym, var, yieldM, yieldO, hWb', hWi', hYc]
      refine ⟨_, _, _, _, ⟨⟨rfl, rfl, rfl⟩, rfl⟩,
        fun hx => ⟨(HeapUpd.append _ _ _).trans (hX1 hx).1, hdl _ (hX1 hx).2⟩, fun E => .inr ⟨_, _, _, rfl, fun E' => by simpa using hQ E'⟩⟩
  have hJ0 : J' 0 S2 := ⟨Nat.zero_le _, W1, P0, st.frames, rfl, by simp [W1], rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hJ 0 st W1 h0⟩
  have hJe : ∀ i s (e : Env), J' i s → J' i { s with env := e } := by
    intro i s e ⟨hin, V, P, F, hsf, r1, r2, r3, r4, r5, r6, r7, r8, hJF⟩
    exact ⟨hin, V, P, F, hsf, r1, r2, r3, r4, r5, r6, r7, r8, hJ _ _ e hJF⟩
  have hJT' : ∀ i s (H : Heap), J' i s → HeapUpd T s.heap H → TR s.heap H → J' i { s with heap := H } := by
    intro i s H ⟨hin, V, P, F, hsf, r1, r2, r3, r4, r5, r6, r7, r8, hJF⟩ hu ht
    exact ⟨hin, V, P, F, hsf, r1, r2, r3, r4, r5, r6, r7, r8, hJT _ _ H hJF hu ht⟩
  have hQT' : ∀ e s (H : Heap), Q' e s → HeapUpd T s.heap H → TR s.heap H → H.length = s.heap.length →
      Q' e { s with heap := H } := by
    intro e s H hq hu ht hl
    rcases hq with ⟨d, w, rfl, hd, hQ⟩ | ⟨cl, m, rv, rfl, hQ⟩
    · exact .inl ⟨d, w, rfl, hd, fun E => hQT _ _ H (hQ E) hu ht hl⟩
    · exact .inr ⟨cl, m, rv, rfl, fun E => hQT _ _ H (hQ E) hu ht hl⟩
  have hG' : ∀ i s, J' i s → G i s.heap :=
    fun i s ⟨_, _, _, F, _, _, _, _, _, _, _, _, _, hJF⟩ => hG i { s with frames := F } hJF
  obtain ⟨r, sf, hcall, hcase⟩ := hb Y2 S2 J' Q' hPb hst (hs0 _ hsr) hJe hJT' hQT' hG' hJ0 hstep
  have hcall' : table ms (k + 2) (blockName (methodKey "Enumerator" "%each_pack")) [Value.ref "Enumerator" b]
      { mode := c.mode, fuel := c.fuel, blk := some Y2 }
      { env := W1, out := st.out, heap := st.heap, frames := W1 :: P0 :: st.frames } = (r, sf) := hcall
  rw [hcall']
  rcases hcase with ⟨v', rfl, hse, hu, hsr', hin, W, P, F, hsf, -, -, -, -, -, -, -, -, hJF⟩ |
      ⟨e, rfl, ⟨d', w, rfl, hdd, hQ⟩ | ⟨cl, m, rv, rfl, hQ⟩, hBr, hXr⟩
  · simp [popFrameO, hsf]
    exact ⟨_, _, ⟨rfl, rfl⟩, .inl ⟨⟨_, rfl⟩, rfl, hu, hs1 _ hsr', hJ _ _ _ hJF⟩⟩
  · have n1 : ¬ d' = st.frames.length + 1 := by omega
    have n2 : ¬ d' = st.frames.length := by omega
    simp [n1, n2]
    exact ⟨_, _, ⟨rfl, rfl⟩, .inr ⟨_, rfl, hQ _, fun hb d w he => ⟨(hBr hb d w he).1, hs1 _ (hBr hb d w he).2⟩,
      fun hx cl m rv he => ⟨(hXr hx cl m rv he).1, hs1 _ (hXr hx cl m rv he).2⟩⟩⟩
  · simp [popFrameSt]
    exact ⟨_, _, ⟨rfl, rfl⟩, .inr ⟨_, rfl, by simpa using hQ _, fun hb d w he => ⟨(hBr hb d w he).1, hs1 _ (hBr hb d w he).2⟩,
      fun hx cl m rv he => ⟨(hXr hx cl m rv he).1, hs1 _ (hXr hx cl m rv he).2⟩⟩⟩


/-- **`xs.each_with_index.each_cons(n).with_index(off)` の Enumerator の `%each_pack`（ブロックが窓の値の配列を書き換えて次の窓に
持ち越す形）**: 番地 `e` の Enumerator が番地 `ba` の配列 `ys` の `each_with_index` を、番地 `b` の Enumerator が `e` の
`each_cons(n)`（`0 < n < 2^62`）を、番地 `a` の Enumerator が `b` の `with_index(off)` を覚えていれば、`a` の `%each_pack` は
`i` 番目に組の配列 `[窓, off + i]` を渡し、ブロックが守る約束は組を除いたヒープから見た `consSRV`。`cv (i + 1 - n) i` は元の値 `ys[i]`（`hcv`）。 -/
theorem arr_ewi_cons_wi_chunkStopsETXSGV {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a b e ba n : Nat}
    {fs : List (String × Value)} {ys : List Value} {off : Int} {g0 : Value} {c : Ctx} {h : Heap} {cv : Nat → Nat → Value}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (hms2 : NoDef ms "Enumerator#each_cons&")
    (hbW : ¬ W b) (heW : ¬ W e) (hyW : ¬ W ba)
    (hOe : EnumObj h e (.ref "Array" ba) (.sym "each_with_index") g0) (hya : arrGet h ba = some ys)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" e)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hfuel : ys.length < c.fuel) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfit : ∀ j : Nat, j ≤ ys.length + 1 - n → Fits c.mode (off + j))
    (hcv : ∀ i (hi : i < ys.length), cv (i + 1 - n) i = ys[i]) :
    ChunkStopsETXSG B X W (fun _ => False) (fun H H' => consSRV (ewiCR cv ys.length) h.length H.dropLast H')
      (fun _ _ => True) (fun _ _ => True)
      (fun y s => table ms (k + 6) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun st => WiRecv st.heap a b off ∧ True) h (ys.length + 1 - n)
      (wiLRF (heldConsLRV (ewiCR cv ys.length) n h.length) off) :=
  wi_enumr_chunkStopsETXSGL (k := k + 2) (Pb := fun _ => True) hms hwi
    (arr_ewi_cons_chunkStopsETXSGV (k := k) hms hms2 hbW heW hyW hOe hya hf hrecv hmeth harg hfuel hn hn' hcv)
    (fun _ _ => consSRV_of_le (Nat.le_refl _)) (fun _ _ => consSRV_of_le (by simp)) hfit (fun _ _ => trivial)

/-- **`(lo..up).each_with_index.each_cons(n).with_index(off)` の Enumerator の `%each_pack`**: `arr_ewi_cons_wi_chunkStopsETXSGV` の
受け手が Range の形。 -/
theorem range_ewi_cons_wi_chunkStopsETXSGV {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a b e n : Nat}
    {fs : List (String × Value)} {lo up : Int} {x : Bool} {off : Int} {g0 : Value} {c : Ctx} {h : Heap} {cv : Nat → Nat → Value}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (hms2 : NoDef ms "Enumerator#each_cons&")
    (hbW : ¬ W b) (heW : ¬ W e)
    (hOe : EnumObj h e (.range lo up x) (.sym "each_with_index") g0)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" e)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hfuel : rangeLen lo up x < c.fuel) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfit : ∀ j : Nat, j ≤ (rangeVals lo up x).length + 1 - n → Fits c.mode (off + j))
    (hcv : ∀ i (hi : i < (rangeVals lo up x).length), cv (i + 1 - n) i = (rangeVals lo up x)[i]) :
    ChunkStopsETXSG B X W (fun _ => False)
      (fun H H' => consSRV (ewiCR cv (rangeVals lo up x).length) h.length H.dropLast H')
      (fun _ _ => True) (fun _ _ => True)
      (fun y s => table ms (k + 6) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun st => WiRecv st.heap a b off ∧ True) h
      ((rangeVals lo up x).length + 1 - n)
      (wiLRF (heldConsLRV (ewiCR cv (rangeVals lo up x).length) n h.length) off) :=
  wi_enumr_chunkStopsETXSGL (k := k + 2) (Pb := fun _ => True) hms hwi
    (range_ewi_cons_chunkStopsETXSGV (k := k) hms hms2 hbW heW hOe hf hrecv hmeth harg hfuel hn hn' hcv)
    (fun _ _ => consSRV_of_le (Nat.le_refl _)) (fun _ _ => consSRV_of_le (by simp)) hfit (fun _ _ => trivial)

end SpinelSem
