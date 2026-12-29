import SpinelSem.EnumrCallLemmas
import SpinelSem.ArrEwiConsCarryLemmas
import SpinelSem.EwoEnumrLemmas

/-!
# 配列・Range の `each_with_index.each_cons(n)` に重ねた `each_with_object(memo)` で窓の書き換えを持ち越す形

docs/decisions/2026-12-14-ewi-cons-ewo-carry.md。`xs.each_with_index.each_cons(n).each_with_object(m)` の `%each_pack` は、窓ごとに
組の配列 `[窓, m]` をヒープの末尾に足してから利用者のブロックに渡す。`each_cons` の窓の回の約束 `consSRV` は「ヒープの最後の番地が
窓の配列」で言うので、組を足したヒープでは言えない（`ewo_enumr_chunkStopsETXSG` の `SR H (H ++ [o])` と推移律が成り立たない）。
そこで、外の約束を「ヒープの最後の番地（組の配列）を除いたヒープ」で言う形にする。

- `ewoLRF R0 g`: `i` 番目に渡す値は、ヒープの最後の番地の組の配列 `[x, g]` で、`x` は最後の番地を除いたヒープで `R0 i` を満たす
- `ewo_enumr_chunkStopsETXSGL`: **中の Enumerator の `%each_pack` の約束（`SR`）から、`each_with_object(g)` の Enumerator の
  `%each_pack` の約束（`SR` を最後の番地を除いたヒープで言う形）を出す**。`ewo_enumr_chunkStopsETXSG` の写し
- `arr_ewi_cons_ewo_chunkStopsETXSGV`・`range_ewi_cons_ewo_chunkStopsETXSGV`: 中が配列・Range の `each_with_index.each_cons(n)` の場合
- `ewoLRF_get`・`arrGet_of_dropLast`・`consSRV_append_right`・`consSRV_set_of_dropLast`: 仕様の証明で、組を除いたヒープの事実を組を足したヒープに移す
-/

namespace SpinelSem

/-- `each_with_object(g)` の Enumerator（中は Enumerator）の `%each_pack` が `i` 番目に渡す値（組の配列を最後の番地で言う形）:
ヒープの最後の番地の組の配列 `[x, g]`。`x` は、その番地を除いたヒープで中の Enumerator が `i` 番目に渡す値（`R0 i`）。 -/
def ewoLRF (R0 : Nat → Heap → Value → Prop) (g : Value) : Nat → Heap → Value → Prop :=
  fun i H v => ∃ p x, v = .ref "Array" p ∧ p + 1 = H.length ∧ arrGet H p = some [x, g] ∧ R0 i H.dropLast x

/-- **Enumerator に重ねた `each_with_object(g)` の Enumerator の `%each_pack`（中の約束を組を除いたヒープで言う形）**: 番地 `a` の
Enumerator が番地 `b` の Enumerator の `each_with_object(g)` を覚えていて、`b` の `%each_pack` が値 `R0 i` を順に渡す
（`ChunkStopsETXSG`、ヒープの関係 `SR`）なら、`a` の `%each_pack` は `i` 番目にヒープの末尾に足した組の配列 `[x, g]` を渡す
（`ewoLRF`）。利用者のブロックが守るヒープの関係は、組の配列を除いたヒープから見た `SR`。`SR` は、呼び出しのヒープ `h` から見ても
`h` の最後を除いたヒープから見ても同じ（`hs0`・`hs1`）。`ewo_enumr_chunkStopsETXSG` は `SR` が末尾への追加と推移律で閉じる形。 -/
theorem ewo_enumr_chunkStopsETXSGL {B X : Prop} {W T : Nat → Prop} {SR TR : Heap → Heap → Prop} {G : Nat → Heap → Prop} {ms : Methods}
    {k a b n : Nat} {g : Value} {c : Ctx} {h : Heap} {Pb : Heap → Prop} {R0 : Nat → Heap → Value → Prop}
    (hms : EnumrFree ms) (hwo : NoDef ms "Enumerator#each_with_object&")
    (hb : ChunkStopsETXSG B X W T SR TR G (fun y st => table ms (k + 2) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" b] { c with blk := some y } st) (fun st => Pb st.heap) h n R0)
    (hs0 : ∀ H, SR h.dropLast H → SR h H) (hs1 : ∀ H, SR h H → SR h.dropLast H)
    (hTRa : ∀ (H : Heap) o, TR H (H ++ [o])) :
    ChunkStopsETXSG B X W T (fun H H' => SR H.dropLast H') TR G (fun y st => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } st) (fun st => EnumObj st.heap a (.ref "Enumerator" b) (.sym "each_with_object") g ∧ Pb st.heap) h n (ewoLRF R0 g) := by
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
  have hcs : caseSelect c.mode (Value.sym "each_with_object") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 12 := by
    cases c.mode <;> rfl
  simp only [hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE true)) _ 12 (by decide)]
  rw [show (enumrKinds.map (enumrCallE true))[12]'_ = enumrCallE true ("each_with_object", true, true) from rfl,
    denote_enumrCallE_each_with_object _ rfl hf hrecv (by decide)]
  simp [denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, harg, denoteArgs_cons,
    denoteArgs_nil, List.lookup]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  generalize hY : yieldBlkO _ _ _ = Y
  obtain ⟨w1, w2, w3⟩ := hwo
  simp only [callBlockO]
  rw [show k + 3 = (k + 2) + 1 by omega, table_succ]
  simp only [blockName, methodKey] at w1 w2 w3 ⊢
  simp [invokeO, w1, w2, w3, procCallName]
  rw [builtinEnumTarget_enumrEwo]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, Methods.find?]
  have hpr2 : enumrEwoBody.hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [enumrEwoBody, denote, rubym, selfKey, cmpA, blockGivenM, blockMarker]
  simp [Env.lookup, List.lookup, selfVal, evalSelf, liftE, denoteArgs_nil]
  simp [selfKey]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  generalize hY2 : yieldBlkO _ _ _ = Y2
  simp only [callBlockO]
  let W1 : Env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" b), ("%a", g)]
  let P0 : Env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  let S2 : St := { env := W1, out := st.out, heap := st.heap, frames := W1 :: P0 :: st.frames }
  let J' : Nat → St → Prop := fun i s => i ≤ n ∧ ∃ V P F, s.frames = V :: P :: F ∧
    List.lookup "%a" V = some g ∧ List.lookup "%block" V = some (.bool true) ∧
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
    intro i hi s v ⟨hin, V, P, F, hsf, hWa, hWb, hWx, hWy, hWc, hPb, hPx, hPy, hJF⟩ hus hR
    let arrO : HeapObj := .arr [v, g]
    let Ey : Env := (P.set enumX v).set enumY g
    let Sy : St := { env := Ey, out := s.out, heap := s.heap ++ [arrO], frames := F }
    have hJy : J i Sy := by
      have := hJT i _ (s.heap ++ [arrO]) (hJ i _ Ey hJF) (HeapUpd.append _ _ _) (hTRa _ _)
      exact this
    have hRy : ewoLRF R0 g i Sy.heap (.ref "Array" s.heap.length) :=
      ⟨s.heap.length, v, rfl, by simp [Sy], by simp [Sy, arrO], by simpa [Sy] using hR⟩
    have hdl : ∀ H', SR (Sy.heap).dropLast H' → SR s.heap H' := fun H' h => by simpa [Sy] using h
    have hYv : ∀ r : Outcome Value, y [.ref "Array" s.heap.length] Sy = r →
        Y [v, g] { env := V.set enumX v, out := s.out, heap := s.heap, frames := P :: F } =
          excO (fun s1 => { s1 with env := V.set enumX v, frames := restoreVars P [enumX, enumY] s1.env :: s1.frames })
            (handleO (retToO (.retOut F.length) r)
              (fun u s1 => (.ok u, { s1 with env := V.set enumX v, frames := restoreVars P [enumX, enumY] s1.env :: s1.frames }))
              (fun u s1 => (.error (.brkOut F.length u), s1))) := by
      intro r hr
      subst hY hr
      rw [yieldBlkO_cons rfl]
      have hb1 : List.lookup blockMarker ((P.set enumX v).set enumY g) = some (.bool true) := by
        simp [lookup_set_ite, blockMarker, enumX, enumY]; simpa [blockMarker] using hPb
      have hx1 : ((P.set enumX v).set enumY g).lookup enumX = v := by
        rw [Env.lookup_set_of_ne _ _ (by decide), Env.lookup_set_self]
      simp [blockM, bindParams, yieldArgs, denoteArgs_cons, denoteArgs_nil, denote, rubym, var, arrLit, allocO, yieldM, yieldO,
        hb1, hx1]
      rfl
    have hWb' : List.lookup blockMarker (V.set enumX v) = some (.bool true) := by
      simp [lookup_set_ite, blockMarker, enumX]; simpa [blockMarker] using hWb
    have hWi' : (V.set enumX v).lookup "%a" = g := by
      rw [Env.lookup_set_of_ne _ _ (by decide)]; simp [env_lookup_eq, hWa]
    have huy : HeapUpd (fun j => W j ∨ T j) h Sy.heap := hus.trans (HeapUpd.append _ _ _)
    rcases hy i hi Sy (.ref "Array" s.heap.length) hJy huy hRy with
      ⟨v', s', h1, he1, hu1, hsr1, hJ1⟩ | ⟨dd, w, s', h1, hdd, hB1, hQ⟩ | ⟨cl, m, rv, s', h1, hX1, hQ⟩
    · left
      have hYc := hYv _ h1
      simp only [retToO_ok, handleO_ok, excO_ok] at hYc
      subst hY2
      rw [yieldBlkO_cons hsf]
      simp [blockM, bindParams, yieldArgs_one, denoteArgs_cons, denoteArgs_nil, denote, rubym, var, yieldM, yieldO, hWb', hWi', hYc]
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
  have hJ0 : J' 0 S2 := ⟨Nat.zero_le _, W1, P0, st.frames, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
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


/-- `ewoLRF` の値の組の配列 `[x0, x1]` は、ヒープの最後の番地にあって `x1 = g`、`x0` は最後の番地を除いたヒープで `R0 i` を満たす。 -/
theorem ewoLRF_get {R0 : Nat → Heap → Value → Prop} {g : Value} {i : Nat} {H : Heap} {p : Nat} {x0 x1 : Value}
    (hR : ewoLRF R0 g i H (.ref "Array" p)) (hp : arrGet H p = some [x0, x1]) :
    x1 = g ∧ p + 1 = H.length ∧ R0 i H.dropLast x0 ∧ H = H.dropLast ++ [.arr [x0, x1]] := by
  obtain ⟨p', x, hv, hpl, hg, hR0⟩ := hR
  cases hv
  rw [hp] at hg
  simp only [Option.some.injEq, List.cons.injEq, and_true] at hg
  obtain ⟨rfl, rfl⟩ := hg
  refine ⟨rfl, hpl, hR0, ?_⟩
  have hne : H ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlast : H.getLast hne = .arr [x0, x1] := by
    rw [List.getLast_eq_getElem]
    unfold SpinelSem.arrGet at hp
    rw [List.getElem?_eq_getElem (by omega)] at hp
    have : H.length - 1 = p := by omega
    simp only [this]
    split at hp <;> simp_all
  rw [← hlast]
  exact (List.dropLast_concat_getLast hne).symm

/-- 最後の番地を除いたヒープの配列は、元のヒープでも同じ。 -/
theorem arrGet_of_dropLast {H : Heap} {p : Nat} {xs : List Value} (h : arrGet H.dropLast p = some xs) : arrGet H p = some xs := by
  unfold SpinelSem.arrGet at h ⊢
  rw [List.getElem?_dropLast] at h
  by_cases hp : p < H.length - 1
  · simpa [hp] using h
  · simp [hp] at h

/-- ヒープの末尾に足しても `consSRV` は崩れない（書き換えたあとのヒープが元より短くなければ）。 -/
theorem consSRV_append_right {Rv : Nat → Nat → Nat → Heap → Value → Prop} {L : Nat} {H H' : Heap} (t : Heap)
    (hs : consSRV Rv L H H') (hl : H.length ≤ H'.length) : consSRV Rv L H (H' ++ t) :=
  ⟨fun p h1 h2 h3 => by rw [List.getElem?_append_left (by omega)]; exact hs.1 p h1 h2 h3,
    fun j ws hw t' ht ht0 M L' a1 a2 a3 hr => by
      rw [List.take_append_of_le_length (by omega)]; exact hs.2 j ws hw t' ht ht0 M L' a1 a2 a3 hr⟩

/-- 最後の番地を除いたヒープで `consSRV` を満たす書き換えは、最後の番地（組の配列）を残したヒープを書き換えても `consSRV` を満たす。 -/
theorem consSRV_set_of_dropLast {Rv : Nat → Nat → Nat → Heap → Value → Prop} {L p : Nat} {H : Heap} {o : HeapObj}
    (hs : consSRV Rv L H.dropLast (H.dropLast.set p o)) (hp : p < H.dropLast.length) : consSRV Rv L H.dropLast (H.set p o) := by
  have hne : H ≠ [] := by intro h; simp [h] at hp
  have hset : H.set p o = H.dropLast.set p o ++ [H.getLast hne] := by
    conv => lhs; rw [← List.dropLast_concat_getLast hne]
    exact List.set_append_left _ _ hp
  rw [hset]
  exact consSRV_append_right _ hs (by simp)

/-- **`xs.each_with_index.each_cons(n).each_with_object(g)` の Enumerator の `%each_pack`（ブロックが窓の値の配列を書き換えて次の窓に
持ち越す形）**: 番地 `e` の Enumerator が番地 `ba` の配列 `ys` の `each_with_index` を、番地 `b` の Enumerator が `e` の
`each_cons(n)`（`0 < n < 2^62`）を、番地 `a` の Enumerator が `b` の `each_with_object(g)` を覚えていれば、`a` の `%each_pack` は
`i` 番目に組の配列 `[窓, g]` を渡し、ブロックが守る約束は組を除いたヒープから見た `consSRV`。`cv (i + 1 - n) i` は元の値 `ys[i]`（`hcv`）。 -/
theorem arr_ewi_cons_ewo_chunkStopsETXSGV {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a b e ba n : Nat}
    {fs : List (String × Value)} {ys : List Value} {g g0 : Value} {c : Ctx} {h : Heap} {cv : Nat → Nat → Value}
    (hms : EnumrFree ms) (hwo : NoDef ms "Enumerator#each_with_object&") (hms2 : NoDef ms "Enumerator#each_cons&")
    (hbW : ¬ W b) (heW : ¬ W e) (hyW : ¬ W ba)
    (hOe : EnumObj h e (.ref "Array" ba) (.sym "each_with_index") g0) (hya : arrGet h ba = some ys)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" e)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hfuel : ys.length < c.fuel) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hcv : ∀ i (hi : i < ys.length), cv (i + 1 - n) i = ys[i]) :
    ChunkStopsETXSG B X W (fun _ => False) (fun H H' => consSRV (ewiCR cv ys.length) h.length H.dropLast H')
      (fun _ _ => True) (fun _ _ => True)
      (fun y s => table ms (k + 6) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun st => EnumObj st.heap a (.ref "Enumerator" b) (.sym "each_with_object") g ∧ True) h (ys.length + 1 - n)
      (ewoLRF (heldConsLRV (ewiCR cv ys.length) n h.length) g) :=
  ewo_enumr_chunkStopsETXSGL (k := k + 2) (Pb := fun _ => True) hms hwo
    (arr_ewi_cons_chunkStopsETXSGV (k := k) hms hms2 hbW heW hyW hOe hya hf hrecv hmeth harg hfuel hn hn' hcv)
    (fun _ _ => consSRV_of_le (Nat.le_refl _)) (fun _ _ => consSRV_of_le (by simp)) (fun _ _ => trivial)

/-- **`(lo..up).each_with_index.each_cons(n).each_with_object(g)` の Enumerator の `%each_pack`**: `arr_ewi_cons_ewo_chunkStopsETXSGV` の
受け手が Range の形。 -/
theorem range_ewi_cons_ewo_chunkStopsETXSGV {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a b e n : Nat}
    {fs : List (String × Value)} {lo up : Int} {x : Bool} {g g0 : Value} {c : Ctx} {h : Heap} {cv : Nat → Nat → Value}
    (hms : EnumrFree ms) (hwo : NoDef ms "Enumerator#each_with_object&") (hms2 : NoDef ms "Enumerator#each_cons&")
    (hbW : ¬ W b) (heW : ¬ W e)
    (hOe : EnumObj h e (.range lo up x) (.sym "each_with_index") g0)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" e)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hfuel : rangeLen lo up x < c.fuel) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hcv : ∀ i (hi : i < (rangeVals lo up x).length), cv (i + 1 - n) i = (rangeVals lo up x)[i]) :
    ChunkStopsETXSG B X W (fun _ => False)
      (fun H H' => consSRV (ewiCR cv (rangeVals lo up x).length) h.length H.dropLast H')
      (fun _ _ => True) (fun _ _ => True)
      (fun y s => table ms (k + 6) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun st => EnumObj st.heap a (.ref "Enumerator" b) (.sym "each_with_object") g ∧ True) h
      ((rangeVals lo up x).length + 1 - n)
      (ewoLRF (heldConsLRV (ewiCR cv (rangeVals lo up x).length) n h.length) g) :=
  ewo_enumr_chunkStopsETXSGL (k := k + 2) (Pb := fun _ => True) hms hwo
    (range_ewi_cons_chunkStopsETXSGV (k := k) hms hms2 hbW heW hOe hf hrecv hmeth harg hfuel hn hn' hcv)
    (fun _ _ => consSRV_of_le (Nat.le_refl _)) (fun _ _ => consSRV_of_le (by simp)) (fun _ _ => trivial)

end SpinelSem
