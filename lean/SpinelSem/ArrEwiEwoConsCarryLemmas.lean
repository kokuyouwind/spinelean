import SpinelSem.EnumrCallLemmas
import SpinelSem.EwoEnumrLemmas
import SpinelSem.ArrEwiSliceConsLemmas
import SpinelSem.HashEwoConsCarryLemmas

/-!
# 配列・Range の `each_with_index.each_with_object(g).each_cons` で窓の値の組の配列をブロックが書き換えて持ち越す形

docs/decisions/2026-12-14-ewi-ewo-cons-carry-memo.md。`xs.each_with_index.each_with_object(g).each_cons(n)` の Enumerator は、配列・Range の
`each_with_index` の Enumerator（値は新しい配列 `[x, i]`）に `each_with_object(g)`（値は新しい配列 `[[x, i], g]`）と `each_cons(n)` を
重ねたもの。値の形は Hash の `each_with_object(g)` の値 `[[キー, 値], g]` と同じなので、版つきの値の関係は `hashEwoCR`（組の中身を
`[x, i]` にする）、ブロックが書き換えてよい番地は `headArrs` をそのまま使う。新しく要るのは、Enumerator に重ねた `each_with_object(g)` の
`%each_pack` を、値の番地をその回の始まりで言う形（`ChunkStopsETXM`）で言うことだけ。

- `ewoRFM`: `ewoRF` の、値の番地をその回の始まりのヒープの長さ `M` で言う版
- `ewo_enumr_chunkStopsETXM`: **中の Enumerator の `%each_pack` の `ChunkStopsETXM` から、`each_with_object(g)` の Enumerator の
  `%each_pack` の `ChunkStopsETXM` を出す**（`ewo_enumr_chunkStopsETXSG` の写し）
- `arr_ewi_ewo_cons_chunkStopsETXSGV`・`range_ewi_ewo_cons_chunkStopsETXSGV`: `xs.each_with_index.each_with_object(g).each_cons(n)`・
  `(lo..up).each_with_index.each_with_object(g).each_cons(n)` の Enumerator の `%each_pack` を `ChunkStopsETXSG`（`SR` は
  `consSRVF headArrs (hashEwoCR cv g len)`）で
-/

namespace SpinelSem

/-- `each_with_object(g)` の Enumerator（中は Enumerator）の `%each_pack` が `i` 番目に渡す値: その回の始まりのヒープの長さ `M` 以上の
番地の組の配列 `[x, g]`。`x` は中の Enumerator が `i` 番目に渡す値（`R0 i M`）。 -/
def ewoRFM (R0 : Nat → Nat → Heap → Value → Prop) (g : Value) : Nat → Nat → Heap → Value → Prop :=
  fun i M H v => ∃ p x, v = .ref "Array" p ∧ M ≤ p ∧ arrGet H p = some [x, g] ∧ R0 i M H x

/-- **Enumerator に重ねた `each_with_object(g)` の Enumerator の `%each_pack`（値の番地をその回の始まりで言う形）**:
`ewo_enumr_chunkStopsETXSG` の `ChunkStopsETXM` 版。番地 `a` の Enumerator が番地 `b` の Enumerator の `each_with_object(g)` を覚えていて、
`b` の `%each_pack` が値 `R0 i M` を順に渡す（`ChunkStopsETXM`）なら、`a` の `%each_pack` は `i` 番目に、その回の始まりより後ろの
新しい組の配列 `[x, g]`（`x` は `R0 i M` を満たす）を渡す。 -/
theorem ewo_enumr_chunkStopsETXM {B X : Prop} {W T : Nat → Prop} {ms : Methods}
    {k a b n : Nat} {g : Value} {c : Ctx} {h : Heap} {Pb : Heap → Prop} {R0 : Nat → Nat → Heap → Value → Prop}
    (hms : EnumrFree ms) (hwo : NoDef ms "Enumerator#each_with_object&") (haW : ¬ W a)
    (hO : EnumObj h a (.ref "Enumerator" b) (.sym "each_with_object") g)
    (hb : ChunkStopsETXM B X W T (fun y st => table ms (k + 2) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" b] { c with blk := some y } st) (fun st => Pb st.heap) h n R0)
    (hmono : ∀ i M (H t : Heap) v, R0 i M H v → R0 i M (H ++ t) v) :
    ChunkStopsETXM B X W T (fun y st => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } st) (fun st => Pb st.heap) h n (ewoRFM R0 g) := by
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
    let arrO : HeapObj := .arr [v, g]
    let Ey : Env := (P.set enumX v).set enumY g
    let Sy : St := { env := Ey, out := s.out, heap := s.heap ++ [arrO], frames := F }
    have hRy : ewoRFM R0 g i s0.heap.length Sy.heap (.ref "Array" s.heap.length) :=
      ⟨s.heap.length, v, rfl, hT.1, by simp [Sy, s, arrO], hmono _ _ _ _ _ hR⟩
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
    have hTy : HeapUpd T ({ s0 with frames := F } : St).heap Sy.heap := hT.trans (HeapUpd.append _ _ _)
    rcases hy i hi { s0 with frames := F } Ey Sy.heap (.ref "Array" s.heap.length) hJF hTy huy hRy with
      ⟨v', s', h1, he1, hu1, hJ1⟩ | ⟨dd, w, s', h1, hdd, hB1, hQ⟩ | ⟨cl, m, rv, s', h1, hX1, hQ⟩
    · left
      have hYc := hYv _ h1
      simp only [retToO_ok, handleO_ok, excO_ok] at hYc
      subst hY2
      rw [yieldBlkO_cons hsf]
      simp [blockM, bindParams, yieldArgs_one, denoteArgs_cons, denoteArgs_nil, denote, rubym, var, yieldM, yieldO, hWb', hWi', hYc]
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
  have hJ0 : J' 0 S2 := ⟨Nat.zero_le _, W1, P0, st.frames, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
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

/-- `each_with_index` の値に重ねた `ewoRFM` の値は、組の中身を `cv (i + 1 - n) i = [ys[i], i]`（`hcv`）にした `hashEwoCR` を満たす。 -/
theorem ewoRFM_ewi_hashEwoCR {cv : Nat → Nat → List Value} {ys : List Value} {g : Value} {n i M : Nat} {H : Heap} {v : Value}
    (hcv : ∀ i (hi : i < ys.length), cv (i + 1 - n) i = [ys[i], .int (i : Int)])
    (hr : ewoRFM (fun i M H v => ewiR ys M i H v) g i M H v) : hashEwoCR cv g ys.length (i + 1 - n) i M H v := by
  obtain ⟨p, x, hv, hp, hg, q, hx, hq, hi, hgq⟩ := hr
  subst hx
  exact ⟨p, q, hv, hp, hq, hi, hg, by rw [hcv i hi]; exact hgq⟩

/-- **`xs.each_with_index.each_with_object(g).each_cons(n)` の Enumerator の `%each_pack`（ブロックが窓の値の組の配列を書き換えて
次の窓に持ち越す形）**: 番地 `e` の Enumerator が番地 `ba` の配列 `ys` の `each_with_index` を、番地 `b` の Enumerator が `e` の
`each_with_object(g)` を、番地 `a` の Enumerator が `b` の `each_cons(n)`（`0 < n < 2^62`）を覚えていれば、`a` の `%each_pack` は
`hash_ewo_cons_chunkStopsETXSGV` と同じ約束を満たす。`cv (i + 1 - n) i` は元の組 `[ys[i], i]`（`hcv`）。 -/
theorem arr_ewi_ewo_cons_chunkStopsETXSGV {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a b e ba n : Nat}
    {fs : List (String × Value)} {ys : List Value} {g g0 : Value} {c : Ctx} {h : Heap} {cv : Nat → Nat → List Value}
    (hms : EnumrFree ms) (hwo : NoDef ms "Enumerator#each_with_object&") (hms2 : NoDef ms "Enumerator#each_cons&")
    (haW : ¬ W a) (hbW : ¬ W b) (heW : ¬ W e) (hyW : ¬ W ba)
    (hOe : EnumObj h e (.ref "Array" ba) (.sym "each_with_index") g0) (hya : arrGet h ba = some ys)
    (hOb : EnumObj h b (.ref "Enumerator" e) (.sym "each_with_object") g)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hfuel : ys.length < c.fuel) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hcv : ∀ i (hi : i < ys.length), cv (i + 1 - n) i = [ys[i], .int (i : Int)]) :
    ChunkStopsETXSG B X W (fun _ => False) (consSRVF headArrs (hashEwoCR cv g ys.length) h.length) (fun _ _ => True)
      (fun _ _ => True)
      (fun y s => table ms (k + 6) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (ys.length + 1 - n)
      (heldConsLRV (hashEwoCR cv g ys.length) n h.length) :=
  enumr_cons_enumr_chunkStopsETXSG (k := k + 2) (hms "Enumerator#%each_pack&" (by decide)) haW hf hrecv hmeth harg
    (enumr_each_cons_stopsETXSGVF (k := k + 2) hms2 hn hn' (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hfuel)
      (fun _ hj => hj.elim)
      (fun _ _ _ _ _ _ hr _ hag => hashEwoCR_loc hr hag) (fun _ _ _ _ _ hr => hashEwoCR_pos hr)
      (fun _ _ _ _ _ _ _ hr hf => hashEwoCR_fp hr hf)
      (chunkStopsETXM_mono_R (fun _ _ _ _ hr => ewoRFM_ewi_hashEwoCR hcv hr)
        (ewo_enumr_chunkStopsETXM (k := k) (Pb := fun H => h.length ≤ H.length) hms hwo
          (fun hx => hx.elim hbW (fun h => by have := hOb.lt; omega)) hOb
          (arr_ewi_pack_stopsETXM (k := k) hms (fun hx => hx.elim heW (fun h => by have := hOe.lt; omega))
            (fun hx => hx.elim hyW (fun h => by have := arrGet_lt hya; omega)) hOe hya hfuel)
          (fun i M _ t _ hr => ewiR_mono ys M i _ t _ hr))))

/-- **`(lo..up).each_with_index.each_with_object(g).each_cons(n)` の Enumerator の `%each_pack`**: `arr_ewi_ewo_cons_chunkStopsETXSGV` の
受け手が Range の形。 -/
theorem range_ewi_ewo_cons_chunkStopsETXSGV {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a b e n : Nat}
    {fs : List (String × Value)} {lo up : Int} {x : Bool} {g g0 : Value} {c : Ctx} {h : Heap} {cv : Nat → Nat → List Value}
    (hms : EnumrFree ms) (hwo : NoDef ms "Enumerator#each_with_object&") (hms2 : NoDef ms "Enumerator#each_cons&")
    (haW : ¬ W a) (hbW : ¬ W b) (heW : ¬ W e)
    (hOe : EnumObj h e (.range lo up x) (.sym "each_with_index") g0)
    (hOb : EnumObj h b (.ref "Enumerator" e) (.sym "each_with_object") g)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hfuel : rangeLen lo up x < c.fuel) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hcv : ∀ i (hi : i < (rangeVals lo up x).length), cv (i + 1 - n) i = [(rangeVals lo up x)[i], .int (i : Int)]) :
    ChunkStopsETXSG B X W (fun _ => False) (consSRVF headArrs (hashEwoCR cv g (rangeVals lo up x).length) h.length)
      (fun _ _ => True) (fun _ _ => True)
      (fun y s => table ms (k + 6) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h ((rangeVals lo up x).length + 1 - n)
      (heldConsLRV (hashEwoCR cv g (rangeVals lo up x).length) n h.length) :=
  enumr_cons_enumr_chunkStopsETXSG (k := k + 2) (hms "Enumerator#%each_pack&" (by decide)) haW hf hrecv hmeth harg
    (enumr_each_cons_stopsETXSGVF (k := k + 2) hms2 hn hn'
      (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by simpa using hfuel)) (fun _ hj => hj.elim)
      (fun _ _ _ _ _ _ hr _ hag => hashEwoCR_loc hr hag) (fun _ _ _ _ _ hr => hashEwoCR_pos hr)
      (fun _ _ _ _ _ _ _ hr hf => hashEwoCR_fp hr hf)
      (chunkStopsETXM_mono_R (fun _ _ _ _ hr => ewoRFM_ewi_hashEwoCR hcv hr)
        (ewo_enumr_chunkStopsETXM (k := k) (Pb := fun H => h.length ≤ H.length) hms hwo
          (fun hx => hx.elim hbW (fun h => by have := hOb.lt; omega)) hOb
          (range_ewi_pack_stopsETXM (k := k) hms (fun hx => hx.elim heW (fun h => by have := hOe.lt; omega)) hOe hfuel)
          (fun i M _ t _ hr => ewiR_mono _ M i _ t _ hr))))

end SpinelSem
