import SpinelSem.EnumrConsFreshLemmas

/-!
# 窓の配列をブロックが書き換える `each_cons`

docs/decisions/2026-12-13-enumr-cons-mutate.md。`EnumrConsFreshLemmas` の `enumr_each_cons_stopsETXM` は、利用者のブロックが
書き換えてよい番地を呼び出しより前に限っていた（`hWt`）。窓の配列は回すたびに作る写しで、その回のヒープの最後の番地にある。
ブロックがその回に書き換えてよいのは、呼び出しより前の番地と、渡された窓の配列とそれより後ろ（その回に作った番地）だけ、という
回ごとの約束を `ChunkStopsETXSG` の `SR`（`consSR`）で言う。窓の中の値（`[組の配列, memo]` など）は次の窓と同じ配列なので、
この約束の外にある。

- `consSR L H H'`: `L` 以上でヒープ `H` の最後より前の番地は変わらない
- `heapUpd_of_consSR`: `HeapUpd W` と `consSR` から、呼び出しより前の `W` と最後の番地より後ろだけを書き換えたこと
- `rin_take_upd`: 値の関係が `M` から `L` までの番地だけで決まるなら、そこを書き換えない更新で崩れない
- `enumr_each_cons_stopsETXSG`: 中の `%each_pack` が `ChunkStopsETXM` なら、`each_cons(n) { ... }` は `ChunkStopsETXSG`（`SR` が `consSR`）
- `enumr_cons_enumr_chunkStopsETXSG`・`hash_ewo_cons_chunkStopsETXSG`: それを Enumerator にした形と、`h.each_with_object(g).each_cons(n)`
-/

namespace SpinelSem

/-- **窓の先頭の値の番地**: ヒープ `H` の最後の番地が配列で、その先頭が番地 `p` の配列。`each_cons` が渡す窓の配列はその回のヒープの
最後の番地にあり、その先頭は、次の窓には入らない値。 -/
def consHead (H : Heap) (p : Nat) : Prop := ∃ ws, H.getLast? = some (.arr ws) ∧ ws.head? = some (.ref "Array" p)

/-- **窓の回の約束**: 番地 `L` 以上で、`H` の最後の番地より前は、窓の先頭の値の配列（`consHead`）のほかは `H'` でも変わらない。 -/
def consSR (L : Nat) (H H' : Heap) : Prop := ∀ p, L ≤ p → p + 1 < H.length → ¬ consHead H p → H'[p]? = H[p]?

/-- **窓とその番地**: `heldConsR` に、窓の配列がそのときのヒープの最後の番地にあることを足したもの。 -/
def heldConsLR (Rin : Nat → Nat → Heap → Value → Prop) (n L : Nat) : Nat → Heap → Value → Prop :=
  fun j H v => heldConsR Rin n L j H v ∧ ∀ q, v = .ref "Array" q → q + 1 = H.length

/-- 最後の番地だけを書き換えても `consSR` は成り立つ。 -/
theorem consSR_set {L q : Nat} {H : Heap} (hq : q + 1 = H.length) (x : HeapObj) : consSR L H (H.set q x) :=
  fun p _ hp _ => List.getElem?_set_ne (by omega)

theorem consSR_refl (L : Nat) (H : Heap) : consSR L H H := fun _ _ _ _ => rfl

theorem consSR_of_le {L : Nat} {H H' : Heap} (hl : H.length ≤ L) : consSR L H H' := fun _ hp hp' _ => by omega

/-- 窓の配列が最後の番地 `q` にあれば、その先頭の値の配列（番地 `p`）だけを書き換えても `consSR` は成り立つ。 -/
theorem consSR_set_head {L q p : Nat} {H : Heap} {ws : List Value} (hq : q + 1 = H.length) (hg : arrGet H q = some ws)
    (hh : ws.head? = some (.ref "Array" p)) (x : HeapObj) : consSR L H (H.set p x) := by
  intro p' _ hp' hnc
  by_cases hpp : p = p'
  · subst hpp
    refine absurd ⟨ws, ?_, hh⟩ hnc
    rw [List.getLast?_eq_getElem?, show H.length - 1 = q by omega]
    unfold arrGet at hg
    split at hg <;> simp_all
  · exact List.getElem?_set_ne hpp

/-- 窓の配列が最後の番地にあれば、その先頭の値の番地（`consHead`）は窓の `j` 番目の値。 -/
theorem consHead_win {H : Heap} {q j n p : Nat} {ys : List Value} (hn : 0 < n)
    (hg : arrGet H q = some ((ys.drop j).take n)) (hq : q + 1 = H.length) (hc : consHead H p) :
    ys[j]? = some (.ref "Array" p) := by
  obtain ⟨ws, hl, hh⟩ := hc
  have hq' : H[q]? = some (.arr ws) := by
    rw [List.getLast?_eq_getElem?, show H.length - 1 = q by omega] at hl; exact hl
  simp only [arrGet, hq'] at hg
  cases hg
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  simpa [List.head?_take, List.head?_drop] using hh

theorem heapUpd_of_consSR {W : Nat → Prop} {L : Nat} {H H' : Heap} (hu : HeapUpd W H H') (hs : consSR L H H') :
    HeapUpd (fun p => (W p ∧ p < L) ∨ H.length ≤ p + 1 ∨ consHead H p) H H' := by
  refine ⟨hu.1, fun p hp hx => ?_⟩
  by_cases hpL : p < L
  · exact hu.2 p hp fun hw => hx (.inl ⟨hw, hpL⟩)
  · exact hs p (by omega) (Decidable.byContradiction fun h => hx (.inr (.inl (by omega)))) (fun hc => hx (.inr (.inr hc)))

/-- **番地 `M` から `L` までで決まる値の関係**: `H` の先頭 `L` 個で `Rin` が成り立ち、`M` 以上 `L` 未満の番地を書き換えない更新なら、
更新したヒープでも、その先頭 `L` 個でも成り立つ。 -/
theorem rin_take_upd {Rin : Nat → Nat → Heap → Value → Prop}
    (hloc : ∀ i M H H' v, Rin i M H v → H.length ≤ H'.length → (∀ p, M ≤ p → p < H.length → H'[p]? = H[p]?) →
      Rin i M H' v)
    {i M L : Nat} {H H' : Heap} {v : Value} {Xw : Nat → Prop} (hr : Rin i M (H.take L) v) (hL : L ≤ H.length)
    (hu : HeapUpd Xw H H') (hX : ∀ p, M ≤ p → p < L → ¬ Xw p) :
    Rin i M H' v ∧ Rin i M (H'.take L) v := by
  have hl : (H.take L).length = L := by simp; omega
  have hl' : L ≤ H'.length := Nat.le_trans hL hu.1
  have hg : ∀ p, M ≤ p → p < L → H'[p]? = (H.take L)[p]? := fun p hM hp => by
    rw [List.getElem?_take_of_lt hp]; exact hu.2 p (by omega) (hX p hM hp)
  refine ⟨hloc _ _ _ _ _ hr (by omega) (fun p hM hp => hg p hM (by omega)), hloc _ _ _ _ _ hr (by simp; omega) ?_⟩
  intro p hM hp
  rw [List.getElem?_take_of_lt (by omega)]; exact hg p hM (by omega)

/-- **Enumerator の `each_cons(n) { ... }`（ブロックが窓の配列を書き換えてよい形）**: `enumr_each_cons_stopsETXM` の一般化。
利用者のブロックは、`W` の番地のほか、その回に渡された窓の配列とそれより後ろの番地を書き換えてよい（`consSR`。`W` に呼び出しより
後ろの番地を入れてもよいが、前の回の窓の値は `consSR` が守る）。`Rin i M H v` は、ヒープの `M` 以上 `H` の長さ未満の番地だけで
決まること（`hloc`）。中の Enumerator が回しているあいだだけ書き換える番地 `T` は、呼び出しより前の番地。 -/
theorem enumr_each_cons_stopsETXSG {B X : Prop} {W T : Nat → Prop} {Rin : Nat → Nat → Heap → Value → Prop}
    {ms : Methods} {k a n N : Nat} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Enumerator#each_cons&") (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : min n N < c.fuel)
    (hTt : ∀ j, T j → j < h.length)
    (hloc : ∀ i M H H' v, Rin i M H v → H.length ≤ H'.length → (∀ p, M ≤ p → p < H.length → H'[p]? = H[p]?) →
      Rin i M H' v)
    (hpos : ∀ i M H v p, Rin i M H v → v = .ref "Array" p → M ≤ p ∧ p < H.length)
    (hin : ChunkStopsETXM B X (fun j => W j ∨ h.length ≤ j) T
      (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun s => h.length ≤ s.heap.length) h N Rin) :
    ChunkStopsETXSG B X W T (consSR h.length) (fun _ _ => True) (fun _ _ => True)
      (fun y s => table ms (k + 3) (blockName "Enumerator#each_cons") [.ref "Enumerator" a, .int n]
      { c with blk := some y } s) (fun _ => True) h (N + 1 - n) (heldConsLR Rin n h.length) := by
  intro Y st J Q _ hst _ hJe hJT hQT _ hJ0 hY
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : enumrEachConsBody.hasProcRet = false := by decide
  have hpr2 : consBlkE.hasProcRet = false := by decide
  have hlt : ¬ ((4611686018427387904 : Int) ≤ (n : Int)) := by omega
  have hn0 : n ≠ 0 := by omega
  have hsr : ∀ H', consSR h.length h H' := fun _ => consSR_of_le (by omega)
  dsimp only
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrEachCons]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod]
  simp [enumrEachConsBody, enumSizeArgE, numNotIntE, argErrE, enumrNewE, denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, arrLit, allocO,
    Methods.find?, Expr.hasProcRet, Expr.hasProcRetList, hpr2, cmpA, isAVH, isAV, Value.className, classAncestors, objectTail,
    reservedClassNames, evalBinOp_le, evalBinOp_ge, hlt, hn0,
    withHomeO, selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, Env.lookup, catchRetO, enumR, outOfModelE, bindO]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  let q0 := st.heap.length
  let E1 : Env := [("%r", .ref "Array" q0), ("%mixed", .nil), ("%block", .bool true), ("self", .ref "Enumerator" a), ("%a", .int n)]
  let Bk := yieldBlkO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) consBlkE
    { mode := c.mode, fuel := c.fuel, blk := some Y })
  let W' : Nat → Prop := fun j => W j ∨ h.length ≤ j
  let Wu : Nat → Prop := fun j => W j ∧ j < h.length
  let Wi : Nat → Prop := fun j => (W j ∨ T j) ∨ h.length ≤ j
  let Wq : Nat → Prop := fun j => h.length ≤ j
  let I : Nat → St → Prop := fun i s => ∃ zs : List Value, zs.length = i ∧
    ConsInvV J zs n (.ref "Enumerator" a) h Wq i s ∧ HeapUpd Wi h s.heap ∧
    ∀ E F q, s.frames = E :: F → List.lookup "%r" E = some (.ref "Array" q) →
      ∀ t (ht : t < zs.length), i + 1 - n ≤ t → ∃ M L, h.length ≤ M ∧ (i < n → q < M) ∧ L ≤ s.heap.length ∧
        Rin t M (s.heap.take L) zs[t] ∧
        ∀ t' (ht' : t' < t), i + 1 - n ≤ t' → ∀ p, zs[t']'(Nat.lt_trans ht' ht) = .ref "Array" p → p < M
  let Q' : Error → St → Prop := fun e s =>
    (∃ d w, e = .brkOut d w ∧ d < st.frames.length ∧ ∀ E : Env, Q e { s with env := E, frames := s.frames.tail }) ∨
    (∃ cl m rv, e = .exc cl m rv ∧ ∀ E : Env, Q e { s with env := E, frames := s.frames.tail })
  have hqT : ∀ j, Wq j → ¬ T j := fun j hj hT => by have := hTt j hT; simp only [Wq] at hj; omega
  have hWt' : ∀ j, h.length ≤ j → ¬ (Wu j ∨ T j) := fun j hj hx => hx.elim (fun hw => by have := hw.2; omega)
    (fun ht => by have := hTt j ht; omega)
  have hI0 : I 0 (St.mk E1 st.out (st.heap ++ [.arr []]) (E1 :: st.frames)) := by
    refine ⟨[], rfl, ⟨E1, st.frames, st.env, st.heap, [.arr []], q0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ => Nat.le_refl _, hst.1, hst.1, ?_, Nat.zero_le _, ?_⟩, ((hst.mono fun _ h => .inl (.inl h)).trans (HeapUpd.append _ _ _)),
      fun _ _ _ _ _ t ht => absurd ht (Nat.not_lt_zero _)⟩
    · rw [consPart_zero]; simp [arrGet, q0]
    · rw [show 0 + 1 - n = 0 by omega]; simpa using hJ0
  obtain ⟨r, s', hrun, hcase⟩ := hin Bk (St.mk E1 st.out (st.heap ++ [.arr []]) (E1 :: st.frames)) I Q'
    (by simp; have := hst.1; omega) ((hst.mono fun _ h => .inl h).trans (HeapUpd.append _ _ _))
    (fun _ _ _ hs => hs)
    (fun i s H ⟨zs, hzl, hsl, hu, htr⟩ hT => ⟨zs, hzl, by simpa using hsl.updT (fun i s H hJ hu => hJT i s H hJ hu trivial) hqT hT s.env,
      hu.trans (hT.mono fun _ h => .inl (.inr h)), fun E F q hF hr t ht hle =>
        (htr E F q hF hr t ht hle).imp fun M ⟨L, hM1, hM2, hL, hM3, hM4⟩ =>
          ⟨L, hM1, hM2, Nat.le_trans hL hT.1,
            (rin_take_upd hloc hM3 hL hT (fun p hp _ hx => by have := hTt p hx; omega)).2, hM4⟩⟩)
    (fun e s H hQ hT hl => by
      rcases hQ with ⟨d, w, rfl, hd, hQ⟩ | ⟨cl, m, rv, rfl, hQ⟩
      · exact .inl ⟨d, w, rfl, hd, fun E => by simpa using hQT _ _ H (hQ E) hT trivial hl⟩
      · exact .inr ⟨cl, m, rv, rfl, fun E => by simpa using hQT _ _ H (hQ E) hT trivial hl⟩)
    hI0
    (fun i hi s0 e H v ⟨zs, hzl, hsl, hu0, htr⟩ hT hu hR => by
      obtain ⟨E, F, q, hF, hr, hqlt, hqW⟩ : ∃ E F q, s0.frames = E :: F ∧ List.lookup "%r" E = some (.ref "Array" q) ∧
          q < s0.heap.length ∧ Wq q := by
        obtain ⟨E, F, _, _, _, q, hF, hr, -, -, -, -, -, -, -, -, -, hWq, hg, -⟩ := hsl
        exact ⟨E, F, q, hF, hr, arrGet_lt hg, hWq⟩
      let s : St := { s0 with env := e, heap := H }
      have hsl1 : ConsInvV J (zs ++ [v]) n (.ref "Enumerator" a) h Wq i s :=
        (hsl.updT (fun i s H hJ hu => hJT i s H hJ hu trivial) hqT hT e).snoc hzl v
      have hu1 : HeapUpd Wi h H := hu.mono fun j hj => by
        rcases hj with (hj | hj) | hj
        · exact .inl (.inl hj)
        · exact .inr hj
        · exact .inl (.inr hj)
      have htr1 : ∀ t (ht : t < (zs ++ [v]).length), i + 1 - n ≤ t →
          ∃ M L, h.length ≤ M ∧ (i < n → q < M) ∧ L ≤ H.length ∧ Rin t M (H.take L) (zs ++ [v])[t] ∧
            ∀ t' (ht' : t' < t), i + 1 - n ≤ t' → ∀ p, (zs ++ [v])[t']'(Nat.lt_trans ht' ht) = .ref "Array" p → p < M := by
        intro t ht hle
        by_cases htl : t < zs.length
        · obtain ⟨M, L, hM1, hM2, hL, hM3, hM4⟩ := htr E F q hF hr t htl hle
          refine ⟨M, L, hM1, hM2, Nat.le_trans hL hT.1, ?_, fun t' ht' hle' p hp => ?_⟩
          · rw [List.getElem_append_left htl]
            exact (rin_take_upd hloc hM3 hL hT (fun p hp _ hx => by have := hTt p hx; omega)).2
          · rw [List.getElem_append_left (Nat.lt_trans ht' htl)] at hp
            exact hM4 t' ht' hle' p hp
        · have hte : t = zs.length := by simp at ht; omega
          subst hte
          refine ⟨s0.heap.length, H.length, hu0.1, fun _ => hqlt, Nat.le_refl _, ?_, fun t' ht' hle' p hp => ?_⟩
          · rw [List.getElem_append_right (Nat.le_refl _)]
            simp only [Nat.sub_self, List.getElem_singleton]
            rw [List.take_length]; exact hzl ▸ hR
          · rw [List.getElem_append_left ht'] at hp
            obtain ⟨M, L, -, -, hL, hM3, -⟩ := htr E F q hF hr t' ht' (by omega)
            have := (hpos _ _ _ _ _ hM3 hp).2
            have : (s0.heap.take L).length ≤ L := by rw [List.length_take]; omega
            omega
      let Xb : Nat → Prop := fun p => n ≤ i + 1 ∧ (zs ++ [v])[i + 1 - n]? = some (.ref "Array" p)
      have hXb : ∀ p, Xb p → h.length ≤ p ∧ p < H.length ∧ (i < n → q < p) := by
        intro p ⟨_, hp⟩
        have hlt : i + 1 - n < (zs ++ [v]).length := by simp [hzl]; omega
        obtain ⟨M, L, hM1, hM2, hL, hM3, -⟩ := htr1 (i + 1 - n) hlt (Nat.le_refl _)
        have hpv : (zs ++ [v])[i + 1 - n] = .ref "Array" p := (List.getElem?_eq_some_iff.1 hp).2
        obtain ⟨hMp, hpL⟩ := hpos _ _ _ _ _ hM3 hpv
        have : (H.take L).length ≤ L := by rw [List.length_take]; omega
        exact ⟨by omega, by omega, fun hlt' => by have := hM2 hlt'; omega⟩
      have hil : i < (zs ++ [v]).length := by simp [hzl]
      have hyi : (zs ++ [v])[i] = v := by simp [hzl]
      have hiN : i + 1 ≤ N := hi
      have hfuel' : min n (zs ++ [v]).length < c.fuel := by simp [hzl]; omega
      let Qs : Error → St → Prop := fun e s2 => Q e s2 ∧
        (B → (∃ d w, e = .brkOut d w) → HeapUpd W' H s2.heap) ∧ (X → (∃ cl m rv, e = .exc cl m rv) → HeapUpd W' H s2.heap)
      have hrelW : ∀ s1 s3 : St,
          HeapUpd (fun j => (i < n ∧ List.lookup "%r" E = some (.ref "Array" j)) ∨ H.length ≤ j) H s1.heap →
          HeapUpd W s1.heap s3.heap → HeapUpd W' H s3.heap := fun s1 s3 hrel hw =>
        (hrel.mono fun p hp => hp.elim (fun hx => .inr (by rw [hr] at hx; cases hx.2; exact hqW))
          (fun hx => .inr (Nat.le_trans hu1.1 hx))).trans (hw.mono fun _ h => .inl h)
      rcases cons_blk_stepEQH (W := fun j => Wu j ∨ T j) (Wu := fun p => Wu p ∨ Xb p) (Wi := Wi) (Wq := Wq) (ms := ms) (k := k) (a := a) (c := c)
          (Y := Y) (J := J) (Q := Qs) (Fl := st.frames.length) hn hn' hfuel'
          (fun j hj => by
            rcases hj with (hj | hj) | hj
            · by_cases hjl : j < h.length
              · exact .inl (.inl ⟨hj, hjl⟩)
              · exact .inr (by omega)
            · exact .inl (.inr hj)
            · exact .inr hj)
          (fun j hj => .inr hj) hJe (fun i s t hJ => hJT i s _ hJ (HeapUpd.append _ _ _) trivial) i hil s E F hF hsl1 hu1
          (fun j hj => Nat.le_trans hu1.1 hj)
          (fun p hp => hp.elim (fun hw => ⟨Nat.lt_of_lt_of_le hw.2 hu1.1, fun _ q' hq' p_eq => by
              rw [hr] at hq'; cases hq'; subst p_eq; have := hw.2; simp only [Wq] at hqW; omega⟩)
            (fun hx => ⟨(hXb p hx).2.1, fun hlt' q' hq' p_eq => by
              rw [hr] at hq'; cases hq'; subst p_eq; have := (hXb _ hx).2.2 hlt'; omega⟩))
          (by
            intro j hj s1 vv hJ hu' hEach hq hrel hji
            have hjN : j < N + 1 - n := by simp [hzl] at hj; omega
            have hR' : heldConsLR Rin n h.length j s1.heap vv := by
              obtain ⟨q1, hv1, hg1⟩ := hEach
              obtain ⟨q2, hv2, hq2, hql⟩ := hq
              refine ⟨?_, fun q' hq' => by rw [hv2] at hq'; cases hq'; exact hql⟩
              rw [hv1] at hv2; cases hv2
              have hjn : j + n = zs.length + 1 := by simp [hzl] at hj; omega
              refine ⟨q1, _, hv1, hq2, hg1, by simp [hzl]; omega, fun t ht => ?_⟩
              have ht' : t < n := by simp at ht; omega
              have heq : (((zs ++ [v]).drop j).take n)[t] = (zs ++ [v])[j + t]'(by simp [hzl]; omega) := by
                simp [List.getElem_take, List.getElem_drop]
              rw [heq]
              obtain ⟨M, L, hM1, hM2, hL, hM3, -⟩ := htr1 (j + t) (by simp [hzl]; omega) (by omega)
              exact ⟨M, hM1, (rin_take_upd hloc hM3 hL hrel (fun p hp hpL hx => hx.elim
                (fun hx => by rw [hr] at hx; cases hx.2; have := hM2 hx.1; omega) (fun hx => absurd (Nat.lt_of_lt_of_le hpL hL) (Nat.not_lt.2 hx)))).1⟩
            rcases hY j hjN s1 vv hJ (hu'.mono fun p hp => hp.imp_left And.left) hR' with
                ⟨v', s3, hY2, he3, hu3, hsr3, hJ3⟩ | ⟨d, w, s3, hY2, hd, hB, hQ⟩ | ⟨cl, m, rv, s3, hY2, hX, hQ⟩
            · obtain ⟨q1, hv1, hg1⟩ := hEach
              obtain ⟨q2, hv2, -, hql⟩ := hq
              rw [hv1] at hv2; cases hv2
              exact .inl ⟨v', s3, hY2, he3, (heapUpd_of_consSR hu3 hsr3).mono fun p hp => by
                rcases hp with hp | hp | hp
                · exact .inl (.inl hp)
                · exact .inr hp
                · exact .inl (.inr ⟨by simp [hzl] at hj; omega,
                    by rw [← hji]; exact consHead_win hn hg1 hql hp⟩), hJ3⟩
            · exact .inr (.inl ⟨d, w, s3, hY2, hd, fun E => ⟨hQ E, fun hb _ => hrelW s1 s3 hrel (hB hb).1,
                (fun _ ⟨_, _, _, h⟩ => by cases h)⟩⟩)
            · exact .inr (.inr ⟨cl, m, rv, s3, hY2, fun E => ⟨hQ E, (fun _ ⟨_, _, h⟩ => by cases h),
                fun hx _ => hrelW s1 s3 hrel (hX hx).1⟩⟩)) with
        ⟨v', s'', e1, he1, hu'', hsl'', hsame⟩ | ⟨d, w, s'', e1, hd, hQ⟩ | ⟨cl, m, rv, s'', e1, hQ⟩
      · rw [hyi] at e1
        refine .inl ⟨v', s'', e1, he1, hu''.mono fun j hj => ?_, zs ++ [v], by simp [hzl], hsl'', hu1.trans (hu''.mono fun j hj => ?_), ?_⟩
        · rcases hj with (hj | hj) | hj | hj
          · exact .inl hj.1
          · exact .inr (hXb j hj).1
          · rw [hr] at hj; cases hj.2; exact .inr hqW
          · exact .inr (Nat.le_trans hu1.1 hj)
        · rcases hj with (hj | hj) | hj | hj
          · exact .inl (.inl hj.1)
          · exact .inr (hXb j hj).1
          · rw [hr] at hj; cases hj.2; exact .inr hqW
          · exact .inr (Nat.le_trans hu1.1 hj)
        · intro E' F' q' hF' hr' t ht hle
          obtain ⟨M, L, hM1, hM2, hL, hM3, hM4⟩ := htr1 t ht (by omega)
          refine ⟨M, L, hM1, fun hlt' => ?_, Nat.le_trans hL hu''.1, (rin_take_upd hloc hM3 hL hu'' (fun p hp hpL hx => hx.elim
            (fun hW => hW.elim (fun hW => by have := hW.2; omega)
              (fun hX => by
                have := hM4 (i + 1 - n) (by have := hX.1; omega) (Nat.le_refl _) p (List.getElem?_eq_some_iff.1 hX.2).2
                omega))
            (fun hx => hx.elim (fun hx => by rw [hr] at hx; cases hx.2; have := hM2 hx.1; omega)
              (fun hx => absurd (Nat.lt_of_lt_of_le hpL hL) (Nat.not_lt.2 hx))))).2,
            fun t' ht' hle' p hp => hM4 t' ht' (by omega) p hp⟩
          have hqq : q' = q := by
            have := hsame (by omega) E' F' hF'
            rw [hr', hr] at this; cases this; rfl
          subst hqq
          exact hM2 (by omega)
      · rw [hyi] at e1
        exact .inr (.inl ⟨d, w, s'', e1, by simp; omega, fun hb => by simpa using (hQ s''.env).2.1 hb ⟨d, w, rfl⟩,
          fun E => .inl ⟨d, w, rfl, hd, fun E' => by simpa using (hQ E').1⟩⟩)
      · rw [hyi] at e1
        exact .inr (.inr ⟨cl, m, rv, s'', e1, fun hx => by simpa using (hQ s''.env).2.2 hx ⟨cl, m, rv, rfl⟩,
          fun E => .inr ⟨cl, m, rv, rfl, fun E' => by simpa using (hQ E').1⟩⟩))
  dsimp only at hrun
  rcases hcase with ⟨x, rfl, he', hu', hIn⟩ | ⟨e, rfl, ⟨d, w, rfl, hd, hQ⟩ | ⟨cl, m, rv, rfl, hQ⟩, hBr, hXr⟩
  · obtain ⟨zs, hzl, ⟨E, F, E2, H1, t, q, hF, hr, hm, hx, hy, hc, ha, hself, hH, hq1, hq2, hWq, hg, hil, hJ⟩, -, -⟩ := hIn
    have hcb := callBlockO_ok (st := St.mk E1 st.out (st.heap ++ [.arr []]) st.frames) hrun hF
    erw [hcb]
    simp [hself]
    refine ⟨_, _, ⟨rfl, rfl⟩, .inl ⟨⟨_, rfl⟩, rfl, heapUpd_tail_iff.1 hu', hsr _, ?_⟩⟩
    have := hJe _ _ st.env (hJT _ _ _ hJ (HeapUpd.append _ _ t) trivial)
    rw [hH]; simpa using this
  · have hcb : callBlockO (table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
        { c with blk := some Bk }) (St.mk E1 st.out (st.heap ++ [.arr []]) st.frames) =
        (.error (.brkOut d w), popFrameSt (St.mk E1 st.out (st.heap ++ [.arr []]) st.frames) s') := by
      simp only [callBlockO]
      erw [hrun]
      simp [Nat.ne_of_lt hd]
    erw [hcb]
    exact ⟨_, _, rfl, .inr ⟨_, rfl, by simpa [popFrameSt] using hQ (s'.frames.headD E1),
      fun hb _ _ _ => ⟨by simpa [popFrameSt] using heapUpd_tail_iff.1 (hBr hb d w rfl), hsr _⟩, (fun _ _ _ _ h => by cases h)⟩⟩
  · have hcb := callBlockO_exc (st := St.mk E1 st.out (st.heap ++ [.arr []]) st.frames) hrun
    erw [hcb]
    exact ⟨_, _, rfl, .inr ⟨_, rfl, by simpa [popFrameSt] using hQ _, (fun _ _ _ h => by cases h),
      fun hx _ _ _ _ => ⟨by simpa [popFrameSt] using heapUpd_tail_iff.1 (hXr hx cl m rv rfl), hsr _⟩⟩⟩

/-- **Enumerator を受け手にした `each_cons(n)` の Enumerator の `%each_pack`**: `enumr_cons_enumr_chunkStopsETX` の `ChunkStopsETXSG` 版。 -/
theorem enumr_cons_enumr_chunkStopsETXSG {B X : Prop} {W T : Nat → Prop} {SR TR : Heap → Heap → Prop} {G : Nat → Heap → Prop}
    {ms : Methods} {k a b n : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap} {N : Nat} {R : Nat → Heap → Value → Prop}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hbW : ¬ W b)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" a)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hin : ChunkStopsETXSG B X W T SR TR G (fun y s => table ms (k + 3) (blockName "Enumerator#each_cons")
      [.ref "Enumerator" a, .int n] { c with blk := some y } s) (fun _ => True) h N R) :
    ChunkStopsETXSG B X W T SR TR G (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
      { c with blk := some y } s) (fun _ => True) h N R :=
  chunkStopsETXSG_layer (ls := [enumX, enumY]) (table ms (k + 3)) c
    (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v) hin
    (fun Y st _ hst => enumr_cons_pack_unfold hms0 (hst.fieldsGet hbW hf) hrecv hmeth harg) ⟨rfl, rfl, by simp [enumX, enumY]⟩

/-- `hashEwoR` は、番地 `M` 以上でヒープの長さ未満の番地だけで決まる。 -/
theorem hashEwoR_loc {es : List (Value × Value)} {g : Value} {M i : Nat} {H H' : Heap} {v : Value}
    (hr : hashEwoR es g M i H v) (hag : ∀ p, M ≤ p → p < H.length → H'[p]? = H[p]?) : hashEwoR es g M i H' v := by
  obtain ⟨p, q, kv, he, hv, hp, hq, hg1, hg2⟩ := hr
  refine ⟨p, q, kv, he, hv, hp, hq, ?_, ?_⟩
  · unfold SpinelSem.arrGet at hg1 ⊢; rw [hag p hp (arrGet_lt hg1)]; exact hg1
  · unfold SpinelSem.arrGet at hg2 ⊢; rw [hag q hq (arrGet_lt hg2)]; exact hg2

/-- `hashEwoR` の値の配列は、番地 `M` 以上でヒープの長さ未満。 -/
theorem hashEwoR_pos {es : List (Value × Value)} {g : Value} {M i p : Nat} {H : Heap} {v : Value}
    (hr : hashEwoR es g M i H v) (hv : v = .ref "Array" p) : M ≤ p ∧ p < H.length := by
  obtain ⟨p', q, kv, he, hv', hp, hq, hg1, hg2⟩ := hr
  rw [hv'] at hv; cases hv
  exact ⟨hp, arrGet_lt hg1⟩

/-- **`h.each_with_object(g).each_cons(n)` の Enumerator の `%each_pack`（ブロックが窓の配列を書き換えてよい形）**:
`hash_ewo_cons_chunkStopsETX` の `ChunkStopsETXSG` 版。利用者のブロックは、Enumerator と Hash のほかの番地 `W`（呼び出しより後ろの番地を
入れてもよい）を書き換えてよいが、窓の回ごとに、渡された窓の配列とそれより後ろの番地のほかは呼び出しより後ろの番地を書き換えない
（`consSR`）。 -/
theorem hash_ewo_cons_chunkStopsETXSG {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a b ha n : Nat} {g : Value}
    {fs : List (String × Value)} {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Hash#each_with_object&")
    (hms2 : NoDef ms "Enumerator#each_cons&") (haW : ¬ W a) (hbW : ¬ W b) (hhW : ¬ W ha)
    (hO : EnumObj h b (.ref "Hash" ha) (.sym "each_with_object") g)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hh : hashGet h ha = some (es, d, m)) (hfuel : es.length < c.fuel) (hn : 0 < n) (hn' : n < 2 ^ 62) :
    ChunkStopsETXSG B X W (· = ha) (consSR h.length) (fun _ _ => True) (fun _ _ => True)
      (fun y s => table ms (k + 6) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (es.length + 1 - n)
      (heldConsLR (fun i M H v => hashEwoR es g M i H v ∧ h.length ≤ M) n h.length) := by
  have hbl : b < h.length := by obtain ⟨_, hfb, -⟩ := hO; exact fieldsGet_lt hfb
  have hal : ha < h.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  exact enumr_cons_enumr_chunkStopsETXSG (k := k + 2) hms0 haW hf hrecv hmeth harg
    (enumr_each_cons_stopsETXSG (k := k + 2) hms2 hn hn' (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hfuel)
      (fun j hj => hj ▸ hal)
      (fun _ _ _ _ _ ⟨hr, hM⟩ _ hag => ⟨hashEwoR_loc hr hag, hM⟩)
      (fun _ _ _ _ _ ⟨hr, _⟩ hv => hashEwoR_pos hr hv)
      (chunkStopsETXM_mono_R (fun _ _ _ _ hr => hr.1)
        (hash_ewo_pack_stopsETXIM (k := k) (L0 := h.length) hms0 hms1 (fun hx => hx.elim hbW (fun h => by omega))
          (fun hx => hx.elim hhW (fun h => by omega)) hO hh hfuel)))

end SpinelSem
