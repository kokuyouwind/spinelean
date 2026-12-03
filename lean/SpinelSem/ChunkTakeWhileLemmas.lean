import SpinelSem.DropWhileLemmas

/-!
# 段階69: `chunk`・`chunk_while`・`slice_when` の Enumerator の `take_while`

docs/decisions/2026-12-03-chunk-take-while.md。Enumerator の `take_while`（段階66 の `enumr_take_while_stopsW`）は、ブロックの値が
truthy でない値が来たら `break` で `%each_pack` を抜ける。`chunk` などの Enumerator の `%each_pack` は、組の配列の `%chunk_y` を経て
`%chunk_p` の中の `each` から区切りを渡すので、`break` がその3段を素通りして抜けることを示す。

- `ChunkStopsW`: 段階66 の `PackStopsW` に、呼び出す状態の前提 `P` を足したもの（`P` が常に成り立つなら `PackStopsW`）
- `chunkStopsW_fwd`: 受け取った値をそのまま `yield` するブロックをつけて呼び出しを重ねても、途中で止まりうる形は保たれる
  （`break` の行き先はもっと外の呼び出しなので、間の `callBlockO` は素通りする）
- `arr_chunk_p_stopsF`・`arr_chunk_y_stopsF`・`enumr_chunk_pack_stopsF`: `chunk` の `%chunk_p`・`%chunk_y`・`%each_pack`
- `enumr_take_while_sel`: **Enumerator の `take_while` の、ブロックの値が渡す値ごとに決まる場合**（`rs.takeWhile sel`）
- `enumr_chunk_take_while`: **`chunk` の Enumerator の `take_while`**
-/

namespace SpinelSem

set_option linter.unusedSimpArgs false

/-! ## 呼び出す状態の前提つきの、途中で止まりうる形 -/

/-- `PackStopsW` に、呼び出す状態の前提 `P` を足したもの。 -/
def ChunkStopsW (W : Nat → Prop) (run : Blk → St → Outcome Value) (P : St → Prop) (h : Heap) (n : Nat)
    (R : Nat → Heap → Value → Prop) : Prop :=
  ∀ (y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop), P st → HeapUpd W h st.heap →
    (∀ i s (e : Env), J i s → J i { s with env := e }) →
    (∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t }) → J 0 st →
    (∀ i (_ : i < n) s v, J i s → HeapUpd W h s.heap → R i s.heap v →
      (∃ v' s', y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', y [v] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ Q (.brkOut d w) s')) →
    ∃ r s', run y st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J n s') ∨ (∃ e, r = .error e ∧ Q e s'))

theorem packStopsW_of_chunkStopsW {W : Nat → Prop} {run : Blk → St → Outcome Value} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop} (hc : ChunkStopsW W run (fun _ => True) h n R) : PackStopsW W run h n R :=
  fun y st J Q => hc y st J Q trivial

/-- 渡す値についての性質 `R'` が `R` より強ければ、`R'` の `PackStopsW` から `R` の `PackStopsW` が従う。 -/
theorem PackStopsW.mono_R {W : Nat → Prop} {run : Blk → St → Outcome Value} {h : Heap} {n : Nat}
    {R R' : Nat → Heap → Value → Prop} (hRR : ∀ i H v, R' i H v → R i H v) (hw : PackStopsW W run h n R') :
    PackStopsW W run h n R := by
  intro y st J Q hst hJe hJh hJ0 hy
  exact hw y st J Q hst hJe hJh hJ0 (fun i hi s v hJ hs hR => hy i hi s v hJ hs (hRR i s.heap v hR))

/-- **受け渡しの段（途中で止まりうる形）**: `chunkYieldsW_fwd` の `PackStopsW` 版。外のブロックの `break` の行き先は、受け渡しの
呼び出しより外（`frames` の長さが呼び出しの時点より小さい）なので、受け渡しの呼び出し（`callBlockO`）は止まったまま素通りする。 -/
theorem chunkStopsW_fwd {W : Nat → Prop} {inner : Blk → St → Outcome Value} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop}
    {ls : List String} (hrs : ∀ (E : Env) (v : Value), List.lookup "%x" E = none → (∀ z ∈ ls, List.lookup z E = none) →
      restoreVars E ls (E.set "%x" v) = E)
    (hin : PackStopsW W inner h n R) (call : Callee) (c0 : Ctx) :
    ChunkStopsW W (fun Y s => callBlockO (inner (yieldBlkO [enumX] ls (denote call (.yield [.var enumX]) { c0 with blk := some Y }))) s)
      (fun s => List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "%x" s.env = none ∧
        ∀ z ∈ ls, List.lookup z s.env = none) h n R := by
  intro Y st J Q ⟨hm, hx, hls⟩ hst hJe hJh hJ0 hY
  let E0 := st.env
  let J' : Nat → St → Prop := fun i s => ∃ F, s.frames = E0 :: F ∧ J i { s with frames := F }
  let Q' : Error → St → Prop := fun e s => ∃ d w, e = .brkOut d w ∧ d < st.frames.length ∧ Q e s
  obtain ⟨r, s', hrun, hcase⟩ := hin
    (yieldBlkO [enumX] ls (denote call (.yield [.var enumX]) { c0 with blk := some Y }))
    { st with frames := E0 :: st.frames } J' Q' hst
    (fun i s e ⟨F, hF, hJ⟩ => ⟨F, hF, hJe _ _ e hJ⟩)
    (fun i s t ⟨F, hF, hJ⟩ => ⟨F, hF, hJh _ _ t hJ⟩)
    ⟨st.frames, rfl, by simpa using hJ0⟩ (by
      intro i hi s v ⟨F, hF, hJs⟩ hext hR
      have hm1 : List.lookup blockMarker (E0.set "%x" v) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hJ1 : J i { env := E0.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ hJs
      rcases hY i hi _ v hJ1 hext hR with ⟨v', s2, hY2, he2, ht2, hJ2⟩ | ⟨d, w, s2, hY2, hd, hQ⟩
      · left
        refine ⟨v', { s2 with env := s.env, frames := E0 :: s2.frames }, ?_, rfl, ht2, s2.frames, rfl, ?_⟩
        · rw [yieldBlkO_cons hF]
          simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, Env.lookup_set_self,
            yieldM, yieldO, hm1, hY2]
          simp at he2
          rw [he2, hrs _ _ hx hls]
        · simpa using hJe _ _ s.env hJ2
      · right
        refine ⟨d, w, s2, ?_, by simp; omega, d, w, rfl, hd, hQ⟩
        rw [yieldBlkO_cons hF]
        simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, Env.lookup_set_self,
          yieldM, yieldO, hm1, hY2])
  rcases hcase with ⟨v', rfl, he', hh', F, hF, hJn⟩ | ⟨e, rfl, d, w, rfl, hd, hQ⟩
  · exact ⟨_, _, callBlockO_ok hrun hF, .inl ⟨_, rfl, rfl, hh', by simpa using hJe _ _ E0 hJn⟩⟩
  · refine ⟨_, s', ?_, .inr ⟨_, rfl, hQ⟩⟩
    simp only [callBlockO]
    erw [hrun]
    simp [Nat.ne_of_lt hd]


/-! ## `chunk` の `%chunk_p`・`%chunk_y`・`%each_pack`（途中で止まりうる形） -/

/-- `arr_chunk_p_yieldsF` の、外のブロックが `break` で抜けてよい形。 -/
theorem arr_chunk_p_stopsF {W : Nat → Prop} {ms : Methods} {k b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value}
    (hms : NoDef ms "Array#%chunk_p&") (hbW : ¬ W b)
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v) :
    PackStopsW W (fun y s => table ms (k + 2) (blockName (methodKey "Array" chunkPName)) [.ref "Array" b, .ref "Proc" p]
      { c with blk := some y } s) h (chunkRuns (ks.zip ys)).length (runRF h.length (chunkRuns (ks.zip ys))) := by
  intro y st J Q hst hJe hJh hJ0 hy
  obtain ⟨h1, h2, h3⟩ := hms
  dsimp only
  rw [table_succ]
  simp only [blockName, methodKey, chunkPName, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrChunkP, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumChunkPE, enumSeqs, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumProcCallE, symIsE, enumPushE]
  generalize hB : Expr.seq _ _ = B
  have key : ∃ r S, denote (table ms (k+1)) B { c with blk := some y }
      { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Array" b), (cmpA, Value.ref "Proc" p)],
        out := st.out, heap := st.heap, frames := st.frames } = (r, S) ∧
      ((r = .ok .nil ∧ HeapUpd W h S.heap ∧ J (chunkRuns (ks.zip ys)).length S) ∨ (∃ d w, r = .error (.brkOut d w) ∧ Q (.brkOut d w) S)) := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumS, enumW,
      denoteArgs_nil, blockMarker]
    rw [sendBlock_array]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let kxs := ks.zip ys
    let I : Nat → St → Prop := fun i s => arrGet s.heap b = some ys ∧
      List.lookup selfKey s.env = some (.ref "Array" b) ∧ List.lookup cmpA s.env = some (.ref "Proc" p) ∧
      List.lookup blockMarker s.env = some (.bool true) ∧
      List.lookup enumX s.env = none ∧ List.lookup enumY s.env = none ∧ List.lookup cmpVar s.env = none ∧
      ∃ H0 t, s.heap = H0 ++ t ∧ HeapUpd W h H0 ∧ J (chunkAcc (kxs.take i)).2.length { s with heap := H0 } ∧
        ChunkCur (chunkAcc (kxs.take i)).1 H0.length s
    have hstep : ∀ i (hi : i < ys.length) s, I i s →
        (∃ v s', BK.run [ys[i]] { c with blk := some y } s = (.ok v, s') ∧ I (i + 1) s') ∨
        (∃ e s', BK.run [ys[i]] { c with blk := some y } s = (.error e, s') ∧ (∃ d w, e = .brkOut d w) ∧ Q e s') := by
      intro i hi s ⟨hb, hself, ha', hm, hx, hyv, hcv, H0, t, hH, hH0, hJs, hcur⟩
      subst hBK
      have hm1 : List.lookup blockMarker (s.env.set enumX ys[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hil : i < ks.length := by omega
      have hκ : PlainKey ks[i] := hplain _ (List.getElem_mem hil)
      have hext : HeapUpd W h s.heap := by rw [hH]; exact hH0.trans (HeapUpd.append _ _ _)
      have hdisp : dispatch (table ms (k + 1)) (s.env.lookup "%a") "call" [ys[i]] { mode := c.mode, fuel := c.fuel, blk := some y }
          { env := s.env.set "%x" ys[i], out := s.out, heap := s.heap, frames := s.frames } =
          (.ok ks[i], { env := s.env.set "%x" ys[i], out := s.out, heap := s.heap, frames := s.frames }) := by
        simp only [cmpA] at ha'
        rw [Env.lookup_of_lookup ha', dispatch_proc]
        exact hkey i hi k _ _ rfl hext
      simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
        Env.lookup_set_self, var, hdisp, plainKey_sym hκ, plainKey_nil hκ]
      simp only [enumX, enumY, cmpVar] at hx hyv hcv
      have hki : kxs[i]'(by simp [kxs, hlen]; omega) = (ks[i], ys[i]) := by simp [kxs]
      have hsucc := chunkAcc_take_succ kxs i (by simp [kxs, hlen]; omega)
      rw [hki] at hsucc
      generalize hcs : chunkAcc (kxs.take i) = cs at hJs hcur hsucc
      obtain ⟨cur, acc⟩ := cs
      cases cur with
      | none =>
        left
        have hs0 : s.env.lookup "%s" = .nil := Env.lookup_of_lookup hcur
        simp [hs0, arrLit, allocO, isAVH_nil_nil]
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
        simp only [chunkStep] at hsucc
        have hL : H0.length ≤ s.heap.length := by rw [hH]; simp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, H0, t ++ [.arr [ys[i]]], by simp [hH], hH0, ?_, ?_⟩
        · exact arrGet_append_list hb _
        all_goals try simp only [lookup_restore_xyc hx hyv hcv]
        · simp [lookup_set_ne, selfKey] at hself ⊢; exact hself
        · simp [lookup_set_ne, cmpA] at ha' ⊢; exact ha'
        · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
        · simp [enumX]
        · simp [enumY]
        · simp [cmpVar]
        · rw [hsucc]; exact hJe _ _ _ hJs
        · rw [hsucc]
          simp only [ChunkCur, lookup_restore_xyc hx hyv hcv]
          refine ⟨hκ, by simp [lookup_set_ne, lookup_set_self, enumW], s.heap.length, by simp [lookup_set_ne, lookup_set_self, enumS], hL, ?_⟩
          simp [arrGet]
      | some wr =>
        obtain ⟨wk, run⟩ := wr
        obtain ⟨hwk, hw, q, hsq, hq, hqa⟩ := hcur
        have hs0 : s.env.lookup "%s" = .ref "Array" q := Env.lookup_of_lookup hsq
        have hw0 : s.env.lookup "%w" = wk := Env.lookup_of_lookup hw
        have hbl : b < h.length := arrGet_lt ha
        have hH0l : h.length ≤ H0.length := hH0.1
        have hbq : b ≠ q := by omega
        have hql : q < s.heap.length := arrGet_lt hqa
        simp [hs0, hw0, arrLit, allocO, isAVH_arr_nil, plainKey_eq hκ hwk]
        simp only [chunkStep] at hsucc
        by_cases hk : wk = ks[i]
        · left
          subst hk
          simp only [ite_true] at hsucc
          have hpush : ∀ E : Env, arraySendO c.mode q "<<" [ys[i]] { env := E, out := s.out, heap := s.heap, frames := s.frames } =
              (.ok (.ref "Array" q), { env := E, out := s.out, heap := s.heap.set q (.arr (run ++ [ys[i]])), frames := s.frames }) := by
            intro E; simp [arraySendO, hqa, St.setHeap]
          simp [Env.lookup_set_of_ne, Env.lookup_set_self, hs0, dispatch_array, hpush]
          refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
          obtain ⟨t', ht'⟩ := set_append_ext (t := t) hq (.arr (run ++ [ys[i]]))
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, H0, t', by rw [hH, ht'], hH0, ?_, ?_⟩
          · simp only; rw [arrGet_set_ne hbq.symm]; exact hb
          all_goals try simp only [lookup_restore_xyc hx hyv hcv]
          · simp [lookup_set_ne, selfKey] at hself ⊢; exact hself
          · simp [lookup_set_ne, cmpA] at ha' ⊢; exact ha'
          · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
          · simp [enumX]
          · simp [enumY]
          · simp [cmpVar]
          · rw [hsucc]; exact hJe _ _ _ hJs
          · rw [hsucc]
            simp only [ChunkCur, lookup_restore_xyc hx hyv hcv]
            refine ⟨hwk, by simpa [lookup_set_ne, enumW] using hw, q, by simpa [lookup_set_ne, enumS] using hsq, hq, ?_⟩
            exact arrGet_set_self hql _
        · simp only [hk, ite_false] at hsucc
          have hdk : decide (wk = ks[i]) = false := by simp [hk]
          simp [hk, hdk, Env.lookup_set_of_ne, Env.lookup_set_self, hs0, hw0, isAVH_arr_nil, arrLit, allocO]
          have hm2 : List.lookup blockMarker ((s.env.set "%x" ys[i]).set "%y" ks[i]) = some (.bool true) := by
            simpa [lookup_set_ne, blockMarker] using hm
          obtain ⟨rest, hrest⟩ := chunkAcc_take_prefix kxs (i + 1)
          rw [hsucc] at hrest
          have hlt : acc.length < (chunkRuns kxs).length := by rw [hrest]; simp
          have hget : (chunkRuns kxs)[acc.length] = (wk, run) := by
            simp only [hrest, List.append_assoc, List.singleton_append]; simp
          have hJ2 : J acc.length (St.mk ((s.env.set "%x" ys[i]).set "%y" ks[i]) s.out
              (s.heap ++ [.arr [wk, .ref "Array" q]]) s.frames) := by
            have := hJh _ _ (t ++ [.arr [wk, .ref "Array" q]]) hJs
            have := hJe _ _ ((s.env.set "%x" ys[i]).set "%y" ks[i]) this
            simpa [hH] using this
          have hR : runRF h.length (chunkRuns kxs) acc.length (s.heap ++ [.arr [wk, .ref "Array" q]]) (.ref "Array" s.heap.length) :=
            ⟨hlt, s.heap.length, q, rfl, hext.1, by omega, by simp [hget], by rw [hget]; exact arrGet_append_list hqa _⟩
          rcases hy acc.length hlt _ _ hJ2 (hext.trans (HeapUpd.append _ _ _)) hR with
            ⟨v3, s3, hy3, he3, hu3, hJ3⟩ | ⟨d3, w3, s3, hy3, -, hQ3⟩
          rotate_left
          · right
            simp only [yieldM, yieldO, hm2, hy3]
            simp [bindO]
            exact ⟨_, _, ⟨rfl, rfl⟩, ⟨d3, w3, rfl⟩, hQ3⟩
          left
          simp only [yieldM, yieldO, hm2, hy3]
          simp [bindO, he3, Env.lookup_set_of_ne, Env.lookup_set_self]
          refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, s3.heap, [.arr [ys[i]]], rfl,
            (hext.trans (HeapUpd.append _ _ _)).trans hu3, ?_, ?_⟩
          · simp only; exact arrGet_append_list (hu3.arrGet hbW (arrGet_append_list hb _)) _
          all_goals try simp only [lookup_restore_xyc hx hyv hcv, he3]
          · simp [lookup_set_ne, selfKey] at hself ⊢; exact hself
          · simp [lookup_set_ne, cmpA] at ha' ⊢; exact ha'
          · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
          · simp [enumX]
          · simp [enumY]
          · simp [cmpVar]
          · rw [hsucc]; simpa using hJe _ _ _ hJ3
          · rw [hsucc]
            simp only [ChunkCur, lookup_restore_xyc hx hyv hcv, he3]
            refine ⟨hκ, by simp [lookup_set_ne, lookup_set_self, enumW], s3.heap.length,
              by simp [lookup_set_ne, lookup_set_self, enumS], Nat.le_refl _, ?_⟩
            simp [arrGet]
    have h0 : I 0 { env := [("%w", Value.nil), ("%s", Value.nil), ("%block", Value.bool true), ("self", Value.ref "Array" b),
        ("%a", Value.ref "Proc" p)], out := st.out, heap := st.heap, frames := st.frames } := by
      refine ⟨hst.arrGet hbW ha, rfl, rfl, rfl, rfl, rfl, rfl, st.heap, [], by simp,
        hst, ?_, rfl⟩
      simpa [chunkAcc] using hJe _ _ _ hJ0
    rcases each_arr_stops (mode := c.mode) I (fun e s => (∃ d w, e = .brkOut d w) ∧ Q e s) (fun i s hI => hI.1) hstep hfuel h0
      with ⟨s', hloop, hI⟩ | ⟨e, s', hloop, ⟨d, w, rfl⟩, hQ⟩
    rotate_left
    · simp only [Block.run] at hloop ⊢
      rw [hloop]
      simp [bindO, brkResult]
      exact ⟨_, _, ⟨rfl, rfl⟩, .inr ⟨d, w, rfl, hQ⟩⟩
    simp only [Block.run] at hloop ⊢
    rw [hloop]
    simp only [bindO]
    obtain ⟨hb, hself, ha', hm, hx, hyv, hcv, H0, t, hH, hH0, hJs, hcur⟩ := hI
    have htk : kxs.take ys.length = kxs := List.take_of_length_le (by simp [kxs, hlen])
    rw [htk] at hJs hcur
    generalize hcs : chunkAcc kxs = cs at hJs hcur
    have hruns : chunkRuns kxs = cs.2 ++ cs.1.toList := by simp [chunkRuns, hcs]
    obtain ⟨cur, acc⟩ := cs
    have hext : HeapUpd W h s'.heap := by rw [hH]; exact hH0.trans (HeapUpd.append _ _ _)
    cases cur with
    | none =>
      have hs0 : List.lookup "%s" s'.env = some .nil := hcur
      simp [hs0, isAVH_nil_nil, bindO]
      refine ⟨_, _, ⟨rfl, rfl⟩, .inl ⟨rfl, hext, ?_⟩⟩
      have := hJh _ _ t hJs
      show J (chunkRuns kxs).length s'
      rw [hruns]
      simpa [← hH] using this
    | some wr =>
      obtain ⟨wk, run⟩ := wr
      obtain ⟨hwk, hw, q, hsq, hq, hqa⟩ := hcur
      simp only [enumS, enumW] at hsq hw
      simp [hsq, hw, isAVH_arr_nil, bindO, denoteArgs_cons, denoteArgs_nil, denote, rubym, var, arrLit, allocO]
      have hs0 : s'.env.lookup "%s" = .ref "Array" q := Env.lookup_of_lookup hsq
      have hw0 : s'.env.lookup "%w" = wk := Env.lookup_of_lookup hw
      rw [hs0, hw0]
      have hruns' : chunkRuns kxs = acc ++ [(wk, run)] := by simpa using hruns
      have hlt : acc.length < (chunkRuns kxs).length := by rw [hruns']; simp
      have hget : (chunkRuns kxs)[acc.length] = (wk, run) := by simp only [hruns']; simp
      have hJ2 : J acc.length (St.mk s'.env s'.out (s'.heap ++ [.arr [wk, .ref "Array" q]]) s'.frames) := by
        have := hJh _ _ (t ++ [.arr [wk, .ref "Array" q]]) hJs
        simpa [hH] using this
      have hR : runRF h.length (chunkRuns kxs) acc.length (s'.heap ++ [.arr [wk, .ref "Array" q]]) (.ref "Array" s'.heap.length) :=
        ⟨hlt, s'.heap.length, q, rfl, hext.1, by have := hH0.1; omega, by simp [hget], by rw [hget]; exact arrGet_append_list hqa _⟩
      rcases hy acc.length hlt _ _ hJ2 (hext.trans (HeapUpd.append _ _ _)) hR with
        ⟨v3, s3, hy3, he3, hu3, hJ3⟩ | ⟨d3, w3, s3, hy3, -, hQ3⟩
      rotate_left
      · simp only [Functor.map, RubyM.bind, yieldM, yieldO, hm, hy3, bindO, Function.comp, RubyM.pure]
        exact ⟨_, _, rfl, .inr ⟨d3, w3, rfl, hQ3⟩⟩
      simp only [Functor.map, RubyM.bind, yieldM, yieldO, hm, hy3, bindO, Function.comp, RubyM.pure]
      refine ⟨_, _, rfl, .inl ⟨rfl, (hext.trans (HeapUpd.append _ _ _)).trans hu3, ?_⟩⟩
      show J (chunkRuns kxs).length s3
      rw [hruns']; simpa using hJ3
  obtain ⟨r, S, hS, hcase⟩ := key
  rw [hS]
  rcases hcase with ⟨rfl, hSh, hSJ⟩ | ⟨d, w, rfl, hQ⟩
  · exact ⟨_, _, rfl, .inl ⟨⟨_, rfl⟩, rfl, hSh, by simpa using hJe _ _ st.env hSJ⟩⟩
  · exact ⟨_, _, rfl, .inr ⟨_, rfl, hQ⟩⟩




/-- 組の配列 `[xs, pr]` の `%chunk_y`（途中で止まりうる形）。 -/
theorem arr_chunk_y_stopsF {W : Nat → Prop} {ms : Methods} {k w b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value}
    (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&") (hwW : ¬ W w) (hbW : ¬ W b)
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v) :
    PackStopsW W (fun y s => table ms (k + 3) (blockName (methodKey "Array" chunkYName)) [.ref "Array" w]
      { c with blk := some y } s) h (chunkRuns (ks.zip ys)).length (runRF h.length (chunkRuns (ks.zip ys))) := by
  intro Y st J Q hst hJe hJh hJ0 hY
  obtain ⟨h1, h2, h3⟩ := hms1
  dsimp only
  rw [table_succ]
  simp only [blockName, methodKey, chunkYName, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrChunkY, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumMethod, withHomeO, catchRetO, enumChunkFwdE, Expr.hasProcRet, Expr.hasProcRetList]
  have hw' : arrGet st.heap w = some [.ref "Array" b, .ref "Proc" p] := hst.arrGet hwW hw
  simp [denote, rubym, selfVal, evalSelf, liftE, List.lookup, Env.lookup, selfKey, denoteArgs_cons, denoteArgs_nil,
    dispatch_array, arraySendO, hw', arrIndex, blockMarker, normIndex]
  rw [sendBlock_array_enum _ _ (by decide)]
  have hin := arr_chunk_p_stopsF (k := k) hms2 hbW ha hlen hfuel hkey hplain
  have hfw := chunkStopsW_fwd (ls := [enumX]) (fun E v hx _ => restore_x_set hx v) hin (table ms (k + 2))
    { c with blk := some Y }
  obtain ⟨r, s', hr, hcase⟩ := hfw Y (St.mk [("%block", .bool true), ("self", .ref "Array" w)] st.out
    st.heap st.frames) J (fun e s => (∃ d w, e = .brkOut d w) ∧ Q e s) ⟨rfl, rfl, by simp [enumX]⟩ hst hJe hJh (by simpa using hJe _ _ _ hJ0)
    (fun i hi s v hJ hu hR => (hY i hi s v hJ hu hR).imp id
      (fun ⟨d, w, s', h1, h2, h3⟩ => ⟨d, w, s', h1, h2, ⟨d, w, rfl⟩, h3⟩))
  dsimp only [blockM] at hr ⊢
  simp only [denote] at hr
  rw [hr]
  rcases hcase with ⟨v', rfl, he', hh', hJn⟩ | ⟨e, rfl, ⟨d, w, rfl⟩, hQ⟩
  · exact ⟨_, _, rfl, .inl ⟨⟨_, rfl⟩, rfl, hh', by simpa using hJe _ _ st.env hJn⟩⟩
  · exact ⟨_, _, rfl, .inr ⟨_, rfl, hQ⟩⟩

/-- **`chunk` の Enumerator の `%each_pack`**（Enumerable の本体が呼ぶ `each`。書き換えてよい番地つき）: 番地 `a` の Enumerator が
組の配列 `[xs, pr]`（番地 `w`）の `%chunk_y` を覚えていれば、`xs` の区切りを順にブロックに渡す。 -/
theorem enumr_chunk_pack_stopsF {W : Nat → Prop} {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys ks : List Value}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (haW : ¬ W a) (hwW : ¬ W w) (hbW : ¬ W b)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v) :
    PackStopsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) h (chunkRuns (ks.zip ys)).length (runRF h.length (chunkRuns (ks.zip ys))) := by
  intro Y st J Q hst hJe hJh hJ0 hY
  obtain ⟨h1, h2, h3⟩ := hms0
  dsimp only
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_pack]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, enumrEachE, Methods.find?]
  have hpr : (Expr.blockGiven.ite
                    ((Expr.ivar enumrMeth).caseWhen (List.map (fun k => [CasePat.sym k.fst]) enumrKinds)
                      (List.map (enumrCallE true) enumrKinds ++ [outOfModelE "Enumerator of this method"]))
                    Expr.self).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  have hf' : fieldsGet st.heap a = some fs := hst.fieldsGet haW hf
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf', hmeth]
  have hcs : caseSelect c.mode (Value.sym "%chunk_y") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 19 := by
    cases c.mode <;> rfl
  simp only [caseM, hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE true)) _ 19 (by decide)]
  simp [enumrKinds, enumrCallE, enumrValueKinds, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf', hrecv,
    denoteArgs_nil, List.lookup]
  rw [sendBlock_array_enum _ _ (by decide)]
  have hin := arr_chunk_y_stopsF (k := k) (c := c) hms1 hms2 hwW hbW hw ha hlen hfuel hkey hplain
  have hfw := chunkStopsW_fwd (ls := [enumX, enumY]) (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v)
    hin (table ms (k + 3)) { c with blk := some Y }
  obtain ⟨r, s', hr, hcase⟩ := hfw Y (St.mk [("%block", .bool true), ("self", .ref "Enumerator" a)] st.out
    st.heap st.frames) J (fun e s => (∃ d w, e = .brkOut d w) ∧ Q e s) ⟨rfl, rfl, by simp [enumX, enumY]⟩ hst hJe hJh (by simpa using hJe _ _ _ hJ0)
    (fun i hi s v hJ hu hR => (hY i hi s v hJ hu hR).imp id
      (fun ⟨d, w, s', h1, h2, h3⟩ => ⟨d, w, s', h1, h2, ⟨d, w, rfl⟩, h3⟩))
  dsimp only [blockM] at hr ⊢
  simp only [denote] at hr
  dsimp only [chunkYName] at hr
  rw [hr]
  rcases hcase with ⟨v', rfl, he', hh', hJn⟩ | ⟨e, rfl, ⟨d, w, rfl⟩, hQ⟩
  · exact ⟨_, _, rfl, .inl ⟨⟨_, rfl⟩, rfl, hh', by simpa using hJe _ _ st.env hJn⟩⟩
  · exact ⟨_, _, rfl, .inr ⟨_, rfl, hQ⟩⟩


/-- `chunk` の Enumerator の `%each_pack`（途中で止まりうる形）は、`take_while` の結果の配列（番地 `h.length`）を書き換えてよい形で、
新しい番地（`h.length + 1` 以降）に作った `[キー, 区切りの配列]` を順に渡す。 -/
theorem enumr_chunk_packS {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v) :
    PackStopsW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (h ++ [.arr []]) (chunkRuns (ks.zip ys)).length
      (runRF (h.length + 1) (chunkRuns (ks.zip ys))) := by
  have hal : a < h.length := fieldsGet_lt hf
  have hwl : w < h.length := arrGet_lt hw
  have hbl : b < h.length := arrGet_lt ha
  have := enumr_chunk_pack_stopsF (W := (· = h.length)) (k := k) (c := c) hms0 hms1 hms2
    (by omega) (by omega) (by omega) (fieldsGet_append_list hf [HeapObj.arr []]) hrecv hmeth (arrGet_append_list hw _)
    (arrGet_append_list ha _) hlen hfuel
    (fun i hi k' c' s hm hu => hkey i hi k' c' s hm (heapUpd_alloc_mono hu)) hplain
  simpa using this

/-! ## Enumerator の `take_while` の、ブロックの値が渡す値ごとに決まる場合 -/

theorem takeWhile_eq_take_of {α : Type} {p : α → Bool} {xs : List α} {i : Nat} (hi : i ≤ xs.length)
    (ha : (xs.take i).all p = true) (hn : ∀ h : i < xs.length, p xs[i] = false) : xs.takeWhile p = xs.take i := by
  rw [← take_takeWhile_length p xs, takeWhile_length_of_take hi ha hn]

/-- **Enumerator の `take_while` の、ブロックの値が渡す値ごとに決まる場合**: `%each_pack` が `rs` の各要素を表す値を順に渡し
（`R i`）、途中で `break` で抜けてよく（`PackStopsW`）、ブロックの値の真偽が `sel rs[i]` なら、結果の配列の中身は
`rs.takeWhile sel` を表す（`P`）。`P` の条件は `enumr_drop_while_sel` と同じ。ブロックは状態の不変条件 `I` を保ち、ヒープの末尾に
足すだけで、`frames` の長さを変えないものとする。 -/
theorem enumr_take_while_sel {α : Type} {ms : Methods} {k a : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (rs : List α) (sel : α → Bool) (P : Heap → List Value → List α → Prop)
    (hms : NoDef ms "Enumerator#take_while&")
    (hpack : PackStopsW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (h ++ [.arr []]) rs.length R)
    (hPa : ∀ H vs l (t : Heap), P H vs l → P (H ++ t) vs l)
    (hPq : ∀ H vs l (o : HeapObj), P H vs l → P (H.set h.length o) vs l)
    (hP0 : ∀ H, P H [] [])
    (hPs : ∀ i (hi : i < rs.length) H vs l v, P H vs l → R i H v → P H (vs ++ [v]) (l ++ [rs[i]]))
    (Y : Blk) (st : St) (I : St → Prop) (hst : st.heap = h)
    (hIe : ∀ s (e : Env), I s → I { s with env := e })
    (hIh : ∀ s (t : Heap), I s → I { s with heap := s.heap ++ t })
    (hIq : ∀ s (o : HeapObj), I s → I { s with heap := s.heap.set h.length o })
    (hI0 : I st)
    (hY : ∀ i (hi : i < rs.length) s v, I s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → R i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.frames.length = s.frames.length ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        I s' ∧ v'.truthy = sel rs[i]) :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#take_while") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ I s' ∧ arrGet s'.heap h.length = some vs ∧ P s'.heap vs (rs.takeWhile sel) ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap := by
  obtain ⟨vs, s', hrun, he, hva, hu, hcase⟩ := enumr_take_while_stopsW hms hpack Y st
    (fun i vs s => I s ∧ (rs.take i).all sel = true ∧ P s.heap vs (rs.take i))
    (fun vs s => I s ∧ P s.heap vs (rs.takeWhile sel)) hst
    (fun _ _ _ e ⟨hi, hd, hp⟩ => ⟨hIe _ e hi, hd, hp⟩)
    (fun _ _ _ t ⟨hi, hd, hp⟩ => ⟨hIh _ t hi, hd, hPa _ _ _ t hp⟩)
    (fun _ _ _ o ⟨hi, hd, hp⟩ => ⟨hIq _ o hi, hd, hPq _ _ _ o hp⟩)
    (fun _ _ e ⟨hi, hp⟩ => ⟨hIe _ e hi, hp⟩)
    ⟨hI0, by simp, by simpa using hP0 st.heap⟩
    (by
      intro i hi vs s v ⟨hIs, hall, hp⟩ hus hlt hv
      obtain ⟨v', s', hy, he, hf, ⟨t, ht⟩, hI', hg⟩ := hY i hi s v hIs hus hlt hv
      refine ⟨v', s', hy, he, hf, ⟨t, ht⟩, ?_⟩
      by_cases hvt : v'.truthy = true
      · simp only [hvt, ite_true]
        rw [hvt] at hg
        refine ⟨hI', take_all_succ hi hall hg.symm, ?_⟩
        rw [ht, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
        exact hPa _ _ _ t (hPs i hi _ _ _ v hp hv)
      · simp only [hvt, Bool.false_eq_true, ite_false]
        have hsel : sel rs[i] = false := by rw [← hg]; simpa using hvt
        refine ⟨hI', ?_⟩
        rw [takeWhile_eq_take_of (Nat.le_of_lt hi) hall (fun _ => hsel), ht]
        exact hPa _ _ _ t hp)
  have hfin : I s' ∧ P s'.heap vs (rs.takeWhile sel) := by
    rcases hcase with ⟨hI, hall, hp⟩ | hS
    · refine ⟨hI, ?_⟩
      rw [takeWhile_eq_take_of (Nat.le_refl _) hall (fun h => absurd h (Nat.lt_irrefl _))]
      exact hp
    · exact hS
  exact ⟨vs, s', hrun, he, hfin.1, hva, hfin.2, hu⟩

/-- **`chunk` の Enumerator の `take_while`**: 区切り `[キー, 要素の配列]` を順にブロックに渡し、ブロックの値の真偽 `sel`
（区切りごとに決まる）が truthy なあいだの区切りを集め、truthy でない区切りが来たらそこで止めた新しい配列を返す
（`(chunkRuns (ks.zip ys)).takeWhile sel`）。中身の配列は呼び出しの中で新しく作ったもの。 -/
theorem enumr_chunk_take_while {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value} {sel : Value × List Value → Bool}
    (hms : NoDef ms "Enumerator#take_while&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v)
    (Y : Blk) (st : St) (I : St → Prop) (hst : st.heap = h)
    (hIe : ∀ s (e : Env), I s → I { s with env := e })
    (hIh : ∀ s (t : Heap), I s → I { s with heap := s.heap ++ t })
    (hIq : ∀ s (o : HeapObj), I s → I { s with heap := s.heap.set h.length o })
    (hI0 : I st)
    (hY : ∀ i (hi : i < (chunkRuns (ks.zip ys)).length) s v, I s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → runRF (h.length + 1) (chunkRuns (ks.zip ys)) i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.frames.length = s.frames.length ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        I s' ∧ v'.truthy = sel (chunkRuns (ks.zip ys))[i]) :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#take_while") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ I s' ∧ arrGet s'.heap h.length = some vs ∧
      RunsAtF (h.length + 1) s'.heap vs ((chunkRuns (ks.zip ys)).takeWhile sel) ∧ HeapUpd (fun j => h.length ≤ j) h s'.heap :=
  enumr_take_while_sel _ sel (RunsAtF (h.length + 1)) hms
    (enumr_chunk_packS (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hlen hfuel hkey hplain)
    (fun _ _ _ t hr => hr.append t) (fun _ _ _ o hr => hr.set_lt (by omega) o) (fun _ => by simp [RunsAtF])
    (fun _ _ _ _ _ _ hr hv => hr.snoc hv) Y st I hst hIe hIh hIq hI0 hY


/-! ## `chunk_while`・`slice_when` の `%chunk_while_p` など（途中で止まりうる形） -/

/-- `arr_slice_p_yieldsF_v` の、外のブロックが `break` で抜けてよい形。 -/
theorem arr_slice_p_stopsF_v (inv : Bool) {W : Nat → Prop} {ms : Methods} {k b p : Nat} {c : Ctx} {h : Heap} {ys : List Value}
    {g : Value → Value → Bool}
    (hms : NoDef ms (blockName (methodKey "Array" (slicePName inv)))) (hbW : ¬ W b)
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      ∃ v, table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok v, s) ∧ v.truthy = g a x) :
    PackStopsW W (fun y s => table ms (k + 2) (blockName (methodKey "Array" (slicePName inv))) [.ref "Array" b, .ref "Proc" p]
      { c with blk := some y } s) h (sliceRuns (sliceCut inv g) ys).length
      (sliceRF h.length (sliceRuns (sliceCut inv g) ys)) := by
  intro y st J Q hst hJe hJh hJ0 hy
  obtain ⟨h1, h2, h3⟩ := hms
  have hcp : (if inv = true then (Expr.var enumY).notOp else Expr.var enumY).hasProcRet = false := by cases inv <;> rfl
  dsimp only
  rw [table_succ]
  simp only [Methods.find?] at h1
  simp [invokeO, h1, h2, h3, slicePName_ne, builtinEnumTarget_arrSliceP, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumSliceWhenPE, enumSeqs, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumProcCallE, enumPushE, hcp]
  have hCrun := slice_cond_run_v inv
  generalize hC : (if inv = true then (Expr.var enumY).notOp else Expr.var enumY) = C at hCrun
  generalize hB : Expr.seq _ _ = B
  let runs := sliceRuns (sliceCut inv g) ys
  have key : ∃ r S, denote (table ms (k+1)) B { c with blk := some y }
      { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Array" b), (cmpA, Value.ref "Proc" p)],
        out := st.out, heap := st.heap, frames := st.frames } = (r, S) ∧
      ((r = .ok .nil ∧ HeapUpd W h S.heap ∧ J runs.length S) ∨ (∃ d w, r = .error (.brkOut d w) ∧ Q (.brkOut d w) S)) := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumS, enumW,
      denoteArgs_nil, blockMarker]
    rw [sendBlock_array]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let cut := sliceCut inv g
    let I : Nat → St → Prop := fun i s => arrGet s.heap b = some ys ∧
      List.lookup selfKey s.env = some (.ref "Array" b) ∧ List.lookup cmpA s.env = some (.ref "Proc" p) ∧
      List.lookup blockMarker s.env = some (.bool true) ∧
      List.lookup enumX s.env = none ∧ List.lookup enumY s.env = none ∧ List.lookup cmpVar s.env = none ∧
      ∃ H0 t, s.heap = H0 ++ t ∧ HeapUpd W h H0 ∧ J (sliceAcc cut (ys.take i)).2.length { s with heap := H0 } ∧
        SliceCur ys (sliceAcc cut (ys.take i)).1 H0.length s
    have hstep : ∀ i (hi : i < ys.length) s, I i s →
        (∃ v s', BK.run [ys[i]] { c with blk := some y } s = (.ok v, s') ∧ I (i + 1) s') ∨
        (∃ e s', BK.run [ys[i]] { c with blk := some y } s = (.error e, s') ∧ (∃ d w, e = .brkOut d w) ∧ Q e s') := by
      intro i hi s ⟨hb, hself, ha', hm, hx, hyv, hcv, H0, t, hH, hH0, hJs, hcur⟩
      subst hBK
      have hxi : ys[i] ∈ ys := List.getElem_mem hi
      have hext : HeapUpd W h s.heap := by rw [hH]; exact hH0.trans (HeapUpd.append _ _ _)
      simp only [enumX, enumY, cmpVar] at hx hyv hcv
      have hsucc := sliceAcc_take_succ cut ys i hi
      generalize hcs : sliceAcc cut (ys.take i) = cs at hJs hcur hsucc
      obtain ⟨cur, acc⟩ := cs
      cases cur with
      | none =>
        left
        have hs0 : s.env.lookup "%s" = .nil := Env.lookup_of_lookup hcur
        simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
          Env.lookup_set_self, var, Env.lookup_set_of_ne, hs0, arrLit, allocO, isAVH_nil_nil]
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
        simp only [sliceStep] at hsucc
        have hL : H0.length ≤ s.heap.length := by rw [hH]; simp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, H0, t ++ [.arr [ys[i]]], by simp [hH], hH0, ?_, ?_⟩
        · exact arrGet_append_list hb _
        all_goals try simp only [lookup_restore_xyc hx hyv hcv]
        · simp [lookup_set_ne, selfKey] at hself ⊢; exact hself
        · simp [lookup_set_ne, cmpA] at ha' ⊢; exact ha'
        · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
        · simp [enumX]
        · simp [enumY]
        · simp [cmpVar]
        · rw [hsucc]; exact hJe _ _ _ hJs
        · rw [hsucc]
          simp only [SliceCur, lookup_restore_xyc hx hyv hcv]
          refine ⟨hxi, by simp [lookup_set_ne, lookup_set_self, enumW], s.heap.length, by simp [lookup_set_ne, lookup_set_self, enumS], hL, ?_⟩
          simp [arrGet]
      | some wr =>
        obtain ⟨wk, run⟩ := wr
        obtain ⟨hwk, hw, q, hsq, hq, hqa⟩ := hcur
        have hs0 : s.env.lookup "%s" = .ref "Array" q := Env.lookup_of_lookup hsq
        have hw0 : s.env.lookup "%w" = wk := Env.lookup_of_lookup hw
        have hbl : b < h.length := arrGet_lt ha
        have hH0l : h.length ≤ H0.length := hH0.1
        have hbq : b ≠ q := by omega
        have hql : q < s.heap.length := arrGet_lt hqa
        obtain ⟨v, hv, hvt⟩ := hcall _ hwk _ hxi k { mode := c.mode, fuel := c.fuel, blk := some y }
          { env := s.env.set "%x" ys[i], out := s.out, heap := s.heap, frames := s.frames } rfl hext
        have hdisp : dispatch (table ms (k + 1)) (s.env.lookup "%a") "call" [wk, ys[i]] { mode := c.mode, fuel := c.fuel, blk := some y }
            { env := s.env.set "%x" ys[i], out := s.out, heap := s.heap, frames := s.frames } =
            (.ok v, { env := s.env.set "%x" ys[i], out := s.out, heap := s.heap, frames := s.frames }) := by
          simp only [cmpA] at ha'
          rw [Env.lookup_of_lookup ha', dispatch_proc]
          exact hv
        have hC2 := hCrun (table ms (k + 1)) { mode := c.mode, fuel := c.fuel, blk := some y }
          { env := (s.env.set "%x" ys[i]).set "%y" v, out := s.out, heap := s.heap, frames := s.frames }
          (v := v) (by simp [lookup_set_self, enumY])
        have hvt' : (if inv then Value.bool (!v.truthy) else v).truthy = cut wk ys[i] := by
          show _ = sliceCut inv g wk ys[i]
          rw [sliceCut, ← hvt]
          cases inv
          · rfl
          · generalize v.truthy = tv; cases tv <;> rfl
        generalize (if inv then Value.bool (!v.truthy) else v) = r at hC2 hvt'
        simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
          Env.lookup_set_self, var, Env.lookup_set_of_ne, hs0, hw0, isAVH_arr_nil, hdisp, hC2]
        simp only [sliceStep] at hsucc
        by_cases hk : cut wk ys[i] = true
        · simp only [hvt', hk, ↓reduceIte]
          simp only [hk, ite_true] at hsucc
          have hm2 : List.lookup blockMarker ((s.env.set "%x" ys[i]).set "%y" v) = some (.bool true) := by
            simpa [lookup_set_ne, blockMarker] using hm
          obtain ⟨rest, hrest⟩ := sliceAcc_take_prefix cut ys (i + 1)
          rw [hsucc] at hrest
          have hlt : acc.length < runs.length := by simp only [runs]; rw [hrest]; simp
          have hget : runs[acc.length] = run := by
            have : ∀ (L : List (List Value)) (hL : L = acc ++ [run] ++ rest) (h' : acc.length < L.length),
                L[acc.length] = run := by intro L hL h'; subst hL; simp
            exact this runs hrest hlt
          have hJ2 : J acc.length (St.mk ((s.env.set "%x" ys[i]).set "%y" v) s.out s.heap s.frames) := by
            have := hJh _ _ t hJs
            have := hJe _ _ ((s.env.set "%x" ys[i]).set "%y" v) this
            simpa [hH] using this
          have hR : sliceRF h.length runs acc.length s.heap (.ref "Array" q) := ⟨hlt, q, rfl, by omega, by rw [hget]; exact hqa⟩
          rcases hy acc.length hlt _ _ hJ2 hext hR with ⟨v3, s3, hy3, he3, hu3, hJ3⟩ | ⟨d3, w3, s3, hy3, -, hQ3⟩
          rotate_left
          · right
            simp only [yieldM, yieldO, hm2, hy3]
            simp [bindO]
            exact ⟨_, _, ⟨rfl, rfl⟩, ⟨d3, w3, rfl⟩, hQ3⟩
          left
          simp only [yieldM, yieldO, hm2, hy3]
          simp [bindO, he3, Env.lookup_set_of_ne, Env.lookup_set_self, arrLit, allocO]
          refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, s3.heap, [.arr [ys[i]]], rfl,
            hext.trans hu3, ?_, ?_⟩
          · simp only; exact arrGet_append_list (hu3.arrGet hbW hb) _
          all_goals try simp only [lookup_restore_xyc hx hyv hcv, he3]
          · simp [lookup_set_ne, selfKey] at hself ⊢; exact hself
          · simp [lookup_set_ne, cmpA] at ha' ⊢; exact ha'
          · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
          · simp [enumX]
          · simp [enumY]
          · simp [cmpVar]
          · rw [hsucc]; simpa using hJe _ _ _ hJ3
          · rw [hsucc]
            simp only [SliceCur, lookup_restore_xyc hx hyv hcv, he3]
            refine ⟨hxi, by simp [lookup_set_ne, lookup_set_self, enumW], s3.heap.length,
              by simp [lookup_set_ne, lookup_set_self, enumS], Nat.le_refl _, ?_⟩
            simp [arrGet]
        · left
          simp only [hvt', hk, ↓reduceIte]
          simp only [hk] at hsucc
          have hpush : ∀ E : Env, arraySendO c.mode q "<<" [ys[i]] { env := E, out := s.out, heap := s.heap, frames := s.frames } =
              (.ok (.ref "Array" q), { env := E, out := s.out, heap := s.heap.set q (.arr (run ++ [ys[i]])), frames := s.frames }) := by
            intro E; simp [arraySendO, hqa, St.setHeap]
          simp [Env.lookup_set_of_ne, Env.lookup_set_self, dispatch_array, hpush]
          refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
          obtain ⟨t', ht'⟩ := set_append_ext (t := t) hq (.arr (run ++ [ys[i]]))
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, H0, t', by rw [hH, ht'], hH0, ?_, ?_⟩
          · simp only; rw [arrGet_set_ne hbq.symm]; exact hb
          all_goals try simp only [lookup_restore_xyc hx hyv hcv]
          · simp [lookup_set_ne, selfKey] at hself ⊢; exact hself
          · simp [lookup_set_ne, cmpA] at ha' ⊢; exact ha'
          · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
          · simp [enumX]
          · simp [enumY]
          · simp [cmpVar]
          · rw [hsucc]; exact hJe _ _ _ hJs
          · rw [hsucc]
            simp only [SliceCur, lookup_restore_xyc hx hyv hcv]
            refine ⟨hxi, by simp [lookup_restore_xyc hx hyv hcv, lookup_set_ne, lookup_set_self, enumW], q,
              by simpa [lookup_restore_xyc hx hyv hcv, lookup_set_ne, enumS] using hsq, hq, ?_⟩
            exact arrGet_set_self hql _
    have h0 : I 0 { env := [("%s", Value.nil), ("%block", Value.bool true), ("self", Value.ref "Array" b),
        ("%a", Value.ref "Proc" p)], out := st.out, heap := st.heap, frames := st.frames } := by
      refine ⟨hst.arrGet hbW ha, rfl, rfl, rfl, rfl, rfl, rfl, st.heap, [], by simp,
        hst, ?_, rfl⟩
      simpa [sliceAcc] using hJe _ _ _ hJ0
    rcases each_arr_stops (mode := c.mode) I (fun e s => (∃ d w, e = .brkOut d w) ∧ Q e s) (fun i s hI => hI.1) hstep hfuel h0
      with ⟨s', hloop, hI⟩ | ⟨e, s', hloop, ⟨d, w, rfl⟩, hQ⟩
    rotate_left
    · simp only [Block.run] at hloop ⊢
      rw [hloop]
      simp [bindO, brkResult]
      exact ⟨_, _, ⟨rfl, rfl⟩, .inr ⟨d, w, rfl, hQ⟩⟩
    simp only [Block.run] at hloop ⊢
    rw [hloop]
    simp only [bindO]
    obtain ⟨hb, hself, ha', hm, hx, hyv, hcv, H0, t, hH, hH0, hJs, hcur⟩ := hI
    rw [List.take_of_length_le (Nat.le_refl _)] at hJs hcur
    generalize hcs : sliceAcc cut ys = cs at hJs hcur
    have hruns : runs = cs.2 ++ (cs.1.map Prod.snd).toList := by simp [runs, sliceRuns, ← hcs, cut]
    obtain ⟨cur, acc⟩ := cs
    have hext : HeapUpd W h s'.heap := by rw [hH]; exact hH0.trans (HeapUpd.append _ _ _)
    cases cur with
    | none =>
      have hs0 : List.lookup "%s" s'.env = some .nil := hcur
      simp [hs0, isAVH_nil_nil, bindO]
      refine ⟨_, _, ⟨rfl, rfl⟩, .inl ⟨rfl, hext, ?_⟩⟩
      have := hJh _ _ t hJs
      show J runs.length s'
      rw [hruns]
      simpa [← hH] using this
    | some wr =>
      obtain ⟨wk, run⟩ := wr
      obtain ⟨hwk, hw, q, hsq, hq, hqa⟩ := hcur
      simp only [enumS, enumW] at hsq hw
      simp [hsq, isAVH_arr_nil, bindO, denoteArgs_cons, denoteArgs_nil, denote, rubym, var]
      have hruns' : runs = acc ++ [run] := by simpa using hruns
      have hlt : acc.length < runs.length := by rw [hruns']; simp
      have hget : runs[acc.length] = run := by
        have : ∀ (L : List (List Value)) (hL : L = acc ++ [run]) (h' : acc.length < L.length),
            L[acc.length] = run := by intro L hL h'; subst hL; simp
        exact this runs hruns' hlt
      have hJ2 : J acc.length s' := by
        have := hJh _ _ t hJs
        rw [← hH] at this; exact this
      have hR : sliceRF h.length runs acc.length s'.heap (.ref "Array" q) :=
        ⟨hlt, q, rfl, by have := hH0.1; omega, by rw [hget]; exact hqa⟩
      have hs0 : s'.env.lookup "%s" = .ref "Array" q := Env.lookup_of_lookup hsq
      rw [hs0]
      rcases hy acc.length hlt _ _ hJ2 hext hR with ⟨v3, s3, hy3, he3, hu3, hJ3⟩ | ⟨d3, w3, s3, hy3, -, hQ3⟩
      rotate_left
      · simp only [Functor.map, RubyM.bind, yieldM, yieldO, hm, hy3, bindO, Function.comp, RubyM.pure]
        exact ⟨_, _, rfl, .inr ⟨d3, w3, rfl, hQ3⟩⟩
      simp only [Functor.map, RubyM.bind, yieldM, yieldO, hm, hy3, bindO, Function.comp, RubyM.pure]
      refine ⟨_, _, rfl, .inl ⟨rfl, hext.trans hu3, ?_⟩⟩
      show J runs.length s3
      rw [hruns']; simpa using hJ3
  obtain ⟨r, S, hS, hcase⟩ := key
  rw [hS]
  rcases hcase with ⟨rfl, hSh, hSJ⟩ | ⟨d, w, rfl, hQ⟩
  · exact ⟨_, _, rfl, .inl ⟨⟨_, rfl⟩, rfl, hSh, by simpa using hJe _ _ st.env hSJ⟩⟩
  · exact ⟨_, _, rfl, .inr ⟨_, rfl, hQ⟩⟩

/-- `arr_slice_y_yieldsF` の、外のブロックが `break` で抜けてよい形（段階69）。 -/
theorem arr_slice_y_stopsF_v (inv : Bool) {W : Nat → Prop} {ms : Methods} {k w b p : Nat} {c : Ctx} {h : Heap}
    {ys : List Value} {g : Value → Value → Bool}
    (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv)))) (hwW : ¬ W w) (hbW : ¬ W b)
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      ∃ v, table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok v, s) ∧ v.truthy = g a x) :
    PackStopsW W (fun y s => table ms (k + 3) (blockName (methodKey "Array" (sliceYName inv))) [.ref "Array" w]
      { c with blk := some y } s) h (sliceRuns (sliceCut inv g) ys).length
      (sliceRF h.length (sliceRuns (sliceCut inv g) ys)) := by
  intro Y st J Q hst hJe hJh hJ0 hY
  obtain ⟨h1, h2, h3⟩ := hms1
  dsimp only
  rw [table_succ]
  simp only [Methods.find?] at h1
  simp [invokeO, h1, h2, h3, sliceYName_ne, builtinEnumTarget_arrSliceY, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumMethod, withHomeO, catchRetO, enumChunkFwdE, Expr.hasProcRet, Expr.hasProcRetList]
  have hw' : arrGet st.heap w = some [.ref "Array" b, .ref "Proc" p] := hst.arrGet hwW hw
  simp [denote, rubym, selfVal, evalSelf, liftE, List.lookup, Env.lookup, selfKey, denoteArgs_cons, denoteArgs_nil,
    dispatch_array, arraySendO, hw', arrIndex, blockMarker, normIndex]
  have hf : enumFallback "Array" (slicePName inv) true = true := by cases inv <;> decide
  rw [sendBlock_array_enum _ _ hf]
  have hin := arr_slice_p_stopsF_v inv (k := k) hms2 hbW ha hfuel hcall
  have hfw := chunkStopsW_fwd (ls := [enumX]) (fun E v hx _ => restore_x_set hx v) hin (table ms (k + 2))
    { c with blk := some Y }
  obtain ⟨r, s', hr, hcase⟩ := hfw Y (St.mk [("%block", .bool true), ("self", .ref "Array" w)] st.out
    st.heap st.frames) J (fun e s => (∃ d w, e = .brkOut d w) ∧ Q e s) ⟨rfl, rfl, by simp [enumX]⟩ hst hJe hJh (by simpa using hJe _ _ _ hJ0)
    (fun i hi s v hJ hu hR => (hY i hi s v hJ hu hR).imp id
      (fun ⟨d, w, s', h1, h2, h3⟩ => ⟨d, w, s', h1, h2, ⟨d, w, rfl⟩, h3⟩))
  dsimp only [blockM] at hr ⊢
  simp only [denote] at hr
  rw [hr]
  rcases hcase with ⟨v', rfl, he', hh', hJn⟩ | ⟨e, rfl, ⟨d, w, rfl⟩, hQ⟩
  · exact ⟨_, _, rfl, .inl ⟨⟨_, rfl⟩, rfl, hh', by simpa using hJe _ _ st.env hJn⟩⟩
  · exact ⟨_, _, rfl, .inr ⟨_, rfl, hQ⟩⟩

/-- `enumr_slice_pack_yieldsF` の、外のブロックが `break` で抜けてよい形（段階69）。 -/
theorem enumr_slice_pack_stopsF_v (inv : Bool) {W : Nat → Prop} {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)}
    {c : Ctx} {h : Heap} {ys : List Value} {g : Value → Value → Bool}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (haW : ¬ W a) (hwW : ¬ W w) (hbW : ¬ W b)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym (sliceYName inv))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      ∃ v, table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok v, s) ∧ v.truthy = g a x) :
    PackStopsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) h (sliceRuns (sliceCut inv g) ys).length
      (sliceRF h.length (sliceRuns (sliceCut inv g) ys)) := by
  intro Y st J Q hst hJe hJh hJ0 hY
  obtain ⟨h1, h2, h3⟩ := hms0
  dsimp only
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_pack]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, enumrEachE, Methods.find?]
  have hpr : (Expr.blockGiven.ite
                    ((Expr.ivar enumrMeth).caseWhen (List.map (fun k => [CasePat.sym k.fst]) enumrKinds)
                      (List.map (enumrCallE true) enumrKinds ++ [outOfModelE "Enumerator of this method"]))
                    Expr.self).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  have hf' : fieldsGet st.heap a = some fs := hst.fieldsGet haW hf
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf', hmeth]
  have hin := arr_slice_y_stopsF_v inv (k := k) (c := c) hms1 hms2 hwW hbW hw ha hfuel hcall
  have hfw := chunkStopsW_fwd (ls := [enumX, enumY]) (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v)
    hin (table ms (k + 3)) { c with blk := some Y }
  obtain ⟨r, s', hr, hcase⟩ := hfw Y (St.mk [("%block", .bool true), ("self", .ref "Enumerator" a)] st.out
    st.heap st.frames) J (fun e s => (∃ d w, e = .brkOut d w) ∧ Q e s) ⟨rfl, rfl, by simp [enumX, enumY]⟩ hst hJe hJh (by simpa using hJe _ _ _ hJ0)
    (fun i hi s v hJ hu hR => (hY i hi s v hJ hu hR).imp id
      (fun ⟨d, w, s', h1, h2, h3⟩ => ⟨d, w, s', h1, h2, ⟨d, w, rfl⟩, h3⟩))
  dsimp only [blockM] at hr
  simp only [denote] at hr
  cases inv
  · have hcs : caseSelect c.mode (Value.sym (sliceYName false)) (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 21 := by
      cases c.mode <;> rfl
    simp only [caseM, hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE true)) _ 21 (by decide)]
    simp [enumrKinds, enumrCallE, enumrValueKinds, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf', hrecv,
      denoteArgs_nil, List.lookup]
    rw [sendBlock_array_enum _ _ (by decide)]
    dsimp only [blockM]
    simp only [sliceYName, sliceWhenYName, chunkWhileYName, Bool.false_eq_true, ↓reduceIte] at hr
    rw [hr]
    rcases hcase with ⟨v', rfl, he', hh', hJn⟩ | ⟨e, rfl, ⟨d, w, rfl⟩, hQ⟩
    · exact ⟨_, _, rfl, .inl ⟨⟨_, rfl⟩, rfl, hh', by simpa using hJe _ _ st.env hJn⟩⟩
    · exact ⟨_, _, rfl, .inr ⟨_, rfl, hQ⟩⟩
  · have hcs : caseSelect c.mode (Value.sym (sliceYName true)) (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 20 := by
      cases c.mode <;> rfl
    simp only [caseM, hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE true)) _ 20 (by decide)]
    simp [enumrKinds, enumrCallE, enumrValueKinds, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf', hrecv,
      denoteArgs_nil, List.lookup]
    rw [sendBlock_array_enum _ _ (by decide)]
    dsimp only [blockM]
    simp only [sliceYName, sliceWhenYName, chunkWhileYName, Bool.false_eq_true, ↓reduceIte] at hr
    rw [hr]
    rcases hcase with ⟨v', rfl, he', hh', hJn⟩ | ⟨e, rfl, ⟨d, w, rfl⟩, hQ⟩
    · exact ⟨_, _, rfl, .inl ⟨⟨_, rfl⟩, rfl, hh', by simpa using hJe _ _ st.env hJn⟩⟩
    · exact ⟨_, _, rfl, .inr ⟨_, rfl, hQ⟩⟩

/-- `enumr_slice_packF` の、外のブロックが `break` で抜けてよい形（段階69）。 -/
theorem enumr_slice_packS_v (inv : Bool) {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys : List Value} {g : Value → Value → Bool}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym (sliceYName inv))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode →
      HeapUpd (fun j => h.length ≤ j) h s.heap →
      ∃ v, table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok v, s) ∧ v.truthy = g a x) :
    PackStopsW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (h ++ [.arr []]) (sliceRuns (sliceCut inv g) ys).length
      (sliceRF (h.length + 1) (sliceRuns (sliceCut inv g) ys)) := by
  have hal : a < h.length := fieldsGet_lt hf
  have hwl : w < h.length := arrGet_lt hw
  have hbl : b < h.length := arrGet_lt ha
  have := enumr_slice_pack_stopsF_v inv (W := (· = h.length)) (k := k) (c := c) hms0 hms1 hms2
    (by omega) (by omega) (by omega) (fieldsGet_append_list hf [HeapObj.arr []]) hrecv hmeth (arrGet_append_list hw _)
    (arrGet_append_list ha _) hfuel
    (fun a ha x hx k' c' s hm hu => hcall a ha x hx k' c' s hm (heapUpd_alloc_mono hu))
  simpa using this


/-- **`chunk_while`・`slice_when` の Enumerator の `take_while`**（Proc の値は真偽だけを使う）: 区切りの配列を順にブロックに渡し、
ブロックの値の真偽 `sel`（区切りごとに決まる）が truthy なあいだの区切りを集め、truthy でない区切りが来たらそこで止めた新しい配列を
返す（`(sliceRuns (sliceCut inv g) ys).takeWhile sel`）。 -/
theorem enumr_slice_take_while_v (inv : Bool) {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys : List Value} {g : Value → Value → Bool} {sel : List Value → Bool}
    (hms : NoDef ms "Enumerator#take_while&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym (sliceYName inv))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode →
      HeapUpd (fun j => h.length ≤ j) h s.heap →
      ∃ v, table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok v, s) ∧ v.truthy = g a x)
    (Y : Blk) (st : St) (I : St → Prop) (hst : st.heap = h)
    (hIe : ∀ s (e : Env), I s → I { s with env := e })
    (hIh : ∀ s (t : Heap), I s → I { s with heap := s.heap ++ t })
    (hIq : ∀ s (o : HeapObj), I s → I { s with heap := s.heap.set h.length o })
    (hI0 : I st)
    (hY : ∀ i (hi : i < (sliceRuns (sliceCut inv g) ys).length) s v, I s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → sliceRF (h.length + 1) (sliceRuns (sliceCut inv g) ys) i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.frames.length = s.frames.length ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        I s' ∧ v'.truthy = sel (sliceRuns (sliceCut inv g) ys)[i]) :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#take_while") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ I s' ∧ arrGet s'.heap h.length = some vs ∧
      SliceAtF (h.length + 1) s'.heap vs ((sliceRuns (sliceCut inv g) ys).takeWhile sel) ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap :=
  enumr_take_while_sel _ sel (SliceAtF (h.length + 1)) hms
    (enumr_slice_packS_v inv (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hfuel hcall)
    (fun _ _ _ t hr => hr.append t) (fun _ _ _ o hr => hr.set_lt (by omega) o) (fun _ => by simp [SliceAtF])
    (fun _ _ _ _ _ _ hr hv => hr.snoc hv) Y st I hst hIe hIh hIq hI0 hY


/-! ## 区切りの境目（区切りの極大性の、両どなりで切れている形） -/

/-- となりあう区切り `r1`・`r2` の境目で切れている: `r1` の最後の要素 `a` と `r2` の最初の要素 `b` で `cut a b` が真。 -/
def SliceBnd (cut : Value → Value → Bool) (r1 r2 : List Value) : Prop :=
  ∃ a b, r1.getLast? = some a ∧ r2.head? = some b ∧ cut a b = true

/-- 境目の状態の不変条件。 -/
def SliceBndSt (cut : Value → Value → Bool) (st : SliceSt) : Prop :=
  (st.1 = none → st.2 = []) ∧ (∀ w s, st.1 = some (w, s) → s.getLast? = some w ∧ s ≠ []) ∧
    AdjAll (SliceBnd cut) (st.2 ++ (st.1.map Prod.snd).toList)

theorem sliceStep_bnd (cut : Value → Value → Bool) {st : SliceSt} (h : SliceBndSt cut st) (x : Value) :
    SliceBndSt cut (sliceStep cut st x) := by
  obtain ⟨cur, acc⟩ := st
  obtain ⟨h0, h1, h2⟩ := h
  cases cur with
  | none =>
    have hacc : acc = [] := h0 rfl
    subst hacc
    refine ⟨by simp [sliceStep], ?_, by simp [sliceStep]⟩
    intro w s hs; simp [sliceStep] at hs; obtain ⟨rfl, rfl⟩ := hs; simp
  | some ws =>
    obtain ⟨w, s⟩ := ws
    obtain ⟨hlast, hne⟩ := h1 w s rfl
    simp only [Option.map_some, Option.toList_some] at h2
    by_cases hc : cut w x
    · refine ⟨by simp [sliceStep, hc], ?_, ?_⟩
      · intro w' s' hs; simp [sliceStep, hc] at hs; obtain ⟨rfl, rfl⟩ := hs; simp
      · simp only [sliceStep, hc, ite_true, Option.map_some, Option.toList_some]
        refine (adjAll_concat _ _ _).2 ⟨h2, ?_⟩
        intro r hr
        simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or] at hr
        cases hr
        exact ⟨w, x, hlast, rfl, hc⟩
    · refine ⟨by simp [sliceStep, hc], ?_, ?_⟩
      · intro w' s' hs; simp [sliceStep, hc] at hs; obtain ⟨rfl, rfl⟩ := hs; simp
      · simp only [sliceStep, hc, Bool.false_eq_true, ite_false, Option.map_some, Option.toList_some]
        obtain ⟨hacc, hb⟩ := (adjAll_concat _ _ _).1 h2
        refine (adjAll_concat _ _ _).2 ⟨hacc, ?_⟩
        intro r hr
        obtain ⟨a, b, ha, hbh, hab⟩ := hb r hr
        refine ⟨a, b, ha, ?_, hab⟩
        rw [List.head?_append, hbh]; rfl

/-- **となりあう区切りの境目では、いつも `cut` が真**（`slice_when` では切る条件が成り立ち、`chunk_while` では Proc の値が偽）。 -/
theorem sliceRuns_bnd (cut : Value → Value → Bool) (xs : List Value) : AdjAll (SliceBnd cut) (sliceRuns cut xs) := by
  have key : ∀ (l : List Value) (st : SliceSt), SliceBndSt cut st → SliceBndSt cut (l.foldl (sliceStep cut) st) := by
    intro l
    induction l with
    | nil => intro st h; exact h
    | cons x l ih => intro st h; exact ih _ (sliceStep_bnd cut h x)
  exact (key xs (none, []) ⟨fun _ => rfl, by simp, by simp⟩).2.2

theorem adjAll_mid {α : Type} {P : α → α → Prop} {a b : α} : ∀ (L1 L2 : List α), AdjAll P (L1 ++ a :: b :: L2) → P a b
  | [], _, h => h.1
  | [_], _, h => adjAll_mid [] _ h.2
  | _ :: c :: L1, L2, h => adjAll_mid (c :: L1) L2 h.2

theorem getLast?_flatten_snoc {A : List (List Value)} {p : List Value} (hp : p ≠ []) :
    (A ++ [p]).flatten.getLast? = p.getLast? := by
  rw [List.flatten_append, List.flatten_singleton, List.getLast?_append]
  cases h : p.getLast? with
  | none => simp [List.getLast?_eq_none_iff] at h; exact absurd h hp
  | some v => simp

theorem head?_flatten_cons {B : List (List Value)} {q : List Value} (hq : q ≠ []) :
    (q :: B).flatten.head? = q.head? := by
  rw [List.flatten_cons, List.head?_append]
  cases h : q.head? with
  | none => simp [List.head?_eq_none_iff] at h; exact absurd h hq
  | some v => simp

/-- **区切りの極大性（両どなりの形）**: どの区切り `r` も、元の列を `l ++ r ++ m` と分けたとき、左どなり（`l` の最後）と `r` の最初、
`r` の最後と右どなり（`m` の最初）で `cut` が真。つまり、区切りはそれ以上どちらにも伸ばせない。 -/
theorem sliceRuns_maximal (cut : Value → Value → Bool) (xs : List Value) :
    ∀ r ∈ sliceRuns cut xs, ∃ l m, xs = l ++ r ++ m ∧
      (∀ a b, l.getLast? = some a → r.head? = some b → cut a b = true) ∧
      (∀ a b, r.getLast? = some a → m.head? = some b → cut a b = true) := by
  intro r hr
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hr
  have hflat := sliceRuns_flatten cut xs
  have hadj := sliceRuns_bnd cut xs
  have hne := sliceRuns_ne_nil cut xs
  rw [hAB] at hflat hadj hne
  refine ⟨A.flatten, B.flatten, by rw [← hflat]; simp, ?_, ?_⟩
  · intro a b ha hb
    rcases List.eq_nil_or_concat A with rfl | ⟨A', p, rfl⟩
    · simp at ha
    · have hp : p ≠ [] := hne p (by simp)
      have hpr : SliceBnd cut p r := adjAll_mid A' B (by simpa using hadj)
      obtain ⟨a', b', ha', hb', hc⟩ := hpr
      simp only [List.concat_eq_append] at ha
      rw [getLast?_flatten_snoc hp, ha'] at ha
      rw [hb'] at hb
      cases ha; cases hb; exact hc
  · intro a b ha hb
    cases B with
    | nil => simp at hb
    | cons q B' =>
      have hq : q ≠ [] := hne q (by simp)
      have hrq : SliceBnd cut r q := adjAll_mid A B' (by simpa using hadj)
      obtain ⟨a', b', ha', hb', hc⟩ := hrq
      rw [head?_flatten_cons hq, hb'] at hb
      rw [ha'] at ha
      cases ha; cases hb; exact hc

end SpinelSem
