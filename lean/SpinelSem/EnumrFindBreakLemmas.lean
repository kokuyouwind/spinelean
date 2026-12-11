import SpinelSem.EnumrOnePredUniqLemmas
import SpinelSem.EndlessTakeLemmas
import SpinelSem.TmpWriteShapeProtocol
import SpinelSem.TmpWriteReadProtocol

/-!
# 値を1つ渡す Enumerator の `find`（利用者のブロックが `break` や例外で抜けてよい形）

docs/decisions/2026-12-11-range-slice-cons-any-find-break.md。`enumr_find_endW` はブロックが `break` で抜けない形だった。
`any?`・`all?`・`none?` の `enumr_pred_TXB` と同じく、`%each_pack` が `ChunkStopsETX` の形で値を渡すときの `find` を述べる。

- `enumr_find_TXBSG`: `%each_pack` が読む組を呼ぶ側の不変条件が決める約束（`ChunkStopsETXSG`。
  docs/decisions/2026-12-11-hash-slice-cons-pred-rewrite.md）の一般の形
- `enumr_find_TXBS`: 見つからなければ nil、見つかればその値、利用者のブロックの `break`・例外ならメソッドも同じ形で止まる。
  ブロックが受け手の Hash の値を書き換えてよい約束（`ChunkStopsETXS`。docs/decisions/2026-12-11-hash-ewo-find-rewrite.md）の形。
  値を2つ渡す Enumerator（`each_with_object` など）でも `find` は組を分けずに1つの値として渡すので、この形がそのまま当てはまる
- `enumr_find_TXB`: その `SR`・`TR` が自明な形（`ChunkStopsETX`）
-/

namespace SpinelSem

/-- **Enumerator の `find` の一般の仕様（読む組を呼ぶ側が決める形）**: `enumr_find_TXBS` を、`%each_pack` が読む組を呼ぶ側の
不変条件が決める約束（`ChunkStopsETXSG`。docs/decisions/2026-12-11-hash-slice-cons-pred-rewrite.md）に広げた形。`J i` が成り立つ状態の
ヒープで `G i` が成り立つこと。`enumr_find_TXBS` はその系。 -/
theorem enumr_find_TXBSG {B X : Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    {W0 TW : Nat → Prop} {SR TR : Heap → Heap → Prop} {G : Nat → Heap → Prop} {P : St → Prop}
    (hms : NoDef ms "Enumerator#find&") (hP : ∀ s : St, s.heap = h → P s)
    (hSR0 : SR h h) (hpack : ChunkStopsETXSG B X W0 TW SR TR G
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P h n R)
    (Y : Blk) (st : St) (J : Nat → St → Prop) (T : Value → St → Prop) (Q : Error → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJT : ∀ i s (H : Heap), J i s → HeapUpd TW s.heap H → TR s.heap H → J i { s with heap := H })
    (hTe : ∀ v s (e : Env), T v s → T v { s with env := e })
    (hTT : ∀ v s (H : Heap), T v s → HeapUpd TW s.heap H → TR s.heap H → H.length = s.heap.length → T v { s with heap := H })
    (hQT : ∀ e s (H : Heap), Q e s → HeapUpd TW s.heap H → TR s.heap H → H.length = s.heap.length → Q e { s with heap := H })
    (hG : ∀ i s, J i s → G i s.heap) (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < n) s v, J i s → HeapUpd (fun j => W0 j ∨ TW j) h s.heap → R i s.heap v →
      (∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.frames.length = s.frames.length ∧
        HeapUpd W0 s.heap s'.heap ∧ SR s.heap s'.heap ∧ (v'.truthy = true → T v s') ∧ (v'.truthy = false → J (i + 1) s')) ∨
      (∃ d w s', Y [v] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ (B → HeapUpd W0 s.heap s'.heap ∧ SR s.heap s'.heap) ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl msg rv s', Y [v] s = (.error (.exc cl msg rv), s') ∧ (X → HeapUpd W0 s.heap s'.heap ∧ SR s.heap s'.heap) ∧
        ∀ E : Env, Q (.exc cl msg rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) (blockName "Enumerator#find") [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((r = .ok .nil ∧ s'.env = st.env ∧ HeapUpd W0 h s'.heap ∧ SR h s'.heap ∧ J n s') ∨
        (∃ v, r = .ok v ∧ s'.env = st.env ∧ HeapUpd (fun j => W0 j ∨ TW j) h s'.heap ∧ (B → HeapUpd W0 h s'.heap ∧ SR h s'.heap) ∧ T v s') ∨
        (∃ cl msg rv, r = .error (.exc cl msg rv) ∧ Q (.exc cl msg rv) s' ∧ (X → HeapUpd W0 h s'.heap ∧ SR h s'.heap)) ∨
        (∃ d w, r = .error (.brkOut d w) ∧ d < st.frames.length ∧ Q (.brkOut d w) s' ∧ (B → HeapUpd W0 h s'.heap ∧ SR h s'.heap))) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : enumrFindBody.hasProcRet = false := by decide
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrFind]
  simp only [invokeBuiltinO, invokeBlockO]
  simp [enumMethod, Methods.find?, MethodDef.optOk, MethodDef.withDefaults, defaultsPrefix, withHomeO, catchRetO, hpr, enumOptU,
    selfKey, cmpA, Expr.hasProcRet]
  simp only [enumrFindBody, enumNeedBlockE]
  simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, enumR, enumU, denoteArgs_nil,
    blockGivenM_run, blockMarker, Value.truthy, selfKey]
  subst hst
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  generalize hYB : yieldBlkO _ _ _ = YB
  let E1 : Env := [("%r", Value.nil), ("%a", Value.nil), ("%u", Value.bool true), ("%block", Value.bool true),
    ("self", Value.ref "Enumerator" a)]
  let J' : Nat → St → Prop := fun i s => ∃ (E : Env) (F : List Env), s.frames = E :: F ∧ F.length = st.frames.length ∧
    List.lookup "%r" E = some .nil ∧ List.lookup blockMarker E = some (.bool true) ∧
    List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none ∧ J i { s with frames := F }
  let Q' : Error → St → Prop := fun e s => (∃ cl msg rv, e = .exc cl msg rv ∧
      ∀ E : Env, Q e { s with env := E, frames := s.frames.tail }) ∨
    (e = .brkOut st.frames.length .nil ∧ ∃ (E : Env) (F : List Env) (v : Value), s.frames = E :: F ∧
      List.lookup "%r" E = some v ∧ HeapUpd (fun j => W0 j ∨ TW j) st.heap s.heap ∧ T v { s with frames := F }) ∨
    (∃ d w, e = .brkOut d w ∧ d < st.frames.length ∧ ∀ E : Env, Q e { s with env := E, frames := s.frames.tail })
  let S0 : St := St.mk E1 st.out st.heap (E1 :: st.frames)
  have hJ'0 : J' 0 S0 := by
    refine ⟨E1, st.frames, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    have := hJe _ _ E1 hJ0
    simpa using this
  have hJ'e : ∀ i s (e : Env), J' i s → J' i { s with env := e } :=
    fun i s e ⟨E, F, hF, h0, h1, h2, h3, h4, h5, hJ⟩ => ⟨E, F, hF, h0, h1, h2, h3, h4, h5, hJe _ _ e hJ⟩
  have hJ'T : ∀ i s (H : Heap), J' i s → HeapUpd TW s.heap H → TR s.heap H → J' i { s with heap := H } :=
    fun i s H ⟨E, F, hF, h0, h1, h2, h3, h4, h5, hJ⟩ hu ht => ⟨E, F, hF, h0, h1, h2, h3, h4, h5, hJT _ _ H hJ hu ht⟩
  have hQ'T : ∀ e s (H : Heap), Q' e s → HeapUpd TW s.heap H → TR s.heap H → H.length = s.heap.length → Q' e { s with heap := H } :=
    fun e s H hQ hu ht hl => hQ.elim
      (fun ⟨cl, msg, rv, he, hQ⟩ => .inl ⟨cl, msg, rv, he, fun E => hQT _ _ H (hQ E) hu ht hl⟩)
      (fun hQ => hQ.elim
        (fun ⟨he, E, F, v, hF, hr, hW, hTs⟩ =>
          .inr (.inl ⟨he, E, F, v, hF, hr, hW.trans (hu.mono fun _ h => .inr h), hTT _ _ H hTs hu ht hl⟩))
        (fun ⟨d, w, he, hd, hQ⟩ => .inr (.inr ⟨d, w, he, hd, fun E => hQT _ _ H (hQ E) hu ht hl⟩)))
  have hstep : ∀ i (_ : i < n) s v, J' i s → HeapUpd (fun j => W0 j ∨ TW j) st.heap s.heap → R i s.heap v →
      (∃ v' s', YB [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧ SR s.heap s'.heap ∧ J' (i + 1) s') ∨
      (∃ d w s', YB [v] s = (.error (.brkOut d w), s') ∧ d < S0.frames.length ∧ (B → HeapUpd W0 s.heap s'.heap ∧ SR s.heap s'.heap) ∧
        ∀ E : Env, Q' (.brkOut d w) { s' with env := E }) ∨
      (∃ cl msg rv s', YB [v] s = (.error (.exc cl msg rv), s') ∧ (X → HeapUpd W0 s.heap s'.heap ∧ SR s.heap s'.heap) ∧
        ∀ E : Env, Q' (.exc cl msg rv) { s' with env := E }) := by
    intro i hi s v ⟨E, F, hF, hFl, hr, hm, hx, hy, hc, hJs⟩ hus hR
    have hJ1 : J i { env := E.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ hJs
    have hm1 : List.lookup blockMarker (E.set "%x" v) = some (.bool true) := by
      rw [lookup_set_ne _ _ (by decide)]; exact hm
    rcases hY i hi _ v hJ1 hus hR with ⟨v', s2, hY2, he2, hfl2, hu2, hsr2, hT2, hJ2⟩ | ⟨d, w, s2, hY2, hd, hB2, hQ⟩ |
      ⟨cl, msg, rv, s2, hY2, hX2, hQ⟩
    · simp at he2 hfl2
      by_cases hs : v'.truthy = true
      · -- 見つけた: `%r` を `v` にして `break`
        right; left
        have hT3 := hT2 hs
        simp only [Value.truthy] at hs
        refine ⟨F.length, .nil, St.mk s.env s2.out s2.heap
          (restoreVars E [enumX, enumY, cmpVar] ((E.set "%x" v).set "%r" v) :: s2.frames),
          ?_, by simp [S0, E1, hFl], fun _ => ⟨hu2, hsr2⟩,
          fun E' => .inr (.inl ⟨by rw [hFl], _, s2.frames, v, rfl, ?_, hus.trans (hu2.mono fun _ h => .inl h), ?_⟩)⟩
        · subst hYB
          rw [yieldBlkO_cons hF]
          simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
            yieldM, yieldO, hm1, hY2, hs, he2, breakM, RubyM.throw, Env.lookup_set_self, assign]
        · simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]; simp [lookup_set_self]
        · have := hTe _ _ E' hT3
          simpa using this
      · have hs' : v'.truthy = false := by revert hs; cases v'.truthy <;> simp
        have hJ3 := hJ2 hs'
        simp only [Value.truthy] at hs'
        left
        refine ⟨.nil, St.mk s.env s2.out s2.heap
          (restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v) :: s2.frames), ?_, rfl, hu2, hsr2, ?_⟩
        · subst hYB
          rw [yieldBlkO_cons hF]
          simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
            yieldM, yieldO, hm1, hY2, hs', he2]
        · refine ⟨restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v), s2.frames, rfl, by rw [hfl2, hFl],
            ?_, ?_, ?_, ?_, ?_, ?_⟩
          all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
          · simp [lookup_set_ne, hr]
          · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
          · simp
          · simp
          · simp
          · have := hJe _ _ s.env hJ3
            simpa using this
    · right; left
      refine ⟨d, w, { s2 with env := s.env, frames := restoreVars E [enumX, enumY, cmpVar] s2.env :: s2.frames }, ?_,
        by simp [S0]; omega, hB2, fun E' => .inr (.inr ⟨d, w, rfl, hd, fun E'' => by simpa using hQ E''⟩)⟩
      subst hYB
      rw [yieldBlkO_cons hF]
      simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
        yieldM, yieldO, hm1, hY2]
    · right; right
      refine ⟨cl, msg, rv, { s2 with env := s.env, frames := restoreVars E [enumX, enumY, cmpVar] s2.env :: s2.frames }, ?_,
        hX2, fun E' => .inl ⟨cl, msg, rv, rfl, fun E'' => by simpa using hQ E''⟩⟩
      subst hYB
      rw [yieldBlkO_cons hF]
      simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
        yieldM, yieldO, hm1, hY2]
  obtain ⟨r, s', hrun, hcase⟩ := hpack YB S0 J' Q' (hP _ rfl) (HeapUpd.refl _ _) hSR0 hJ'e hJ'T hQ'T
    (fun i s ⟨_, F, _, _, _, _, _, _, _, hJ⟩ => hG i { s with frames := F } hJ) hJ'0 hstep
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  rcases hcase with ⟨v', rfl, he', hu, hsr, E, F, hF, hFl, hr, hm, hx, hy, hc, hJn⟩ |
    ⟨e, rfl, ⟨cl, msg, rv, rfl, hQ⟩ | ⟨rfl, E, F, v, hF, hr, hu, hT⟩ | ⟨d, w, rfl, hd, hQ⟩, hB, hX⟩
  · have hcb := callBlockO_ok (st := St.mk E1 st.out st.heap st.frames) hrun hF
    erw [hcb]
    simp only [bindO_ok, hr]
    refine ⟨_, _, rfl, .inl ⟨rfl, rfl, hu, hsr, ?_⟩⟩
    have := hJe _ _ st.env hJn
    simpa using this
  · have hcb := callBlockO_exc (st := St.mk E1 st.out st.heap st.frames) hrun
    erw [hcb]
    simp only [excFix_exc]
    refine ⟨_, _, rfl, .inr (.inr (.inl ⟨cl, msg, rv, rfl, ?_, fun hx => hX hx cl msg rv rfl⟩))⟩
    simpa [popFrameSt] using hQ (s'.frames.headD E1)
  · have hcb := callBlockO_brkOut (st := St.mk E1 st.out st.heap st.frames) hrun hF
    erw [hcb]
    simp only [bindO_ok, hr]
    refine ⟨_, _, rfl, .inr (.inl ⟨v, rfl, rfl, hu, fun hb => hB hb _ _ rfl, ?_⟩)⟩
    have := hTe _ _ st.env hT
    simpa using this
  · have hcb := callBlockO_brkOut_ne (st := St.mk E1 st.out st.heap st.frames) hrun (Nat.ne_of_lt hd)
    erw [hcb]
    refine ⟨_, _, rfl, .inr (.inr (.inr ⟨d, w, rfl, hd, ?_, fun hb => hB hb d w rfl⟩))⟩
    simpa [popFrameSt] using hQ (s'.frames.headD E1)


/-- **Enumerator の `find` の一般の仕様（利用者のブロックが `break` や例外で抜けてよい形）**: 番地 `a` の Enumerator の
`%each_pack` が `ChunkStopsETX` の形で `n` 個の値を順に渡すとき、`find { ... }` は値 `v` をブロック `Y` に渡し、ブロックの値が
truthy でないあいだ不変条件 `J i` を進める。truthy なら `v` を返して `T v` を満たす。最後まで見つからなければ nil を返して `J n`。
ブロックが `break`（`d` は呼び出し元より外の深さ）や例外で抜ければ、メソッドも同じ形で止まって `Q` を満たす。前提と結論の
ヒープの形は `enumr_pred_TXB` と同じ。 -/
theorem enumr_find_TXBS {B X : Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    {W0 TW : Nat → Prop} {SR TR : Heap → Heap → Prop} {P : St → Prop}
    (hms : NoDef ms "Enumerator#find&") (hP : ∀ s : St, s.heap = h → P s)
    (hSR0 : SR h h) (hpack : ChunkStopsETXS B X W0 TW SR TR
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P h n R)
    (Y : Blk) (st : St) (J : Nat → St → Prop) (T : Value → St → Prop) (Q : Error → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJT : ∀ i s (H : Heap), J i s → HeapUpd TW s.heap H → TR s.heap H → J i { s with heap := H })
    (hTe : ∀ v s (e : Env), T v s → T v { s with env := e })
    (hTT : ∀ v s (H : Heap), T v s → HeapUpd TW s.heap H → TR s.heap H → H.length = s.heap.length → T v { s with heap := H })
    (hQT : ∀ e s (H : Heap), Q e s → HeapUpd TW s.heap H → TR s.heap H → H.length = s.heap.length → Q e { s with heap := H })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < n) s v, J i s → HeapUpd (fun j => W0 j ∨ TW j) h s.heap → R i s.heap v →
      (∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.frames.length = s.frames.length ∧
        HeapUpd W0 s.heap s'.heap ∧ SR s.heap s'.heap ∧ (v'.truthy = true → T v s') ∧ (v'.truthy = false → J (i + 1) s')) ∨
      (∃ d w s', Y [v] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ (B → HeapUpd W0 s.heap s'.heap ∧ SR s.heap s'.heap) ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl msg rv s', Y [v] s = (.error (.exc cl msg rv), s') ∧ (X → HeapUpd W0 s.heap s'.heap ∧ SR s.heap s'.heap) ∧
        ∀ E : Env, Q (.exc cl msg rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) (blockName "Enumerator#find") [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((r = .ok .nil ∧ s'.env = st.env ∧ HeapUpd W0 h s'.heap ∧ SR h s'.heap ∧ J n s') ∨
        (∃ v, r = .ok v ∧ s'.env = st.env ∧ HeapUpd (fun j => W0 j ∨ TW j) h s'.heap ∧ (B → HeapUpd W0 h s'.heap ∧ SR h s'.heap) ∧ T v s') ∨
        (∃ cl msg rv, r = .error (.exc cl msg rv) ∧ Q (.exc cl msg rv) s' ∧ (X → HeapUpd W0 h s'.heap ∧ SR h s'.heap)) ∨
        (∃ d w, r = .error (.brkOut d w) ∧ d < st.frames.length ∧ Q (.brkOut d w) s' ∧ (B → HeapUpd W0 h s'.heap ∧ SR h s'.heap))) := by
  exact enumr_find_TXBSG (G := fun _ _ => True) hms hP hSR0 (chunkStopsETXSG_of_ETXS hpack) Y st J T Q hst hJe hJT hTe hTT hQT
    (fun _ _ _ => trivial) hJ0 hY
/-- **`enumr_find_TXBS` の、ブロックと呼び出しが保つ関係 `SR` と、`J`・`T`・`Q` が崩れなくてよい書き換えを絞る関係 `TR` が
自明な形**（`ChunkStopsETX`。`chunkStopsETXS_of_ETX`）。 -/
theorem enumr_find_TXB {B X : Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    {W0 TW : Nat → Prop} {P : St → Prop}
    (hms : NoDef ms "Enumerator#find&") (hP : ∀ s : St, s.heap = h → P s)
    (hpack : ChunkStopsETX B X W0 TW
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P h n R)
    (Y : Blk) (st : St) (J : Nat → St → Prop) (T : Value → St → Prop) (Q : Error → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJT : ∀ i s (H : Heap), J i s → HeapUpd TW s.heap H → J i { s with heap := H })
    (hTe : ∀ v s (e : Env), T v s → T v { s with env := e })
    (hTT : ∀ v s (H : Heap), T v s → HeapUpd TW s.heap H → H.length = s.heap.length → T v { s with heap := H })
    (hQT : ∀ e s (H : Heap), Q e s → HeapUpd TW s.heap H → H.length = s.heap.length → Q e { s with heap := H })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < n) s v, J i s → HeapUpd (fun j => W0 j ∨ TW j) h s.heap → R i s.heap v →
      (∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.frames.length = s.frames.length ∧
        HeapUpd W0 s.heap s'.heap ∧ (v'.truthy = true → T v s') ∧ (v'.truthy = false → J (i + 1) s')) ∨
      (∃ d w s', Y [v] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ (B → HeapUpd W0 s.heap s'.heap) ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl msg rv s', Y [v] s = (.error (.exc cl msg rv), s') ∧ (X → HeapUpd W0 s.heap s'.heap) ∧
        ∀ E : Env, Q (.exc cl msg rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) (blockName "Enumerator#find") [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((r = .ok .nil ∧ s'.env = st.env ∧ HeapUpd W0 h s'.heap ∧ J n s') ∨
        (∃ v, r = .ok v ∧ s'.env = st.env ∧ HeapUpd (fun j => W0 j ∨ TW j) h s'.heap ∧ (B → HeapUpd W0 h s'.heap) ∧ T v s') ∨
        (∃ cl msg rv, r = .error (.exc cl msg rv) ∧ Q (.exc cl msg rv) s' ∧ (X → HeapUpd W0 h s'.heap)) ∨
        (∃ d w, r = .error (.brkOut d w) ∧ d < st.frames.length ∧ Q (.brkOut d w) s' ∧ (B → HeapUpd W0 h s'.heap))) := by
  obtain ⟨r, s', hrun, hcase⟩ := enumr_find_TXBS (SR := fun _ _ => True) (TR := fun _ _ => True) hms hP trivial
    (chunkStopsETXS_of_ETX hpack) Y st J T Q hst hJe (fun i s H hJ hu _ => hJT i s H hJ hu) hTe
    (fun v s H hT hu _ hl => hTT v s H hT hu hl) (fun e s H hQ hu _ hl => hQT e s H hQ hu hl) hJ0
    (fun i hi s v hJ hu hR => (hY i hi s v hJ hu hR).imp
      (fun ⟨v', s', a1, a2, a3, a4, a5, a6⟩ => ⟨v', s', a1, a2, a3, a4, trivial, a5, a6⟩)
      (Or.imp (fun ⟨d, w, s', a1, a2, a3, a4⟩ => ⟨d, w, s', a1, a2, fun hb => ⟨a3 hb, trivial⟩, a4⟩)
        (fun ⟨cl, msg, rv, s', a1, a2, a3⟩ => ⟨cl, msg, rv, s', a1, fun hx => ⟨a2 hx, trivial⟩, a3⟩)))
  refine ⟨r, s', hrun, ?_⟩
  rcases hcase with ⟨a1, a2, a3, -, a5⟩ | ⟨v, a1, a2, a3, a4, a5⟩ | ⟨cl, msg, rv, a1, a2, a3⟩ | ⟨d, w, a1, a2, a3, a4⟩
  · exact .inl ⟨a1, a2, a3, a5⟩
  · exact .inr (.inl ⟨v, a1, a2, a3, fun hb => (a4 hb).1, a5⟩)
  · exact .inr (.inr (.inl ⟨cl, msg, rv, a1, a2, fun hx => (a3 hx).1⟩))
  · exact .inr (.inr (.inr ⟨d, w, a1, a2, a3, fun hb => (a4 hb).1⟩))

end SpinelSem
