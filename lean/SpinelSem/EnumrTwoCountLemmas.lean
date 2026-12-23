import SpinelSem.ChunkPLemmas
import SpinelSem.EnumrValsLemmas
import SpinelSem.TmpWriteReadProtocol

/-!
# 値を2つ渡す Enumerator の `count`

docs/decisions/2026-12-08-enumerator-two-specs.md。`each_with_index`・`with_index`・`each_with_object` を覚えた Enumerator
（`ValsTwo`）の `count { ... }` は、`%each_pack` がまとめた2要素の配列 `[x, y]` を分けて `yield(x, y)` でブロックに渡す
（`enumrValsE`）。ブロックの前提 `hY` は、分けた2つの値 `[x0, x1]` を受けたときの形で書く。引数が1つのブロック（`{ |x| }`）は
1つ目の値だけを受ける（CRuby と同じ）。

- `enumr_count_twoT`: ブロックが値を返せば truthy の数を数え、例外で抜ければ `count` も同じ例外で止まる。`%each_pack` は回している
  あいだだけ番地 `T` を書き換えてよい（`ChunkStopsET`。Hash の `each_with_object` の Enumerator。docs/decisions/2026-12-09-hash-ewo-two.md）
- `enumr_count_twoTXS`: ブロックが受け手の Hash の値を書き換えてよい約束（`ChunkStopsETXS`。
  docs/decisions/2026-12-11-hash-ewo-rewrite-more.md）の形。`enumr_count_twoTX` はその `SR`・`TR` が自明な系。`enumr_count_twoTXSG` は
  読む組を呼ぶ側の不変条件が決める約束（`ChunkStopsETXSG`。docs/decisions/2026-12-11-hash-wi-rewrite.md）に広げた形で、`*_twoTXS` はその系
- `enumr_count_twoTB`: 利用者のブロックが `break` で抜けてもよく、`%each_pack` が `ChunkStopsETB` の形
  （docs/decisions/2026-12-09-map-select-break.md）。`enumr_count_twoT` はその系
- `enumr_count_two`: その `T` が空の形（`ChunkStopsE`）
-/

namespace SpinelSem

theorem builtinEnumTarget_enumrCount :
    builtinEnumTarget? "Enumerator#count&" =
      some (enumMethod "Enumerator" "count" [cmpA] [enumOptU]
        (enumrValsE ((enumCountM "Enumerator").body.eachTo "%each_pack")), true) := by
  kernel_rfl

/-- **値を2つ渡す Enumerator の `count { ... }` の一般の仕様**: 番地 `a` の Enumerator が値を2つ渡すメソッドを覚えていて（`ValsTwo`）、
`%each_pack` が、ブロックが番地 `W0` を書き換えてよく、`break` か例外で抜けてよい形で `n` 個の値を順に渡し、回しているあいだだけ
番地 `T` を書き換えるとする（`ChunkStopsET`）。不変条件 `J` は `T` の番地の書き換えで、`Q` は長さを変えない `T` の書き換えで崩れないこと。
渡す値はどれも2要素の配列で（`hR2`）、`count` はそれを分けて `yield(x0, x1)` でブロック `Y` に渡す。`i` 回目のブロックは、値 `v'` を返して
不変条件 `J i m`（`m` はそれまでの truthy の数）を `J (i + 1) (v' が truthy なら m + 1、でなければ m)` に進めるか、例外で抜けて `Q` を
満たす（`Q` はローカル変数によらない）とする。このとき `count { ... }` は、ブロックがどれも値を返せば truthy の数 `m` を返して `J n m`、
例外で抜ければ同じ例外で止まって `Q` を満たす。数える途中の値は整数のモードに収まるとする（`hfit`）。ブロックは `break` で
抜けてもよく（`d` は呼び出し元より外の深さ）、そのとき `count` も同じ `break` で止まって `Q` を満たす。`%each_pack` が `break` で
抜けたあとも `T` を戻すなら（`ChunkStopsETB` の `B`）、止まったときのヒープは `h` から `W0` だけを書き換えたもの
（docs/decisions/2026-12-09-map-select-break.md）。
例外についても同じ（`ChunkStopsETX` の `X`。docs/decisions/2026-12-09-tmp-write-exc-restore.md）。
`J` が成り立つ状態のヒープで `G` が成り立つとき、読む組を呼ぶ側が決める約束（`ChunkStopsETXSG`。docs/decisions/2026-12-11-hash-wi-rewrite.md）に広げた形。 -/
theorem enumr_count_twoTXSG {B X : Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    {W0 T : Nat → Prop} {SR TR : Heap → Heap → Prop} {G : Nat → Heap → Prop} {P : St → Prop}
    (hms : NoDef ms "Enumerator#count&") (hvt : ValsTwo h a) (hP : ∀ s : St, s.heap = h → P s)
    (hSR0 : SR h h) (hpack : ChunkStopsETXSG B X W0 T SR TR G
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P h n R)
    (hR2 : ∀ i H v, R i H v → ∃ p x0 x1, v = .ref "Array" p ∧ arrGet H p = some [x0, x1])
    (hfit : ∀ j : Nat, j ≤ n → Fits c.mode (j : Int))
    (Y : Blk) (st : St) (J : Nat → Nat → St → Prop) (Q : Error → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i m s (e : Env), J i m s → J i m { s with env := e })
    (hJT : ∀ i m s (H : Heap), J i m s → HeapUpd T s.heap H → TR s.heap H → J i m { s with heap := H })
    (hQT : ∀ e s (H : Heap), Q e s → HeapUpd T s.heap H → TR s.heap H → H.length = s.heap.length → Q e { s with heap := H })
    (hG : ∀ i m s, J i m s → G i s.heap)
    (hJ0 : J 0 0 st)
    (hY : ∀ i (_ : i < n) m s p x0 x1, J i m s → HeapUpd (fun j => W0 j ∨ T j) h s.heap → R i s.heap (.ref "Array" p) →
      arrGet s.heap p = some [x0, x1] →
      (∃ v' s', Y [x0, x1] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧ SR s.heap s'.heap ∧
        J (i + 1) (if v'.truthy then m + 1 else m) s') ∨
      (∃ d w s', Y [x0, x1] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ (B → HeapUpd W0 s.heap s'.heap ∧ SR s.heap s'.heap) ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl msg rv s', Y [x0, x1] s = (.error (.exc cl msg rv), s') ∧ (X → HeapUpd W0 s.heap s'.heap ∧ SR s.heap s'.heap) ∧
        ∀ E : Env, Q (.exc cl msg rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) (blockName "Enumerator#count") [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ m : Nat, r = .ok (.int m) ∧ s'.env = st.env ∧ HeapUpd W0 h s'.heap ∧ SR h s'.heap ∧ J n m s') ∨
        (∃ cl msg rv, r = .error (.exc cl msg rv) ∧ Q (.exc cl msg rv) s' ∧ (X → HeapUpd W0 h s'.heap ∧ SR h s'.heap)) ∨
        (∃ d w, r = .error (.brkOut d w) ∧ d < st.frames.length ∧ Q (.brkOut d w) s' ∧
          (B → HeapUpd W0 h s'.heap ∧ SR h s'.heap))) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hv := hvt.denote_eq
  subst hst
  have hv' : ∀ call body c' E out fr, curRef E = some a → denote call (enumrValsE body) c' ⟨E, out, st.heap, fr⟩ =
      denote call body.splitYield c' ⟨E, out, st.heap, fr⟩ :=
    fun call body c' E out fr hE => hv _ _ _ _ hE rfl
  have hpr : (enumrValsE ((enumCountM "Enumerator").body.eachTo "%each_pack")).hasProcRet = false := by decide
  simp only [enumCountM, enumMethod, enumFoldE, enumEachE, outOfModelE, enumOptU, Expr.eachTo, enumX, enumR, enumU, cmpA, String.reduceAppend] at hpr
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrCount]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod]
  simp [Methods.find?, enumCountM, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE,
    enumEachE, defaultsPrefix, outOfModelE, enumOptU, Expr.eachTo, Expr.hasProcRet, Expr.hasProcRetList, hpr, denote, rubym, Env.set, selfKey, blockMarker,
    List.lookup, cmpA, enumU, hv', curRef, ctorKey, Expr.splitYield, enumX, enumR, selfVal, evalSelf, liftE, denoteArgs_nil,
    Env.lookup, bindO]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  generalize hYB : yieldBlkO _ _ _ = YB
  let E1 : Env := [("%r", Value.int 0), ("%a", Value.nil), ("%u", Value.bool true), ("%block", Value.bool true),
    ("self", Value.ref "Enumerator" a)]
  let J' : Nat → St → Prop := fun i s => ∃ (E : Env) (F : List Env) (m : Nat), s.frames = E :: F ∧
    List.lookup "%r" E = some (.int m) ∧ List.lookup blockMarker E = some (.bool true) ∧
    List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none ∧
    m ≤ i ∧ J i m { s with frames := F }
  let Q' : Error → St → Prop := fun e s => (∀ E : Env, Q e { s with env := E, frames := s.frames.tail }) ∧
    ((∃ cl msg rv, e = .exc cl msg rv) ∨ ∃ d w, e = .brkOut d w ∧ d < st.frames.length)
  let S0 : St := St.mk E1 st.out st.heap (E1 :: st.frames)
  have hJ'0 : J' 0 S0 := by
    refine ⟨E1, st.frames, 0, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, ?_⟩
    have := hJe _ _ _ E1 hJ0
    simpa using this
  have hJ'e : ∀ i s (e : Env), J' i s → J' i { s with env := e } :=
    fun i s e ⟨E, F, m, hF, h1, h2, h3, h4, h5, h6, hJ⟩ => ⟨E, F, m, hF, h1, h2, h3, h4, h5, h6, hJe _ _ _ e hJ⟩
  have hJ'T : ∀ i s (H : Heap), J' i s → HeapUpd T s.heap H → TR s.heap H → J' i { s with heap := H } :=
    fun i s H ⟨E, F, m, hF, h1, h2, h3, h4, h5, h6, hJ⟩ hu ht => ⟨E, F, m, hF, h1, h2, h3, h4, h5, h6, hJT _ _ _ H hJ hu ht⟩
  have hQ'T : ∀ e s (H : Heap), Q' e s → HeapUpd T s.heap H → TR s.heap H → H.length = s.heap.length →
      Q' e { s with heap := H } :=
    fun e s H ⟨hQ, he⟩ hu ht hl => ⟨fun E => hQT _ _ H (hQ E) hu ht hl, he⟩
  have hstep : ∀ i (_ : i < n) s v, J' i s → HeapUpd (fun j => W0 j ∨ T j) st.heap s.heap → R i s.heap v →
      (∃ v' s', YB [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧ SR s.heap s'.heap ∧ J' (i + 1) s') ∨
      (∃ d w s', YB [v] s = (.error (.brkOut d w), s') ∧ d < S0.frames.length ∧ (B → HeapUpd W0 s.heap s'.heap ∧ SR s.heap s'.heap) ∧
        ∀ E : Env, Q' (.brkOut d w) { s' with env := E }) ∨
      (∃ cl msg rv s', YB [v] s = (.error (.exc cl msg rv), s') ∧ (X → HeapUpd W0 s.heap s'.heap ∧ SR s.heap s'.heap) ∧
        ∀ E : Env, Q' (.exc cl msg rv) { s' with env := E }) := by
    intro i hi s v ⟨E, F, m, hF, hr, hm, hx, hy, hc, hmi, hJs⟩ hus hR
    obtain ⟨p, x0, x1, rfl, hp⟩ := hR2 _ _ _ hR
    have hJ1 : J i m { env := E.set "%x" (.ref "Array" p), out := s.out, heap := s.heap, frames := F } := hJe _ _ _ _ hJs
    have hm1 : List.lookup blockMarker (E.set "%x" (.ref "Array" p)) = some (.bool true) := by
      rw [lookup_set_ne _ _ (by decide)]; exact hm
    have hr1 : (E.set "%x" (.ref "Array" p)).lookup "%r" = .int m := by
      rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hr)]
    rcases hY i hi m _ p x0 x1 hJ1 hus hR hp with ⟨v', s2, hY2, he2, hu2, hsr2, hJ2⟩ | ⟨d, w, s2, hY2, hd, hB2, hQ⟩ |
      ⟨cl, msg, rv, s2, hY2, hX2, hQ⟩
    · left
      simp at he2
      by_cases ht : v'.truthy = true
      · have hf1 : Fits c.mode ((m : Int) + 1) := by exact_mod_cast hfit (m + 1) (by omega)
        refine ⟨.int (m + 1), St.mk s.env s2.out s2.heap
          (restoreVars E [enumX, enumY, cmpVar] ((E.set "%x" (.ref "Array" p)).set "%r" (.int (m + 1))) :: s2.frames),
          ?_, rfl, hu2, hsr2, ?_⟩
        · subst hYB
          rw [yieldBlkO_cons hF]
          simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, hr1,
            blockGivenM_run, hm1, arraySendO_get0 (p := p) (x0 := x0) (x1 := x1), arraySendO_get1 (p := p) (x0 := x0) (x1 := x1),
            hp, yieldM, yieldO, hY2, dispatch_array, he2, ht, evalBinOp_add hf1]
        · refine ⟨restoreVars E [enumX, enumY, cmpVar] ((E.set "%x" (.ref "Array" p)).set "%r" (.int (m + 1))), s2.frames,
            m + 1, rfl, ?_, ?_, ?_, ?_, ?_, by omega, ?_⟩
          all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
          · rw [lookup_set_self]; push_cast; rfl
          · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
          · simp
          · simp
          · simp
          · have := hJe _ _ _ s.env hJ2
            simpa [ht] using this
      · have hf : v'.truthy = false := by simpa using ht
        refine ⟨.nil, St.mk s.env s2.out s2.heap
          (restoreVars E [enumX, enumY, cmpVar] (E.set "%x" (.ref "Array" p)) :: s2.frames), ?_, rfl, hu2, hsr2, ?_⟩
        · subst hYB
          rw [yieldBlkO_cons hF]
          simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, hr1,
            blockGivenM_run, hm1, arraySendO_get0 (p := p) (x0 := x0) (x1 := x1), arraySendO_get1 (p := p) (x0 := x0) (x1 := x1),
            hp, yieldM, yieldO, hY2, dispatch_array, he2, hf]
        · refine ⟨restoreVars E [enumX, enumY, cmpVar] (E.set "%x" (.ref "Array" p)), s2.frames,
            m, rfl, ?_, ?_, ?_, ?_, ?_, by omega, ?_⟩
          all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
          · simp [lookup_set_ne, hr]
          · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
          · simp
          · simp
          · simp
          · have := hJe _ _ _ s.env hJ2
            simpa [hf] using this
    · right; left
      refine ⟨d, w, { s2 with env := s.env, frames := restoreVars E [enumX, enumY, cmpVar] s2.env :: s2.frames }, ?_,
        by simp [S0]; omega, hB2, fun E' => ⟨fun E'' => by simpa using hQ E'', .inr ⟨d, w, rfl, hd⟩⟩⟩
      subst hYB
      rw [yieldBlkO_cons hF]
      simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
        blockGivenM_run, hm1, arraySendO_get0 (p := p) (x0 := x0) (x1 := x1), arraySendO_get1 (p := p) (x0 := x0) (x1 := x1),
        hp, yieldM, yieldO, hY2, dispatch_array]
    · right; right
      refine ⟨cl, msg, rv, { s2 with env := s.env, frames := restoreVars E [enumX, enumY, cmpVar] s2.env :: s2.frames }, ?_,
        hX2, fun E' => ⟨fun E'' => by simpa using hQ E'', .inl ⟨cl, msg, rv, rfl⟩⟩⟩
      subst hYB
      rw [yieldBlkO_cons hF]
      simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
        blockGivenM_run, hm1, arraySendO_get0 (p := p) (x0 := x0) (x1 := x1), arraySendO_get1 (p := p) (x0 := x0) (x1 := x1),
        hp, yieldM, yieldO, hY2, dispatch_array]
  obtain ⟨r, s', hrun, hcase⟩ := hpack YB S0 J' Q' (hP _ rfl) (HeapUpd.refl _ _) hSR0 hJ'e hJ'T hQ'T
      (fun i s ⟨_, F, m, _, _, _, _, _, _, _, hJ⟩ => hG i m { s with frames := F } hJ) hJ'0 hstep
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  rcases hcase with ⟨v', rfl, he', hu, hsr, E, F, m, hF, hr, hm, hx, hy, hc, hmn, hJn⟩ | ⟨e, rfl, ⟨hQ, he⟩, hB, hX⟩
  · have hcb := callBlockO_ok (st := St.mk E1 st.out st.heap st.frames) hrun hF
    erw [hcb]
    simp only [hr]
    refine ⟨_, _, rfl, .inl ⟨m, rfl, rfl, hu, hsr, ?_⟩⟩
    have := hJe _ _ _ st.env hJn
    simpa using this
  · rcases he with ⟨cl, msg, rv, rfl⟩ | ⟨d, w, rfl, hd⟩
    · have hcb := callBlockO_exc (st := St.mk E1 st.out st.heap st.frames) hrun
      erw [hcb]
      simp only [excFix_exc]
      refine ⟨_, _, rfl, .inr (.inl ⟨cl, msg, rv, rfl, ?_, fun hx => hX hx cl msg rv rfl⟩)⟩
      simpa [popFrameSt] using hQ (s'.frames.headD E1)
    · have hcb := callBlockO_brkOut_ne (st := St.mk E1 st.out st.heap st.frames) hrun (Nat.ne_of_lt hd)
      erw [hcb]
      refine ⟨_, _, rfl, .inr (.inr ⟨d, w, rfl, hd, ?_, fun hb => hB hb d w rfl⟩)⟩
      simpa [popFrameSt] using hQ (s'.frames.headD E1)

/-- **値を2つ渡す Enumerator の `count { ... }` の一般の仕様**: 番地 `a` の Enumerator が値を2つ渡すメソッドを覚えていて（`ValsTwo`）、
`%each_pack` が、ブロックが番地 `W0` を書き換えてよく、`break` か例外で抜けてよい形で `n` 個の値を順に渡し、回しているあいだだけ
番地 `T` を書き換えるとする（`ChunkStopsET`）。不変条件 `J` は `T` の番地の書き換えで、`Q` は長さを変えない `T` の書き換えで崩れないこと。
渡す値はどれも2要素の配列で（`hR2`）、`count` はそれを分けて `yield(x0, x1)` でブロック `Y` に渡す。`i` 回目のブロックは、値 `v'` を返して
不変条件 `J i m`（`m` はそれまでの truthy の数）を `J (i + 1) (v' が truthy なら m + 1、でなければ m)` に進めるか、例外で抜けて `Q` を
満たす（`Q` はローカル変数によらない）とする。このとき `count { ... }` は、ブロックがどれも値を返せば truthy の数 `m` を返して `J n m`、
例外で抜ければ同じ例外で止まって `Q` を満たす。数える途中の値は整数のモードに収まるとする（`hfit`）。ブロックは `break` で
抜けてもよく（`d` は呼び出し元より外の深さ）、そのとき `count` も同じ `break` で止まって `Q` を満たす。`%each_pack` が `break` で
抜けたあとも `T` を戻すなら（`ChunkStopsETB` の `B`）、止まったときのヒープは `h` から `W0` だけを書き換えたもの
（docs/decisions/2026-12-09-map-select-break.md）。
例外についても同じ（`ChunkStopsETX` の `X`。docs/decisions/2026-12-09-tmp-write-exc-restore.md）。
`enumr_count_twoTXSG` の `G` が自明な系。 -/
theorem enumr_count_twoTXS {B X : Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    {W0 T : Nat → Prop} {SR TR : Heap → Heap → Prop} {P : St → Prop}
    (hms : NoDef ms "Enumerator#count&") (hvt : ValsTwo h a) (hP : ∀ s : St, s.heap = h → P s)
    (hSR0 : SR h h) (hpack : ChunkStopsETXS B X W0 T SR TR
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P h n R)
    (hR2 : ∀ i H v, R i H v → ∃ p x0 x1, v = .ref "Array" p ∧ arrGet H p = some [x0, x1])
    (hfit : ∀ j : Nat, j ≤ n → Fits c.mode (j : Int))
    (Y : Blk) (st : St) (J : Nat → Nat → St → Prop) (Q : Error → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i m s (e : Env), J i m s → J i m { s with env := e })
    (hJT : ∀ i m s (H : Heap), J i m s → HeapUpd T s.heap H → TR s.heap H → J i m { s with heap := H })
    (hQT : ∀ e s (H : Heap), Q e s → HeapUpd T s.heap H → TR s.heap H → H.length = s.heap.length → Q e { s with heap := H })
    (hJ0 : J 0 0 st)
    (hY : ∀ i (_ : i < n) m s p x0 x1, J i m s → HeapUpd (fun j => W0 j ∨ T j) h s.heap → R i s.heap (.ref "Array" p) →
      arrGet s.heap p = some [x0, x1] →
      (∃ v' s', Y [x0, x1] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧ SR s.heap s'.heap ∧
        J (i + 1) (if v'.truthy then m + 1 else m) s') ∨
      (∃ d w s', Y [x0, x1] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ (B → HeapUpd W0 s.heap s'.heap ∧ SR s.heap s'.heap) ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl msg rv s', Y [x0, x1] s = (.error (.exc cl msg rv), s') ∧ (X → HeapUpd W0 s.heap s'.heap ∧ SR s.heap s'.heap) ∧
        ∀ E : Env, Q (.exc cl msg rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) (blockName "Enumerator#count") [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ m : Nat, r = .ok (.int m) ∧ s'.env = st.env ∧ HeapUpd W0 h s'.heap ∧ SR h s'.heap ∧ J n m s') ∨
        (∃ cl msg rv, r = .error (.exc cl msg rv) ∧ Q (.exc cl msg rv) s' ∧ (X → HeapUpd W0 h s'.heap ∧ SR h s'.heap)) ∨
        (∃ d w, r = .error (.brkOut d w) ∧ d < st.frames.length ∧ Q (.brkOut d w) s' ∧
          (B → HeapUpd W0 h s'.heap ∧ SR h s'.heap))) :=
  enumr_count_twoTXSG (G := fun _ _ => True) hms hvt hP hSR0 (chunkStopsETXSG_of_ETXS hpack) hR2 hfit Y st J Q hst hJe hJT hQT (fun _ _ _ _ => trivial) hJ0 hY

/-- **`enumr_count_twoTXS` の、ブロックと呼び出しが保つ関係 `SR` と、`J`・`Q` が崩れなくてよい書き換えを絞る関係 `TR` が
自明な形**（`ChunkStopsETX`。`chunkStopsETXS_of_ETX`）。 -/
theorem enumr_count_twoTX {B X : Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    {W0 T : Nat → Prop} {P : St → Prop}
    (hms : NoDef ms "Enumerator#count&") (hvt : ValsTwo h a) (hP : ∀ s : St, s.heap = h → P s)
    (hpack : ChunkStopsETX B X W0 T
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P h n R)
    (hR2 : ∀ i H v, R i H v → ∃ p x0 x1, v = .ref "Array" p ∧ arrGet H p = some [x0, x1])
    (hfit : ∀ j : Nat, j ≤ n → Fits c.mode (j : Int))
    (Y : Blk) (st : St) (J : Nat → Nat → St → Prop) (Q : Error → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i m s (e : Env), J i m s → J i m { s with env := e })
    (hJT : ∀ i m s (H : Heap), J i m s → HeapUpd T s.heap H → J i m { s with heap := H })
    (hQT : ∀ e s (H : Heap), Q e s → HeapUpd T s.heap H → H.length = s.heap.length → Q e { s with heap := H })
    (hJ0 : J 0 0 st)
    (hY : ∀ i (_ : i < n) m s p x0 x1, J i m s → HeapUpd (fun j => W0 j ∨ T j) h s.heap → R i s.heap (.ref "Array" p) →
      arrGet s.heap p = some [x0, x1] →
      (∃ v' s', Y [x0, x1] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧
        J (i + 1) (if v'.truthy then m + 1 else m) s') ∨
      (∃ d w s', Y [x0, x1] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ (B → HeapUpd W0 s.heap s'.heap) ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl msg rv s', Y [x0, x1] s = (.error (.exc cl msg rv), s') ∧ (X → HeapUpd W0 s.heap s'.heap) ∧
        ∀ E : Env, Q (.exc cl msg rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) (blockName "Enumerator#count") [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ m : Nat, r = .ok (.int m) ∧ s'.env = st.env ∧ HeapUpd W0 h s'.heap ∧ J n m s') ∨
        (∃ cl msg rv, r = .error (.exc cl msg rv) ∧ Q (.exc cl msg rv) s' ∧ (X → HeapUpd W0 h s'.heap)) ∨
        (∃ d w, r = .error (.brkOut d w) ∧ d < st.frames.length ∧ Q (.brkOut d w) s' ∧ (B → HeapUpd W0 h s'.heap))) := by
  obtain ⟨r, s', hrun, hcase⟩ := enumr_count_twoTXS (SR := fun _ _ => True) (TR := fun _ _ => True) hms hvt hP trivial
    (chunkStopsETXS_of_ETX hpack) hR2 hfit Y st J Q hst hJe (fun i m s H hJ hu _ => hJT i m s H hJ hu)
    (fun e s H hQ hu _ hl => hQT e s H hQ hu hl) hJ0
    (fun i hi m s p x0 x1 hJ hu hR hp => (hY i hi m s p x0 x1 hJ hu hR hp).imp
      (fun ⟨v', s', a1, a2, a3, a4⟩ => ⟨v', s', a1, a2, a3, trivial, a4⟩)
      (Or.imp (fun ⟨d, w, s', a1, a2, a3, a4⟩ => ⟨d, w, s', a1, a2, fun hb => ⟨a3 hb, trivial⟩, a4⟩)
        (fun ⟨cl, msg, rv, s', a1, a2, a3⟩ => ⟨cl, msg, rv, s', a1, fun hx => ⟨a2 hx, trivial⟩, a3⟩)))
  refine ⟨r, s', hrun, ?_⟩
  rcases hcase with ⟨m, a1, a2, a3, -, a5⟩ | ⟨cl, msg, rv, a1, a2, a3⟩ | ⟨d, w, a1, a2, a3, a4⟩
  · exact .inl ⟨m, a1, a2, a3, a5⟩
  · exact .inr (.inl ⟨cl, msg, rv, a1, a2, fun hx => (a3 hx).1⟩)
  · exact .inr (.inr ⟨d, w, a1, a2, a3, fun hb => (a4 hb).1⟩)


/-- **`enumr_count_twoTX` の `X` が偽の場合**（`break` のあとだけ `T` が戻る形。`chunkStopsETX_of_B`）。 -/
theorem enumr_count_twoTB {B : Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    {W0 T : Nat → Prop} {P : St → Prop}
    (hms : NoDef ms "Enumerator#count&") (hvt : ValsTwo h a) (hP : ∀ s : St, s.heap = h → P s)
    (hpack : ChunkStopsETB B W0 T
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P h n R)
    (hR2 : ∀ i H v, R i H v → ∃ p x0 x1, v = .ref "Array" p ∧ arrGet H p = some [x0, x1])
    (hfit : ∀ j : Nat, j ≤ n → Fits c.mode (j : Int))
    (Y : Blk) (st : St) (J : Nat → Nat → St → Prop) (Q : Error → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i m s (e : Env), J i m s → J i m { s with env := e })
    (hJT : ∀ i m s (H : Heap), J i m s → HeapUpd T s.heap H → J i m { s with heap := H })
    (hQT : ∀ e s (H : Heap), Q e s → HeapUpd T s.heap H → H.length = s.heap.length → Q e { s with heap := H })
    (hJ0 : J 0 0 st)
    (hY : ∀ i (_ : i < n) m s p x0 x1, J i m s → HeapUpd (fun j => W0 j ∨ T j) h s.heap → R i s.heap (.ref "Array" p) →
      arrGet s.heap p = some [x0, x1] →
      (∃ v' s', Y [x0, x1] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧
        J (i + 1) (if v'.truthy then m + 1 else m) s') ∨
      (∃ d w s', Y [x0, x1] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ (B → HeapUpd W0 s.heap s'.heap) ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl msg rv s', Y [x0, x1] s = (.error (.exc cl msg rv), s') ∧ ∀ E : Env, Q (.exc cl msg rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) (blockName "Enumerator#count") [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ m : Nat, r = .ok (.int m) ∧ s'.env = st.env ∧ HeapUpd W0 h s'.heap ∧ J n m s') ∨
        (∃ cl msg rv, r = .error (.exc cl msg rv) ∧ Q (.exc cl msg rv) s') ∨
        (∃ d w, r = .error (.brkOut d w) ∧ d < st.frames.length ∧ Q (.brkOut d w) s' ∧ (B → HeapUpd W0 h s'.heap))) := by
  obtain ⟨r, s', hrun, hc⟩ := enumr_count_twoTX (X := False) hms hvt hP (chunkStopsETX_of_B hpack) hR2 hfit Y st J Q hst hJe hJT hQT hJ0
    (fun i hi m s p x0 x1 hJ hu hR hp => (hY i hi m s p x0 x1 hJ hu hR hp).imp id (Or.imp id
      (fun ⟨cl, msg, rv, s', h1, hQ⟩ => ⟨cl, msg, rv, s', h1, False.elim, hQ⟩)))
  exact ⟨r, s', hrun, hc.imp id (Or.imp (fun ⟨cl, msg, rv, h1, hQ, _⟩ => ⟨cl, msg, rv, h1, hQ⟩) id)⟩

/-- **値を2つ渡す Enumerator の `count { ... }` の一般の仕様**: `enumr_count_twoTB` の `B` が偽で、ブロックが `break` で抜けない形。
`%each_pack` は回しているあいだだけ番地 `T` を書き換えてよい（`ChunkStopsET`）。 -/
theorem enumr_count_twoT {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    {W0 T : Nat → Prop} {P : St → Prop}
    (hms : NoDef ms "Enumerator#count&") (hvt : ValsTwo h a) (hP : ∀ s : St, s.heap = h → P s)
    (hpack : ChunkStopsET W0 T
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P h n R)
    (hR2 : ∀ i H v, R i H v → ∃ p x0 x1, v = .ref "Array" p ∧ arrGet H p = some [x0, x1])
    (hfit : ∀ j : Nat, j ≤ n → Fits c.mode (j : Int))
    (Y : Blk) (st : St) (J : Nat → Nat → St → Prop) (Q : Error → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i m s (e : Env), J i m s → J i m { s with env := e })
    (hJT : ∀ i m s (H : Heap), J i m s → HeapUpd T s.heap H → J i m { s with heap := H })
    (hQT : ∀ e s (H : Heap), Q e s → HeapUpd T s.heap H → H.length = s.heap.length → Q e { s with heap := H })
    (hJ0 : J 0 0 st)
    (hY : ∀ i (_ : i < n) m s p x0 x1, J i m s → HeapUpd (fun j => W0 j ∨ T j) h s.heap → R i s.heap (.ref "Array" p) →
      arrGet s.heap p = some [x0, x1] →
      (∃ v' s', Y [x0, x1] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧
        J (i + 1) (if v'.truthy then m + 1 else m) s') ∨
      (∃ cl msg rv s', Y [x0, x1] s = (.error (.exc cl msg rv), s') ∧ ∀ E : Env, Q (.exc cl msg rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) (blockName "Enumerator#count") [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ m : Nat, r = .ok (.int m) ∧ s'.env = st.env ∧ HeapUpd W0 h s'.heap ∧ J n m s') ∨
        (∃ cl msg rv, r = .error (.exc cl msg rv) ∧ Q (.exc cl msg rv) s')) := by
  obtain ⟨r, s', hrun, hc⟩ := enumr_count_twoTB (B := False)
    (Q := fun e s => (∃ cl m rv, e = .exc cl m rv) ∧ Q e s) hms hvt hP (chunkStopsETB_of_ET hpack) hR2 hfit Y st J
    hst hJe hJT (fun e s H hQ hu hl => ⟨hQ.1, hQT e s H hQ.2 hu hl⟩) hJ0
    (fun i hi m s p x0 x1 hJ hu hR hp => (hY i hi m s p x0 x1 hJ hu hR hp).imp id
      (fun ⟨cl, msg, rv, s', h1, hQ⟩ => .inr ⟨cl, msg, rv, s', h1, fun E => ⟨⟨cl, msg, rv, rfl⟩, hQ E⟩⟩))
  refine ⟨r, s', hrun, ?_⟩
  rcases hc with hc | ⟨cl, msg, rv, h1, _, hQ⟩ | ⟨d, w, _, _, ⟨⟨_, _, _, he⟩, _⟩, _⟩
  · exact .inl hc
  · exact .inr ⟨cl, msg, rv, h1, hQ⟩
  · cases he

/-- **値を2つ渡す Enumerator の `count { ... }` の一般の仕様（回しているあいだに書き換える番地がない形）**: `enumr_count_twoT` の
`T` が空の場合（`chunkStopsET_of_E`）。 -/
theorem enumr_count_two {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    {W0 : Nat → Prop} {P : St → Prop}
    (hms : NoDef ms "Enumerator#count&") (hvt : ValsTwo h a) (hP : ∀ s : St, s.heap = h → P s)
    (hpack : ChunkStopsE W0
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P h n R)
    (hR2 : ∀ i H v, R i H v → ∃ p x0 x1, v = .ref "Array" p ∧ arrGet H p = some [x0, x1])
    (hfit : ∀ j : Nat, j ≤ n → Fits c.mode (j : Int))
    (Y : Blk) (st : St) (J : Nat → Nat → St → Prop) (Q : Error → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i m s (e : Env), J i m s → J i m { s with env := e })
    (hJh : ∀ i m s (t : Heap), J i m s → J i m { s with heap := s.heap ++ t })
    (hJ0 : J 0 0 st)
    (hY : ∀ i (_ : i < n) m s p x0 x1, J i m s → HeapUpd W0 h s.heap → R i s.heap (.ref "Array" p) →
      arrGet s.heap p = some [x0, x1] →
      (∃ v' s', Y [x0, x1] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧
        J (i + 1) (if v'.truthy then m + 1 else m) s') ∨
      (∃ cl msg rv s', Y [x0, x1] s = (.error (.exc cl msg rv), s') ∧ ∀ E : Env, Q (.exc cl msg rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) (blockName "Enumerator#count") [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ m : Nat, r = .ok (.int m) ∧ s'.env = st.env ∧ HeapUpd W0 h s'.heap ∧ J n m s') ∨
        (∃ cl msg rv, r = .error (.exc cl msg rv) ∧ Q (.exc cl msg rv) s')) :=
  enumr_count_twoT (T := fun _ => False) hms hvt hP (chunkStopsET_of_E hpack) hR2 hfit Y st J Q hst hJe
    (fun i m s H hJ hu => by obtain ⟨t, rfl⟩ := heapUpd_false_iff.1 hu; exact hJh i m s t hJ)
    (fun e s H hQ hu hl => by
      obtain ⟨t, rfl⟩ := heapUpd_false_iff.1 hu
      obtain rfl : t = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
      simpa using hQ) hJ0
    (fun i hi m s p x0 x1 hJ hu => hY i hi m s p x0 x1 hJ (hu.mono fun _ h => h.elim id False.elim))

end SpinelSem
