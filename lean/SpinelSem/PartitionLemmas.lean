import SpinelSem.EnumrCallLemmas
import SpinelSem.SliceMapLemmas

/-!
# Enumerator の `partition`・`take_while`

docs/decisions/2026-12-03-enumr-partition.md。Enumerator の `partition`・`take_while` は、Enumerable の本体の `each` を
`%each_pack` にしたもの。`%each_pack` の前提の形（`ChunkYieldsW`・`PackStopsW`）と、`partition` が書き換えてよい番地 `PartW` は
`YieldProtocol.lean` にある。

- `enumr_partition_yieldsW`: **`partition` の一般の仕様**。`%each_pack` が結果の2つの配列（番地 `h.length` と `h.length + 1`）を
  書き換えてよい形で値を順に渡すなら（`ChunkYieldsW`）、ブロックの値が truthy なものと、そうでないものを順に集めた2つの配列の組
  `[truthy なもの, そうでないもの]` を返す
- `enumr_chunk_partition`・`enumr_slice_partition`: `chunk`・`chunk_while`・`slice_when` の Enumerator の場合（`%each_pack` の仕様は
  `ChunkEachLemmas.lean` の `enumr_chunk_packP`、`SliceEachLemmas.lean` の `enumr_slice_packP`）
- `enumr_take_while_stopsW`: **`take_while` の一般の仕様**。`%each_pack` が、書き換えてよい番地つきで、ブロックが `break` で抜けて
  よい形（`PackStopsW`）なら、ブロックの値が truthy なあいだ値を集め、truthy でない値で止まる
- `arr_packStopsW`・`range_packStopsW`・`enumr_arr_take_while`・`enumr_range_take_while`: 配列・Range の `each` の Enumerator の場合
-/

namespace SpinelSem


/-! ## `partition` -/

/-- Enumerator の `partition` の本体（Enumerable の `partition` の `each` を `%each_pack` にしたもの）。 -/
def enumrPartitionBody : Expr :=
  enumNeedBlockE "partition" (.seq (.assign enumS (.arr [])) (.seq (.seq (.assign enumR (.arr []))
    (.seq (.sendBlock .self "%each_pack" [] [enumX] [enumX, enumY, cmpVar]
      (.ite (.yield [.var enumX]) (enumPushE enumR (.var enumX)) (enumPushE enumS (.var enumX)))) (.var enumR)))
    (.arr [.var enumR, .var enumS])))

theorem builtinEnumTarget_enumrPartition :
    builtinEnumTarget? "Enumerator#partition&" =
      some (enumMethod "Enumerator" "partition" [] [] enumrPartitionBody, true) := by
  kernel_rfl

/-- **Enumerator の `partition` の一般の仕様（2つの終わり方をまとめた形）**: `enumr_partition_yieldsW`（`%each_pack` が正常に終わる）と `enumr_partition_errW`
（`%each_pack` が `n` 個を渡したあと例外で止まる）を1つにまとめたもの。メソッドを開くところとブロック1回ぶんの議論は2つの場合で同じなので、
証明を共有する。`pack` は Enumerator の `%each_pack` の呼び出し（`hpk`）。前提の意味は `enumr_partition_yieldsW` の説明を見る。 -/
theorem enumr_partition_endW {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#partition&")
    {pack : Blk → St → Outcome Value}
    (hpk : pack = fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s)
    (Y : Blk) (st : St) (J : Nat → List Value → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i ts fs s (e : Env), J i ts fs s → J i ts fs { s with env := e })
    (hJh : ∀ i ts fs s (t : Heap), J i ts fs s → J i ts fs { s with heap := s.heap ++ t })
    (hJq : ∀ i ts fs s j (o : HeapObj), PartW h j → J i ts fs s → J i ts fs { s with heap := s.heap.set j o })
    (hJ0 : J 0 [] [] st)
    (hY : ∀ i (_ : i < n) ts fs s v, J i ts fs s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length + 1 < s.heap.length → R i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        J (i + 1) (if v'.truthy then ts ++ [v] else ts) (if v'.truthy then fs else fs ++ [v]) s') :
    (ChunkYieldsW (PartW h) pack (fun _ => True) (h ++ [.arr [], .arr []]) n R →
      ∃ p ts fs s', table ms (k + 5) (blockName "Enumerator#partition") [.ref "Enumerator" a] { c with blk := some Y } st =
          (.ok (.ref "Array" p), s') ∧
        s'.env = st.env ∧ h.length + 2 ≤ p ∧
        arrGet s'.heap p = some [.ref "Array" (h.length + 1), .ref "Array" h.length] ∧
        arrGet s'.heap (h.length + 1) = some ts ∧ arrGet s'.heap h.length = some fs ∧ ts.length + fs.length = n ∧
        HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ J n ts fs s') ∧
    (∀ (cl m : String) (rv : Value), ChunkErrW (PartW h) pack (fun _ => True) (h ++ [.arr [], .arr []]) n R (.exc cl m rv) →
      ∃ s', table ms (k + 5) (blockName "Enumerator#partition") [.ref "Enumerator" a] { c with blk := some Y } st =
          (.error (.exc cl m rv), s') ∧
        HeapUpd (fun j => h.length ≤ j) h s'.heap ∧
        ∃ (ts fs : List Value) (e : Env) (F : List Env), J n ts fs { s' with env := e, frames := F }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : enumrPartitionBody.hasProcRet = false := by decide
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrPartition]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod]
  simp [enumrPartitionBody, enumNeedBlockE, denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, arrLit, allocO,
    enumPushE, Methods.find?, Expr.hasProcRet, Expr.hasProcRetList,
    withHomeO, selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, Env.lookup, catchRetO, enumR, enumS, outOfModelE, bindO]
  subst hst
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  generalize hYB : yieldBlkO _ _ _ = YB
  let q := st.heap.length
  let E1 : Env := [("%r", Value.ref "Array" (q + 1)), ("%s", Value.ref "Array" q), ("%block", Value.bool true),
    ("self", Value.ref "Enumerator" a)]
  let J' : Nat → St → Prop := fun i s => ∃ E F ts fs, s.frames = E :: F ∧
    List.lookup "%r" E = some (.ref "Array" (q + 1)) ∧ List.lookup "%s" E = some (.ref "Array" q) ∧
    List.lookup blockMarker E = some (.bool true) ∧
    List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none ∧
    ts.length + fs.length = i ∧ arrGet s.heap (q + 1) = some ts ∧ arrGet s.heap q = some fs ∧
    J i ts fs { s with frames := F }
  have hJ'0 : J' 0 (St.mk E1 st.out (st.heap ++ [HeapObj.arr [], HeapObj.arr []]) (E1 :: st.frames)) := by
    refine ⟨E1, st.frames, [], [], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [arrGet, q], by simp [arrGet, q], ?_⟩
    have := hJe _ _ _ _ E1 (hJh _ _ _ _ [HeapObj.arr [], HeapObj.arr []] hJ0)
    simpa using this
  subst hpk
  refine ⟨fun hpack => ?_, fun cl m rv hpack => ?_⟩
  all_goals
    have hres := hpack YB
      (St.mk E1 st.out (st.heap ++ [HeapObj.arr [], HeapObj.arr []]) (E1 :: st.frames)) J' trivial (HeapUpd.refl _ _)
      (fun i s e ⟨E, F, ts, fs, hF, h1, h2, h3, h4, h5, h6, h7, h8, h9, hJ⟩ =>
        ⟨E, F, ts, fs, hF, h1, h2, h3, h4, h5, h6, h7, h8, h9, hJe _ _ _ _ e hJ⟩)
      (fun i s t ⟨E, F, ts, fs, hF, h1, h2, h3, h4, h5, h6, h7, h8, h9, hJ⟩ =>
        ⟨E, F, ts, fs, hF, h1, h2, h3, h4, h5, h6, h7, arrGet_append_list h8 t, arrGet_append_list h9 t, hJh _ _ _ _ t hJ⟩)
      hJ'0 (by
        intro i hi s v ⟨E, F, ts, fs, hF, hr, hs, hm, hx, hy, hc, hvl, hta, hfa, hJs⟩ hus hR
        subst hYB
        have hus' : HeapUpd (fun j => st.heap.length ≤ j) st.heap s.heap :=
          HeapUpd.mono (fun j (hj : PartW st.heap j) => by rcases hj with hj | hj <;> omega)
            ((HeapUpd.append _ _ _).trans hus)
        have hJ1 : J i ts fs { env := E.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ _ _ hJs
        obtain ⟨v', s2, hY2, he2, ⟨t, ht⟩, hJ2⟩ := hY i hi ts fs _ v hJ1 hus' (arrGet_lt hta) hR
        have hm1 : List.lookup blockMarker (E.set "%x" v) = some (.bool true) := by
          rw [lookup_set_ne _ _ (by decide)]; exact hm
        have hr1 : (E.set "%x" v).lookup "%r" = .ref "Array" (q + 1) := by
          rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hr)]
        have hs1 : (E.set "%x" v).lookup "%s" = .ref "Array" q := by
          rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hs)]
        have ht2 : arrGet s2.heap (q + 1) = some ts := by rw [ht]; exact arrGet_append_list hta _
        have hf2 : arrGet s2.heap q = some fs := by rw [ht]; exact arrGet_append_list hfa _
        have htl : q + 1 < s2.heap.length := arrGet_lt ht2
        have hfl : q < s2.heap.length := arrGet_lt hf2
        simp at he2
        by_cases hv' : v'.truthy = true
        · have hpush : arraySendO c.mode (q + 1) "<<" [v] s2 =
              (.ok (.ref "Array" (q + 1)), { s2 with heap := s2.heap.set (q + 1) (.arr (ts ++ [v])) }) := by
            simp [arraySendO, ht2, St.setHeap]
          refine ⟨.ref "Array" (q + 1), St.mk s.env s2.out (s2.heap.set (q + 1) (.arr (ts ++ [v])))
            (restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v) :: s2.frames), ?_, rfl, ?_, ?_⟩
          · rw [yieldBlkO_cons hF]
            simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, hr1,
              yieldM, yieldO, hm1, hY2, hv', he2, Env.lookup_set_self, dispatch_array, hpush]
          · rw [ht]
            exact (HeapUpd.append _ _ _).trans (HeapUpd.set (W := PartW st.heap) (Or.inr rfl) _)
          · simp only [hv', ite_true] at hJ2
            refine ⟨restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v), s2.frames, ts ++ [v], fs, rfl, ?_, ?_, ?_, ?_, ?_,
              ?_, by simp; omega, arrGet_set_self htl _, by rw [arrGet_set_ne (by omega)]; exact hf2, ?_⟩
            all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
            · simp [lookup_set_ne, hr]
            · simp [lookup_set_ne, hs]
            · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
            · simp
            · simp
            · simp
            · have := hJe _ _ _ _ s.env (hJq _ _ _ _ (q + 1) (.arr (ts ++ [v])) (Or.inr rfl) hJ2)
              simpa using this
        · have hpush : arraySendO c.mode q "<<" [v] s2 =
              (.ok (.ref "Array" q), { s2 with heap := s2.heap.set q (.arr (fs ++ [v])) }) := by
            simp [arraySendO, hf2, St.setHeap]
          refine ⟨.ref "Array" q, St.mk s.env s2.out (s2.heap.set q (.arr (fs ++ [v])))
            (restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v) :: s2.frames), ?_, rfl, ?_, ?_⟩
          · rw [yieldBlkO_cons hF]
            simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, hs1,
              yieldM, yieldO, hm1, hY2, hv', he2, Env.lookup_set_self, dispatch_array, hpush]
          · rw [ht]
            exact (HeapUpd.append _ _ _).trans (HeapUpd.set (W := PartW st.heap) (Or.inl rfl) _)
          · simp only [hv'] at hJ2
            refine ⟨restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v), s2.frames, ts, fs ++ [v], rfl, ?_, ?_, ?_, ?_, ?_,
              ?_, by simp; omega, by rw [arrGet_set_ne (by omega)]; exact ht2, arrGet_set_self hfl _, ?_⟩
            all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
            · simp [lookup_set_ne, hr]
            · simp [lookup_set_ne, hs]
            · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
            · simp
            · simp
            · simp
            · have := hJe _ _ _ _ s.env (hJq _ _ _ _ q (.arr (fs ++ [v])) (Or.inl rfl) hJ2)
              simpa using this)
  · obtain ⟨r, s', hrun, he', hu, E, F, ts, fs, hF, hr, hs, hm, hx, hy, hc, hvl, hta, hfa, hJn⟩ := hres
    have hcb := callBlockO_ok (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr [], HeapObj.arr []]) st.frames) hrun hF
    simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
    erw [hcb]
    simp [denoteArgs_cons, denoteArgs_nil, denote, rubym, var, Env.lookup_of_lookup hr, Env.lookup_of_lookup hs]
    have hl := hu.1
    simp at hl
    refine ⟨_, ts, fs, _, ⟨rfl, rfl⟩, rfl, by omega, by simp [arrGet, q], arrGet_append_list hta _, arrGet_append_list hfa _,
      hvl, ?_, ?_⟩
    · exact (HeapUpd.mono (fun j (hj : PartW st.heap j) => by rcases hj with hj | hj <;> omega)
        ((HeapUpd.append _ _ _).trans hu)).trans (HeapUpd.append _ _ _)
    · have := hJe _ _ _ _ st.env (hJh _ _ _ _ [HeapObj.arr [Value.ref "Array" (q + 1), Value.ref "Array" q]] hJn)
      simpa using this
  · obtain ⟨s', hrun, hu, e, F', E, F, ts, fs, hF, hr, hs, hm, hx, hy, hc, hvl, hta, hfa, hJn⟩ := hres
    have hcb := callBlockO_exc (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr [], HeapObj.arr []]) st.frames) hrun
    simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
    erw [hcb]
    simp [excFix_exc]
    refine ⟨?_, ts, fs, e, F, by simpa [popFrameSt] using hJn⟩
    simpa [popFrameSt] using
      HeapUpd.mono (fun j (hj : PartW st.heap j) => by rcases hj with hj | hj <;> omega) ((HeapUpd.append _ _ _).trans hu)

/-- **Enumerator の `partition` の一般の仕様**: 番地 `a` の Enumerator の `%each_pack` が、結果の2つの配列（番地 `h.length` と
`h.length + 1`）を書き換えてよい形で `n` 個の値を順に渡すなら（`ChunkYieldsW`）、`partition { ... }` は、ブロックの値が truthy な
値の配列 `ts`（番地 `h.length + 1`）と、そうでない値の配列 `fs`（番地 `h.length`）の組 `[ts, fs]` を新しい配列で返す。
ブロックはヒープの末尾に足すだけで、不変条件 `J i ts fs` を、ブロックの値 `v'` が truthy なら `J (i + 1) (ts ++ [v]) fs`、
そうでなければ `J (i + 1) ts (fs ++ [v])` に進めるものとする。 -/
theorem enumr_partition_yieldsW {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#partition&")
    (hpack : ChunkYieldsW (PartW h) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) (h ++ [.arr [], .arr []]) n R)
    (Y : Blk) (st : St) (J : Nat → List Value → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i ts fs s (e : Env), J i ts fs s → J i ts fs { s with env := e })
    (hJh : ∀ i ts fs s (t : Heap), J i ts fs s → J i ts fs { s with heap := s.heap ++ t })
    (hJq : ∀ i ts fs s j (o : HeapObj), PartW h j → J i ts fs s → J i ts fs { s with heap := s.heap.set j o })
    (hJ0 : J 0 [] [] st)
    (hY : ∀ i (_ : i < n) ts fs s v, J i ts fs s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length + 1 < s.heap.length → R i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        J (i + 1) (if v'.truthy then ts ++ [v] else ts) (if v'.truthy then fs else fs ++ [v]) s') :
    ∃ p ts fs s', table ms (k + 5) (blockName "Enumerator#partition") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" p), s') ∧
      s'.env = st.env ∧ h.length + 2 ≤ p ∧
      arrGet s'.heap p = some [.ref "Array" (h.length + 1), .ref "Array" h.length] ∧
      arrGet s'.heap (h.length + 1) = some ts ∧ arrGet s'.heap h.length = some fs ∧ ts.length + fs.length = n ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ J n ts fs s' :=
  (enumr_partition_endW hms rfl Y st J hst hJe hJh hJq hJ0 hY).1 hpack

/-- **`chunk` の Enumerator の `partition`**: 区切り `[キー, 要素の配列]` を順にブロックに渡し、ブロックの値が truthy な区切りと
そうでない区切りに分けた2つの配列の組を返す。 -/
theorem enumr_chunk_partition {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value}
    (hms : NoDef ms "Enumerator#partition&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v)
    (Y : Blk) (st : St) (J : Nat → List Value → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i ts fs s (e : Env), J i ts fs s → J i ts fs { s with env := e })
    (hJh : ∀ i ts fs s (t : Heap), J i ts fs s → J i ts fs { s with heap := s.heap ++ t })
    (hJq : ∀ i ts fs s j (o : HeapObj), PartW h j → J i ts fs s → J i ts fs { s with heap := s.heap.set j o })
    (hJ0 : J 0 [] [] st)
    (hY : ∀ i (_ : i < (chunkRuns (ks.zip ys)).length) ts fs s v, J i ts fs s →
      HeapUpd (fun j => h.length ≤ j) h s.heap → h.length + 1 < s.heap.length →
      runRF (h.length + 2) (chunkRuns (ks.zip ys)) i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        J (i + 1) (if v'.truthy then ts ++ [v] else ts) (if v'.truthy then fs else fs ++ [v]) s') :
    ∃ p ts fs s', table ms (k + 5) (blockName "Enumerator#partition") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" p), s') ∧
      s'.env = st.env ∧ h.length + 2 ≤ p ∧
      arrGet s'.heap p = some [.ref "Array" (h.length + 1), .ref "Array" h.length] ∧
      arrGet s'.heap (h.length + 1) = some ts ∧ arrGet s'.heap h.length = some fs ∧
      ts.length + fs.length = (chunkRuns (ks.zip ys)).length ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ J (chunkRuns (ks.zip ys)).length ts fs s' :=
  enumr_partition_yieldsW hms (enumr_chunk_packP (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hlen hfuel hkey hplain)
    Y st J hst hJe hJh hJq hJ0 hY

/-- `enumr_slice_partition` の、Proc が真偽値以外も返してよい形: 呼び出しの値 `v` は何でもよく、その真偽（`v.truthy`）が `g a x` であればよい。 -/
theorem enumr_slice_partition_v (inv : Bool) {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys : List Value} {g : Value → Value → Bool}
    (hms : NoDef ms "Enumerator#partition&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym (sliceYName inv))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode →
      HeapUpd (fun j => h.length ≤ j) h s.heap →
      ∃ v, table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok v, s) ∧ v.truthy = g a x)
    (Y : Blk) (st : St) (J : Nat → List Value → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i ts fs s (e : Env), J i ts fs s → J i ts fs { s with env := e })
    (hJh : ∀ i ts fs s (t : Heap), J i ts fs s → J i ts fs { s with heap := s.heap ++ t })
    (hJq : ∀ i ts fs s j (o : HeapObj), PartW h j → J i ts fs s → J i ts fs { s with heap := s.heap.set j o })
    (hJ0 : J 0 [] [] st)
    (hY : ∀ i (_ : i < (sliceRuns (sliceCut inv g) ys).length) ts fs s v, J i ts fs s →
      HeapUpd (fun j => h.length ≤ j) h s.heap → h.length + 1 < s.heap.length →
      sliceRF (h.length + 2) (sliceRuns (sliceCut inv g) ys) i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        J (i + 1) (if v'.truthy then ts ++ [v] else ts) (if v'.truthy then fs else fs ++ [v]) s') :
    ∃ p ts fs s', table ms (k + 5) (blockName "Enumerator#partition") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" p), s') ∧
      s'.env = st.env ∧ h.length + 2 ≤ p ∧
      arrGet s'.heap p = some [.ref "Array" (h.length + 1), .ref "Array" h.length] ∧
      arrGet s'.heap (h.length + 1) = some ts ∧ arrGet s'.heap h.length = some fs ∧
      ts.length + fs.length = (sliceRuns (sliceCut inv g) ys).length ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ J (sliceRuns (sliceCut inv g) ys).length ts fs s' :=
  enumr_partition_yieldsW hms (enumr_slice_packP_v inv (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hfuel hcall)
    Y st J hst hJe hJh hJq hJ0 hY

/-- **`chunk_while`・`slice_when` の Enumerator の `partition`**: 区切りの配列を順にブロックに渡し、ブロックの値が truthy な区切りと
そうでない区切りに分けた2つの配列の組を返す。 `enumr_slice_partition_v` の系にした（主張は変えていない）。 -/
theorem enumr_slice_partition (inv : Bool) {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys : List Value} {g : Value → Value → Bool}
    (hms : NoDef ms "Enumerator#partition&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym (sliceYName inv))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode →
      HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok (.bool (g a x)), s))
    (Y : Blk) (st : St) (J : Nat → List Value → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i ts fs s (e : Env), J i ts fs s → J i ts fs { s with env := e })
    (hJh : ∀ i ts fs s (t : Heap), J i ts fs s → J i ts fs { s with heap := s.heap ++ t })
    (hJq : ∀ i ts fs s j (o : HeapObj), PartW h j → J i ts fs s → J i ts fs { s with heap := s.heap.set j o })
    (hJ0 : J 0 [] [] st)
    (hY : ∀ i (_ : i < (sliceRuns (sliceCut inv g) ys).length) ts fs s v, J i ts fs s →
      HeapUpd (fun j => h.length ≤ j) h s.heap → h.length + 1 < s.heap.length →
      sliceRF (h.length + 2) (sliceRuns (sliceCut inv g) ys) i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        J (i + 1) (if v'.truthy then ts ++ [v] else ts) (if v'.truthy then fs else fs ++ [v]) s') :
    ∃ p ts fs s', table ms (k + 5) (blockName "Enumerator#partition") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" p), s') ∧
      s'.env = st.env ∧ h.length + 2 ≤ p ∧
      arrGet s'.heap p = some [.ref "Array" (h.length + 1), .ref "Array" h.length] ∧
      arrGet s'.heap (h.length + 1) = some ts ∧ arrGet s'.heap h.length = some fs ∧
      ts.length + fs.length = (sliceRuns (sliceCut inv g) ys).length ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ J (sliceRuns (sliceCut inv g) ys).length ts fs s' :=
  enumr_slice_partition_v (inv := inv) (ms := ms) (k := k) (a := a) (w := w) (b := b) (p := p) (fs := fs) (c := c) (h := h) (ys := ys) (g := g) (hms := hms) (hms0 := hms0) (hms1 := hms1) (hms2 := hms2) (hf := hf) (hrecv := hrecv) (hmeth := hmeth) (hw := hw) (ha := ha) (hfuel := hfuel) (Y := Y) (st := st) (J := J) (hst := hst) (hJe := hJe) (hJh := hJh) (hJq := hJq) (hJ0 := hJ0) (hY := hY) (hcall := fun a ha x hx k' c' s hm hs => ⟨_, hcall a ha x hx k' c' s hm hs, by cases g a x <;> rfl⟩)

/-- `enumr_slice_partition_sel` の、Proc が真偽値以外も返してよい形: 呼び出しの値 `v` は何でもよく、その真偽（`v.truthy`）が `g a x` であればよい。 -/
theorem enumr_slice_partition_sel_v (inv : Bool) {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys : List Value} {g : Value → Value → Bool} {sel : List Value → Bool}
    (hms : NoDef ms "Enumerator#partition&")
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
    (hIq : ∀ s j (o : HeapObj), PartW h j → I s → I { s with heap := s.heap.set j o })
    (hI0 : I st)
    (hY : ∀ i (hi : i < (sliceRuns (sliceCut inv g) ys).length) s v, I s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length + 1 < s.heap.length → sliceRF (h.length + 2) (sliceRuns (sliceCut inv g) ys) i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ I s' ∧
        v'.truthy = sel (sliceRuns (sliceCut inv g) ys)[i]) :
    ∃ q ts fs s', table ms (k + 5) (blockName "Enumerator#partition") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" q), s') ∧
      s'.env = st.env ∧ I s' ∧ h.length + 2 ≤ q ∧
      arrGet s'.heap q = some [.ref "Array" (h.length + 1), .ref "Array" h.length] ∧
      arrGet s'.heap (h.length + 1) = some ts ∧ arrGet s'.heap h.length = some fs ∧
      SliceAtF (h.length + 2) s'.heap ts ((sliceRuns (sliceCut inv g) ys).filter sel) ∧
      SliceAtF (h.length + 2) s'.heap fs ((sliceRuns (sliceCut inv g) ys).filter (fun r => !sel r)) ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap := by
  obtain ⟨q, ts, fs', s', hrun, he, hq, hpa, hta, hfa, -, hu, hI, hT, hF⟩ := enumr_slice_partition_v inv (k := k) hms hms0
    hms1 hms2 hf hrecv hmeth hw ha hfuel hcall Y st
    (fun i ts fs s => I s ∧ SliceAtF (h.length + 2) s.heap ts (((sliceRuns (sliceCut inv g) ys).take i).filter sel) ∧
      SliceAtF (h.length + 2) s.heap fs (((sliceRuns (sliceCut inv g) ys).take i).filter (fun r => !sel r))) hst
    (fun _ _ _ _ e ⟨hi, h1, h2⟩ => ⟨hIe _ e hi, h1, h2⟩)
    (fun _ _ _ _ t ⟨hi, h1, h2⟩ => ⟨hIh _ t hi, h1.append t, h2.append t⟩)
    (fun _ _ _ _ j o hj ⟨hi, h1, h2⟩ => ⟨hIq _ j o hj hi, h1.set_lt (by rcases hj with hj | hj <;> omega) o,
      h2.set_lt (by rcases hj with hj | hj <;> omega) o⟩)
    ⟨hI0, by simp [SliceAtF], by simp [SliceAtF]⟩ (by
      intro i hi ts fs s v ⟨hIs, h1, h2⟩ hus hlt hv
      obtain ⟨v', s', hy, he, ⟨t, ht⟩, hI', hg⟩ := hY i hi s v hIs hus hlt hv
      refine ⟨v', s', hy, he, ⟨t, ht⟩, ?_⟩
      have hi2 : i < (sliceRuns (sliceCut inv g) ys).length := hi
      rw [hg]
      refine ⟨hI', ?_, ?_⟩ <;> rw [ht, List.take_add_one, List.getElem?_eq_getElem hi2, Option.toList_some, List.filter_append]
      · by_cases hgi : sel (sliceRuns (sliceCut inv g) ys)[i] = true
        · simp only [hgi, ite_true, List.filter_cons, List.filter_nil]
          exact (h1.snoc hv).append t
        · simp only [hgi, List.filter_cons, List.filter_nil]
          simpa using h1.append t
      · by_cases hgi : sel (sliceRuns (sliceCut inv g) ys)[i] = true
        · simp only [hgi, List.filter_cons, List.filter_nil]
          simpa using h2.append t
        · simp only [hgi, List.filter_cons, List.filter_nil]
          simpa using (h2.snoc hv).append t)
  refine ⟨q, ts, fs', s', hrun, he, hI, hq, hpa, hta, hfa, ?_, ?_, hu⟩
  · rwa [List.take_of_length_le (Nat.le_refl _)] at hT
  · rwa [List.take_of_length_le (Nat.le_refl _)] at hF

/-- **`chunk_while`・`slice_when` の Enumerator の `partition`（区切りで読む形）**: ブロックの値が truthy かどうかが区切りごとに
`sel` で決まるなら、結果の組の1つ目は区切りのうち `sel` が true のもの、2つ目は false のものを順に並べた配列（どちらの区切りの
配列も呼び出しの中で新しく作ったもの）。ブロックは状態の不変条件 `I` を保ち、ヒープの末尾に足すだけのものとする。 `enumr_slice_partition_sel_v` の系にした（主張は変えていない）。 -/
theorem enumr_slice_partition_sel (inv : Bool) {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys : List Value} {g : Value → Value → Bool} {sel : List Value → Bool}
    (hms : NoDef ms "Enumerator#partition&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym (sliceYName inv))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode →
      HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok (.bool (g a x)), s))
    (Y : Blk) (st : St) (I : St → Prop) (hst : st.heap = h)
    (hIe : ∀ s (e : Env), I s → I { s with env := e })
    (hIh : ∀ s (t : Heap), I s → I { s with heap := s.heap ++ t })
    (hIq : ∀ s j (o : HeapObj), PartW h j → I s → I { s with heap := s.heap.set j o })
    (hI0 : I st)
    (hY : ∀ i (hi : i < (sliceRuns (sliceCut inv g) ys).length) s v, I s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length + 1 < s.heap.length → sliceRF (h.length + 2) (sliceRuns (sliceCut inv g) ys) i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ I s' ∧
        v'.truthy = sel (sliceRuns (sliceCut inv g) ys)[i]) :
    ∃ q ts fs s', table ms (k + 5) (blockName "Enumerator#partition") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" q), s') ∧
      s'.env = st.env ∧ I s' ∧ h.length + 2 ≤ q ∧
      arrGet s'.heap q = some [.ref "Array" (h.length + 1), .ref "Array" h.length] ∧
      arrGet s'.heap (h.length + 1) = some ts ∧ arrGet s'.heap h.length = some fs ∧
      SliceAtF (h.length + 2) s'.heap ts ((sliceRuns (sliceCut inv g) ys).filter sel) ∧
      SliceAtF (h.length + 2) s'.heap fs ((sliceRuns (sliceCut inv g) ys).filter (fun r => !sel r)) ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap :=
  enumr_slice_partition_sel_v (inv := inv) (ms := ms) (k := k) (a := a) (w := w) (b := b) (p := p) (fs := fs) (c := c) (h := h) (ys := ys) (g := g) (sel := sel) (hms := hms) (hms0 := hms0) (hms1 := hms1) (hms2 := hms2) (hf := hf) (hrecv := hrecv) (hmeth := hmeth) (hw := hw) (ha := ha) (hfuel := hfuel) (Y := Y) (st := st) (I := I) (hst := hst) (hIe := hIe) (hIh := hIh) (hIq := hIq) (hI0 := hI0) (hY := hY) (hcall := fun a ha x hx k' c' s hm hs => ⟨_, hcall a ha x hx k' c' s hm hs, by cases g a x <;> rfl⟩)

/-! ## `take_while` -/

/-- Enumerator の `take_while` の、値を1つ渡す Enumerator のときの本体（Enumerable の `take_while` の `each` を `%each_pack` にしたもの）。 -/
def enumrTakeWhileBodyP : Expr :=
  enumNeedBlockE "take_while" (.seq (.assign enumR (.arr []))
    (.seq (.sendBlock .self "%each_pack" [] [enumX] [enumX, enumY, cmpVar]
      (.ite (.yield [.var enumX]) (enumPushE enumR (.var enumX)) (.brk .nil))) (.var enumR)))

/-- Enumerator の `take_while` の本体（覚えたメソッドの名前で分ける。docs/decisions/2026-12-08-enumerator-values.md）。 -/
def enumrTakeWhileBody : Expr := enumrValsE enumrTakeWhileBodyP

theorem builtinEnumTarget_enumrTakeWhile :
    builtinEnumTarget? "Enumerator#take_while&" =
      some (enumMethod "Enumerator" "take_while" [] [] enumrTakeWhileBody, true) := by
  kernel_rfl

/-- **Enumerator の `take_while` の一般の仕様（3つの終わり方をまとめた形）**: `enumr_take_while_stopsW`（`%each_pack` が正常に終わるか、
ブロックの `break` で止まる）と `enumr_take_while_errStopsW`（`TakeWhileErrLemmas.lean`。`%each_pack` が `n` 個を渡したあと例外で止まるか、
その前にブロックが偽を返して止まる）と、自分では終わらない `%each_pack`（`PackUntilW`。`N` 番目までにブロックが偽を
返すこと、つまり `J (N + 1)` が成り立たないことを前提にする。`EndlessTakeLemmas.lean` の `enumr_aseq_inf_take_while`）を1つにまとめたもの。メソッドを開くところとブロック1回ぶんの議論は2つの場合で同じなので、
証明を共有する。`pack` は Enumerator の `%each_pack` の呼び出し（`hpk`）。前提の意味は `enumr_take_while_stopsW` の説明を見る。 -/
theorem enumr_take_while_endW {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#take_while&") (hvo : ValsOther h a)
    {pack : Blk → St → Outcome Value}
    (hpk : pack = fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (S : List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hSe : ∀ vs s (e : Env), S vs s → S vs { s with env := e })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.frames.length = s.frames.length ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        (if v'.truthy then J (i + 1) (vs ++ [v]) s' else S vs s')) :
    (PackStopsW (· = h.length) pack (h ++ [.arr []]) n R →
      ∃ vs s', table ms (k + 5) (blockName "Enumerator#take_while") [.ref "Enumerator" a] { c with blk := some Y } st =
          (.ok (.ref "Array" h.length), s') ∧
        s'.env = st.env ∧ arrGet s'.heap h.length = some vs ∧ HeapUpd (fun j => h.length ≤ j) h s'.heap ∧
        (J n vs s' ∨ S vs s')) ∧
    (∀ (cl m : String) (rv : Value), ChunkErrStopsW (· = h.length) pack (fun _ => True) (h ++ [.arr []]) n R (.exc cl m rv) →
      (∃ s', table ms (k + 5) (blockName "Enumerator#take_while") [.ref "Enumerator" a] { c with blk := some Y } st =
          (.error (.exc cl m rv), s') ∧ HeapUpd (fun j => h.length ≤ j) h s'.heap ∧
        ∃ (vs : List Value) (e : Env) (F : List Env), vs.length = n ∧ arrGet s'.heap h.length = some vs ∧
          J n vs { s' with env := e, frames := F }) ∨
      (∃ vs s', table ms (k + 5) (blockName "Enumerator#take_while") [.ref "Enumerator" a] { c with blk := some Y } st =
          (.ok (.ref "Array" h.length), s') ∧
        s'.env = st.env ∧ arrGet s'.heap h.length = some vs ∧ HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ S vs s')) ∧
    (∀ N, n = N + 1 → PackUntilW (· = h.length) pack (h ++ [.arr []]) N R → (∀ vs s, ¬ J n vs s) →
      ∃ vs s', table ms (k + 5) (blockName "Enumerator#take_while") [.ref "Enumerator" a] { c with blk := some Y } st =
          (.ok (.ref "Array" h.length), s') ∧
        s'.env = st.env ∧ arrGet s'.heap h.length = some vs ∧ HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ S vs s') := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : enumrTakeWhileBody.hasProcRet = false := by decide
  have hv := hvo.denote_eq
  rw [← hst] at hv
  have hv' : ∀ call body c' fr out, denote call (enumrValsE body) c'
      ⟨[("%block", .bool true), ("self", .ref "Enumerator" a)], out, st.heap, fr⟩ =
      denote call body c' ⟨[("%block", .bool true), ("self", .ref "Enumerator" a)], out, st.heap, fr⟩ :=
    fun call body c' fr out => hv _ _ _ _ (by simp [curRef, ctorKey, selfKey, List.lookup]) rfl
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrTakeWhile]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod]
  simp [hpr, Methods.find?, withHomeO, enumrTakeWhileBody, hv', enumrTakeWhileBodyP, enumNeedBlockE, denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, arrLit, allocO,
    enumPushE, Methods.find?, Expr.hasProcRet, Expr.hasProcRetList,
    withHomeO, selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, Env.lookup, catchRetO, enumR, outOfModelE, bindO]
  subst hst
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  generalize hYB : yieldBlkO _ _ _ = YB
  let q := st.heap.length
  let E1 : Env := [("%r", Value.ref "Array" q), ("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  let J' : Nat → St → Prop := fun i s => ∃ E F vs, s.frames = E :: F ∧ F.length = st.frames.length ∧
    List.lookup "%r" E = some (.ref "Array" q) ∧ List.lookup blockMarker E = some (.bool true) ∧
    List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none ∧
    vs.length = i ∧ arrGet s.heap q = some vs ∧ J i vs { s with frames := F }
  let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ ∃ E F vs, s.frames = E :: F ∧
    List.lookup "%r" E = some (.ref "Array" q) ∧ arrGet s.heap q = some vs ∧
    HeapUpd (· = q) (st.heap ++ [HeapObj.arr []]) s.heap ∧ S vs { s with frames := F }
  have hJ'0 : J' 0 (St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) (E1 :: st.frames)) := by
    refine ⟨E1, st.frames, [], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [arrGet, q], ?_⟩
    have := hJe _ _ _ E1 (hJh _ _ _ [HeapObj.arr []] hJ0)
    simpa using this
  have hJe' : ∀ i s (e : Env), J' i s → J' i { s with env := e } :=
    fun i s e ⟨E, F, vs, hF, h0, h1, h2, h3, h4, h5, h6, h7, hJ⟩ => ⟨E, F, vs, hF, h0, h1, h2, h3, h4, h5, h6, h7, hJe _ _ _ e hJ⟩
  have hJh' : ∀ i s (t : Heap), J' i s → J' i { s with heap := s.heap ++ t } :=
    fun i s t ⟨E, F, vs, hF, h0, h1, h2, h3, h4, h5, h6, h7, hJ⟩ =>
      ⟨E, F, vs, hF, h0, h1, h2, h3, h4, h5, h6, arrGet_append_list h7 t, hJh _ _ _ t hJ⟩
  have hblk : ∀ i (_ : i < n) s v, J' i s → HeapUpd (· = st.heap.length) (st.heap ++ [HeapObj.arr []]) s.heap →
      R i s.heap v →
      (∃ v' s', YB [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd (· = st.heap.length) s.heap s'.heap ∧ J' (i + 1) s') ∨
      (∃ d w s', YB [v] s = (.error (.brkOut d w), s') ∧ d < (E1 :: st.frames).length ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) := by
    intro i hi s v ⟨E, F, vs, hF, hFl, hr, hm, hx, hy, hc, hvl, hva, hJs⟩ hus hR
    subst hYB
    have hus' : HeapUpd (fun j => st.heap.length ≤ j) st.heap s.heap :=
      HeapUpd.mono (fun j (hj : j = st.heap.length) => Nat.le_of_eq hj.symm) ((HeapUpd.append _ _ _).trans hus)
    have hJ1 : J i vs { env := E.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ _ hJs
    obtain ⟨v', s2, hY2, he2, hf2, ⟨t, ht⟩, hJ2⟩ := hY i hi vs _ v hJ1 hus' (arrGet_lt hva) hR
    have hm1 : List.lookup blockMarker (E.set "%x" v) = some (.bool true) := by
      rw [lookup_set_ne _ _ (by decide)]; exact hm
    have hr1 : (E.set "%x" v).lookup "%r" = .ref "Array" q := by
      rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hr)]
    have hq2 : arrGet s2.heap q = some vs := by rw [ht]; exact arrGet_append_list hva _
    have hql : q < s2.heap.length := arrGet_lt hq2
    simp at he2 hf2
    by_cases hv' : v'.truthy = true
    · left
      have hpush : arraySendO c.mode q "<<" [v] s2 =
          (.ok (.ref "Array" q), { s2 with heap := s2.heap.set q (.arr (vs ++ [v])) }) := by
        simp [arraySendO, hq2, St.setHeap]
      refine ⟨.ref "Array" q, St.mk s.env s2.out (s2.heap.set q (.arr (vs ++ [v])))
        (restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v) :: s2.frames), ?_, rfl, ?_, ?_⟩
      · rw [yieldBlkO_cons hF]
        simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, hr1,
          yieldM, yieldO, hm1, hY2, hv', he2, Env.lookup_set_self, dispatch_array, hpush]
      · rw [ht]
        exact (HeapUpd.append _ _ _).trans (HeapUpd.set (W := (· = st.heap.length)) rfl _)
      · simp only [hv', ite_true] at hJ2
        refine ⟨restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v), s2.frames, vs ++ [v], rfl, by rw [hf2, hFl], ?_, ?_, ?_, ?_, ?_,
          by simp [hvl], arrGet_set_self hql _, ?_⟩
        all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
        · simp [lookup_set_ne, hr]
        · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
        · simp
        · simp
        · simp
        · have := hJe _ _ _ s.env (hJq _ _ _ (.arr (vs ++ [v])) hJ2)
          simpa using this
    · right
      refine ⟨F.length, .nil, St.mk s.env s2.out s2.heap
        (restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v) :: s2.frames), ?_, by simp [hFl], fun _ => ⟨by rw [hFl], ?_⟩⟩
      · rw [yieldBlkO_cons hF]
        simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, 
          yieldM, yieldO, hm1, hY2, hv', he2, breakM, RubyM.throw]
      · simp only [hv'] at hJ2
        refine ⟨restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v), s2.frames, vs, rfl, ?_, hq2, ?_, ?_⟩
        · simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
          simp [lookup_set_ne, hr]
        · rw [ht]; exact hus.trans (HeapUpd.append _ _ _)
        · rename_i E'
          have := hSe _ _ E' hJ2
          simpa using this
  subst hpk
  refine ⟨fun hpack0 => have hpack := fun y st J Q (_ : True) => hpack0 y st J Q; ?_, fun cl m rv hpack => ?_,
    fun N hN hpack hJN => ?_⟩
  rotate_right
  · obtain ⟨e, s', hrun, rfl, E, F, vs, hF, hr, hva, hu, hSn⟩ := hpack YB
      (St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) (E1 :: st.frames)) J' Q (HeapUpd.refl _ _) hJe' hJh' hJ'0
      (fun i hi s v hJ hu hR => (hblk i (by omega) s v hJ hu hR).imp_left fun hok =>
        ⟨Nat.lt_of_not_le fun hge => by
          obtain ⟨_, s', -, -, -, E, F, vs, -, -, -, -, -, -, -, -, -, hJs⟩ := hok
          have hiN : i = N := by omega
          subst hiN
          rw [← hN] at hJs
          exact hJN _ _ hJs, hok⟩)
    have hcb := callBlockO_brkOut (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun hF
    simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
    erw [hcb]
    simp only [hr]
    refine ⟨vs, _, rfl, rfl, hva, ?_, by simpa using hSe _ _ st.env hSn⟩
    exact HeapUpd.mono (fun j (hj : j = st.heap.length) => Nat.le_of_eq hj.symm) ((HeapUpd.append _ _ _).trans hu)
  all_goals
    have hres := hpack YB
      (St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) (E1 :: st.frames)) J' Q trivial (HeapUpd.refl _ _) hJe' hJh' hJ'0 hblk
  · obtain ⟨r, s', hrun, hcase⟩ := hres
    rcases hcase with ⟨v', rfl, he', hu, E, F, vs, hF, -, hr, hm, hx, hy, hc, -, hva, hJn⟩ | ⟨e, rfl, rfl, E, F, vs, hF, hr, hva, hu, hSn⟩
    · have hcb := callBlockO_ok (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun hF
      simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
      erw [hcb]
      simp only [hr]
      refine ⟨vs, _, rfl, rfl, hva, ?_, .inl (by simpa using hJe _ _ _ st.env hJn)⟩
      exact HeapUpd.mono (fun j (hj : j = st.heap.length) => Nat.le_of_eq hj.symm) ((HeapUpd.append _ _ _).trans hu)
    · have hcb := callBlockO_brkOut (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun hF
      simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
      erw [hcb]
      simp only [hr]
      refine ⟨vs, _, rfl, rfl, hva, ?_, .inr (by simpa using hSe _ _ st.env hSn)⟩
      exact HeapUpd.mono (fun j (hj : j = st.heap.length) => Nat.le_of_eq hj.symm) ((HeapUpd.append _ _ _).trans hu)
  · obtain ⟨r, s', hrun, hcase⟩ := hres
    rcases hcase with ⟨rfl, hu, e, F', E, F, vs, hF, -, hr, hm, hx, hy, hc, hvl, hva, hJn⟩ | ⟨e, rfl, rfl, E, F, vs, hF, hr, hva, hu, hSn⟩
    · left
      have hcb := callBlockO_exc (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun
      simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
      erw [hcb]
      simp only [excFix_exc]
      refine ⟨_, rfl, heapUpd_alloc_mono hu, vs, hvl, by simpa [popFrameSt] using hva, e, F, by simpa [popFrameSt] using hJn⟩
    · right
      have hcb := callBlockO_brkOut (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun hF
      simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
      erw [hcb]
      simp only [hr]
      refine ⟨vs, _, rfl, rfl, hva, ?_, by simpa using hSe _ _ st.env hSn⟩
      exact HeapUpd.mono (fun j (hj : j = st.heap.length) => Nat.le_of_eq hj.symm) ((HeapUpd.append _ _ _).trans hu)

/-- **Enumerator の `take_while` の一般の仕様**: 番地 `a` の Enumerator の `%each_pack` が、結果の配列（番地 `h.length`）を
書き換えてよい形で `n` 個の値を順に渡し、途中で `break` で抜けてよいなら（`PackStopsW`）、`take_while { ... }` は新しい配列を作り、
ブロックの値が truthy なあいだ値を順に集め、truthy でない値が来たらそこで止めて返す。ブロックはヒープの末尾に足すだけで、
`frames` の長さを変えない。不変条件 `J i vs` を、ブロックの値 `v'` が truthy なら `J (i + 1) (vs ++ [v])` に進め、そうでなければ
止まったときの性質 `S vs` にする。最後まで回れば `J n vs`、途中で止まれば `S vs` が成り立つ。 -/
theorem enumr_take_while_stopsW {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#take_while&") (hvo : ValsOther h a)
    (hpack : PackStopsW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (h ++ [.arr []]) n R)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (S : List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hSe : ∀ vs s (e : Env), S vs s → S vs { s with env := e })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.frames.length = s.frames.length ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        (if v'.truthy then J (i + 1) (vs ++ [v]) s' else S vs s')) :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#take_while") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ arrGet s'.heap h.length = some vs ∧ HeapUpd (fun j => h.length ≤ j) h s'.heap ∧
      (J n vs s' ∨ S vs s') :=
  (enumr_take_while_endW hms hvo rfl Y st J S hst hJe hJh hJq hSe hJ0 hY).1 hpack

/-! ### 配列・Range の `each` の Enumerator -/

/-! ## Enumerator 自身を書き換えるブロック -/

/-- 番地 `a` の Enumerator が番地 `b` の配列の `each` を覚えている（位置・`peek` で覚えた値・終わった印は問わない）。
`next` は位置などを書き換えるが、覚えた配列とメソッドは書き換えない。 -/
def ArrEnumRecv (h : Heap) (a b : Nat) : Prop :=
  ∃ fs, fieldsGet h a = some fs ∧ Env.lookup fs enumrRecv = .ref "Array" b ∧ Env.lookup fs enumrMeth = .sym "each"

theorem ArrEnumAt.recv {h : Heap} {a b i : Nat} (hE : ArrEnumAt h a b i) : ArrEnumRecv h a b := by
  obtain ⟨fs, hf, hr, hm, -⟩ := hE
  exact ⟨fs, hf, hr, hm⟩

/-- 番地 `a` の Enumerator が値 `rv` の `each` を覚えている（位置・`peek` で覚えた値・終わった印は問わない）。
`ArrEnumRecv h a b` は `rv` が配列 `.ref "Array" b` の場合。 -/
def EnumRecv (h : Heap) (a : Nat) (rv : Value) : Prop :=
  ∃ fs, fieldsGet h a = some fs ∧ Env.lookup fs enumrRecv = rv ∧ Env.lookup fs enumrMeth = .sym "each"

/-- `each` を覚えた Enumerator は、値を分けて渡すメソッドの本体で今までの枝を通る（`enumrValsE`）。 -/
theorem EnumRecv.vals {h : Heap} {a : Nat} {rv : Value} (hR : EnumRecv h a rv) : ValsOther h a :=
  let ⟨_, hf, _, hm⟩ := hR; ValsOther.of_meth hf hm

theorem ArrEnumRecv.vals {h : Heap} {a b : Nat} (hR : ArrEnumRecv h a b) : ValsOther h a :=
  let ⟨_, hf, _, hm⟩ := hR; ValsOther.of_meth hf hm

/-- **組み込みの `each` の、途中で止まりうる繰り返し**: 受け手 `rv` のブロックつきの `each` は、値の列 `ys` を順にブロックに
渡し、ブロックが失敗したらその失敗で止まる。不変条件 `I` から、繰り返しのあいだ保たれる性質 `Inv`（配列なら、配列が `ys` のまま
であること）が出るものとする。`each_arr_stops`（配列）と `each_range_stops`（Range）をこの形で使う。 -/
def EachStopsOn (rv : Value) (ys : List Value) (Inv : St → Prop) : Prop :=
  ∀ (mode : IntMode) (blk : List Value → St → Outcome Value) (bound : Nat) (st : St) (I : Nat → St → Prop)
    (Q : Error → St → Prop), (∀ i s, I i s → Inv s) →
    (∀ i (hi : i < ys.length) s, I i s →
      (∃ v s', blk [ys[i]] s = (.ok v, s') ∧ I (i + 1) s') ∨ (∃ e s', blk [ys[i]] s = (.error e, s') ∧ Q e s')) →
    ys.length < bound → I 0 st →
    (∃ s', blockSendO mode blk bound rv "each" [] st = (.ok rv, s') ∧ I ys.length s') ∨
    (∃ e s', blockSendO mode blk bound rv "each" [] st = (brkResult e, s') ∧ Q e s')

theorem eachStopsOn_arr {h : Heap} {W : Nat → Prop} {b : Nat} {ys : List Value} (hbW : ¬ W b) (ha : arrGet h b = some ys) :
    EachStopsOn (.ref "Array" b) ys (fun s => HeapUpd W h s.heap) :=
  fun _ _ _ _ I Q hI hstep hb h0 => each_arr_stops I Q (fun i s hs => (hI i s hs).arrGet hbW ha) hstep hb h0

theorem eachStopsOn_range (lo up : Int) (x : Bool) (Inv : St → Prop) :
    EachStopsOn (.range lo up x) (rangeVals lo up x) Inv := by
  intro _ _ _ _ I Q _ hstep hb h0
  exact each_range_stops I Q (fun i hi s hs => by
      have hi' : i < (rangeVals lo up x).length := by simpa using hi
      simpa [rangeVals_getElem] using hstep i hi' s hs)
    (by simpa using hb) (by simpa using h0) |>.imp (fun ⟨s', h, hI⟩ => ⟨s', h, by simpa using hI⟩) id

/-- **`each` の Enumerator の `each`・`%each_pack`（Enumerator 自身を書き換えてよい形、受け手を問わない形）**:
番地 `a` の Enumerator が値 `rv` の `each` を覚えていれば（呼ぶときの状態の前提 `EnumRecv`）、`e.each { ... }`・`%each_pack` は
`rv` の `each` が渡す値の列 `ys` を順にブロックに渡す（`EachStopsOn`）。ブロックは途中で `break` か例外で抜けてよく、そのときは
`each` も同じ失敗で終わる。覚えた受け手とメソッドを読むのは呼んだときの1回だけなので、ブロックは Enumerator の番地 `a` を
書き換えてよい。配列の場合が `arr_enum_chunkStopsE`、Range の場合が `range_enum_chunkStopsE`。 -/
theorem enum_chunkStopsE {g : String} (hg : g = "Enumerator#%each_pack" ∨ g = "Enumerator#each") {W : Nat → Prop}
    {ms : Methods} {k a : Nat} {rv : Value} {ys : List Value} {Inv : St → Prop} {c : Ctx} {h : Heap}
    (hmsg : NoDef ms (blockName g)) (hEach : EachStopsOn rv ys Inv) (hInv : ∀ s : St, HeapUpd W h s.heap → Inv s)
    (hsend : ∀ (call : Callee) (blk : Block) (c : Ctx) (st : St),
      sendBlock call rv "each" [] blk c st = blockSendO c.mode (fun ws s => blk.run ws c s) c.fuel rv "each" [] st)
    (hfuel : ys.length < c.fuel)
    (y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop) (hP : EnumRecv st.heap a rv)
    (hst : HeapUpd W h st.heap)
    (hJ : ∀ i s (e : Env), J i s → J i { s with env := e }) (h0 : J 0 st)
    (hy : ∀ i (_ : i < ys.length) s v, J i s → HeapUpd W h s.heap → seqR ys i s.heap v →
      (∃ v' s', y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', y [v] s = (.error (.brkOut d w), s') ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', y [v] s = (.error (.exc cl m rv), s') ∧
        ∀ (E : Env), Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 2) (blockName g) [.ref "Enumerator" a] { c with blk := some y } st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J ys.length s') ∨ (∃ e, r = .error e ∧ Q e s')) := by
  obtain ⟨fs, hf', hrecv, hmeth⟩ := hP
  rcases hg with rfl | rfl
  case' inl =>
    obtain ⟨h1, h2, h3⟩ : NoDef ms "Enumerator#%each_pack&" := hmsg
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
  case' inr =>
    obtain ⟨h1, h2, h3⟩ : NoDef ms "Enumerator#each&" := hmsg
    rw [table_succ]
    simp only [blockName] at h1 h2 h3 ⊢
    simp [invokeO, h1, h2, h3, procCallName]
    rw [builtinEnumTarget_enumrEach]
    simp [invokeBuiltinO, invokeBlockO, enumMethod, enumrEachE, Methods.find?]
    have hpr : (Expr.blockGiven.ite
                      ((Expr.ivar enumrMeth).caseWhen (List.map (fun k => [CasePat.sym k.fst]) enumrKinds)
                        (List.map (enumrCallE false) enumrKinds ++ [outOfModelE "Enumerator of this method"]))
                      Expr.self).hasProcRet = false := by decide
    simp only [hpr, withHomeO_false]
  all_goals
    have hcs : caseSelect c.mode (Value.sym "each") ([CasePat.sym "each"] :: List.map (fun k => [CasePat.sym k.fst]) (enumrKinds.tail)) = .ok 0 := by
      cases c.mode <;> rfl
    rw [show enumrKinds = ("each", false, false) :: enumrKinds.tail from rfl]
    simp only [List.map_cons, List.cons_append, enumrCallE_each, enumrCallE_each_self]
    generalize List.map (enumrCallE _) enumrKinds.tail ++ _ = rest
    generalize List.map (fun k : String × Bool × Bool => [CasePat.sym k.fst]) enumrKinds.tail = pats at hcs ⊢
    simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf', hmeth, hcs]
    simp only [denoteList, pickM]
    simp [denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf', hrecv, denoteArgs_nil, List.lookup]
    rw [hsend]
    let P0 : Env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
    let c' : Ctx := { mode := c.mode, fuel := c.fuel, blk := some y }
    let blk : List Value → St → Outcome Value := fun ws s =>
      (blockM [enumX] [enumX, enumY] (do let l ← denoteArgs (table ms (k + 1)) [Expr.var enumX]; yieldM l)).run ws c' s
    let I : Nat → St → Prop := fun i s => J i s ∧ HeapUpd W h s.heap ∧ s.env = P0
    let Q' : Error → St → Prop := fun e s => (∃ d w, e = .brkOut d w ∧ Q e s) ∨
      ∃ cl m rv, e = .exc cl m rv ∧ ∀ (E : Env), Q e { s with env := E }
    have hstep : ∀ i (hi : i < ys.length) s, I i s →
        (∃ v s', blk [ys[i]] s = (.ok v, s') ∧ I (i + 1) s') ∨ (∃ e s', blk [ys[i]] s = (.error e, s') ∧ Q' e s') := by
      intro i hi s ⟨hJs, hhs, hes⟩
      have hJ1 := hJ i s (P0.set enumX ys[i]) hJs
      have hmk : List.lookup blockMarker (P0.set enumX ys[i]) = some (.bool true) := by
        simp [P0, Env.set, List.lookup, blockMarker, enumX]
      rcases hy i hi _ ys[i] hJ1 hhs ⟨hi, rfl⟩ with ⟨v, s', h1, he1, hh1, hJ2⟩ | ⟨d, w, s', h1, hQ⟩ | ⟨cl, m, rv, s', h1, hQ⟩
      · left
        refine ⟨v, { s' with env := P0 }, ?_, hJ _ _ _ hJ2, hhs.trans hh1, rfl⟩
        simp [blk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var,
          yieldM, yieldO, hmk, c', h1, Env.lookup_set_self]
        rw [he1]; simp [P0, restoreVars, Env.set, List.lookup, enumX, enumY]
      · right
        refine ⟨_, { s' with env := restoreVars s.env [enumX, enumY] s'.env }, ?_, .inl ⟨d, w, rfl, hQ _⟩⟩
        simp [blk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var,
          yieldM, yieldO, hmk, c', h1, Env.lookup_set_self]
      · right
        refine ⟨.exc cl m rv, { s' with env := restoreVars P0 [enumX, enumY] s'.env }, ?_,
          .inr ⟨cl, m, rv, rfl, fun E => by simpa using hQ E⟩⟩
        simp [blk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var,
          yieldM, yieldO, hmk, c', h1, Env.lookup_set_self]
    rcases hEach c.mode blk c.fuel { env := P0, out := st.out, heap := st.heap, frames := st.frames }
        I Q' (fun i s hs => hInv s hs.2.1) hstep hfuel
        (show I 0 _ from ⟨hJ 0 st P0 h0, hst, rfl⟩) with
      ⟨s', h, hJ', hh', -⟩ | ⟨e, s', h, hk⟩
    · refine ⟨.ok rv, { s' with env := st.env }, ?_, .inl ⟨⟨_, rfl⟩, rfl, hh', ?_⟩⟩
      · show (match catchRetO (blockSendO c'.mode blk c'.fuel _ _ _ _) with
          | (Except.ok v, st2) => _ | (Except.error e, st2) => _) = _
        rw [h]; rfl
      · exact hJ _ _ _ hJ'
    · rcases hk with ⟨d, w, rfl, hQ⟩ | ⟨cl, m, rv, rfl, hQ⟩
      · refine ⟨_, _, ?_, .inr ⟨_, rfl, hQ⟩⟩
        show (match catchRetO (blockSendO c'.mode blk c'.fuel _ _ _ _) with
            | (Except.ok v, st2) => _ | (Except.error e, st2) => _) = _
        rw [h]; rfl
      · refine ⟨_, _, ?_, .inr ⟨_, rfl, by simpa using hQ s'.env⟩⟩
        show (match catchRetO (blockSendO c'.mode blk c'.fuel _ _ _ _) with
            | (Except.ok v, st2) => _ | (Except.error e, st2) => _) = _
        rw [h]; rfl


/-- **配列の `each` の Enumerator の `each`・`%each_pack`（Enumerator 自身を書き換えてよい形）**: 番地 `a` の Enumerator が
番地 `b` の配列の `each` を覚えていれば（呼ぶときの状態の前提 `ArrEnumRecv`）、`e.each { ... }`・`%each_pack` は配列の要素を
順にブロックに渡す。ブロックは途中で `break` か例外で抜けてよく、そのときは `each` も同じ失敗で終わる
（たとえばブロックの中の `e.next` が最後で起こす StopIteration）。例外で抜けたときの状態の前提 `Q` は、ローカル変数（`env`）に
よらないものとして渡す（例外で抜けるとブロックがローカル変数を戻すため）。覚えた配列とメソッドを
読むのは呼んだときの1回だけなので、ブロックは Enumerator の番地 `a` を書き換えてよい（`W a` でもよい。たとえばブロックの中の
`e.next` が位置を進める）。配列 `b` は書き換えない。`arr_enum_chunkStopsW`（`break` だけの形）はその系。 -/
theorem arr_enum_chunkStopsE {g : String} (hg : g = "Enumerator#%each_pack" ∨ g = "Enumerator#each") {W : Nat → Prop}
    {ms : Methods} {k a b : Nat} {ys : List Value} {c : Ctx} {h : Heap}
    (hmsg : NoDef ms (blockName g)) (hbW : ¬ W b) (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop) (hP : ArrEnumRecv st.heap a b)
    (hst : HeapUpd W h st.heap)
    (hJ : ∀ i s (e : Env), J i s → J i { s with env := e }) (h0 : J 0 st)
    (hy : ∀ i (_ : i < ys.length) s v, J i s → HeapUpd W h s.heap → seqR ys i s.heap v →
      (∃ v' s', y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', y [v] s = (.error (.brkOut d w), s') ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', y [v] s = (.error (.exc cl m rv), s') ∧
        ∀ (E : Env), Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 2) (blockName g) [.ref "Enumerator" a] { c with blk := some y } st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J ys.length s') ∨ (∃ e, r = .error e ∧ Q e s')) :=
  enum_chunkStopsE hg hmsg (eachStopsOn_arr hbW ha) (fun _ hs => hs) (fun call blk c st => sendBlock_array call b "each" [] blk c st)
    hfuel y st J Q hP hst hJ h0 hy

/-- **配列の `each` の Enumerator の `each`・`%each_pack`（Enumerator 自身を書き換えてよい形）**: 番地 `a` の Enumerator が
番地 `b` の配列の `each` を覚えていれば（呼ぶときの状態の前提 `ArrEnumRecv`）、`e.each { ... }`・`%each_pack` は配列の要素を
順にブロックに渡す（途中で `break` で抜けてよい）。覚えた配列とメソッドを読むのは呼んだときの1回だけなので、ブロックは
Enumerator の番地 `a` を書き換えてよい（`W a` でもよい。たとえばブロックの中の `e.next` が位置を進める）。配列 `b` は書き換えない。
`arr_packStopsW`（`¬ W a` の形）はその系。 -/
theorem arr_enum_chunkStopsW {g : String} (hg : g = "Enumerator#%each_pack" ∨ g = "Enumerator#each") {W : Nat → Prop}
    {ms : Methods} {k a b : Nat} {ys : List Value} {c : Ctx} {h : Heap}
    (hmsg : NoDef ms (blockName g)) (hbW : ¬ W b) (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel) :
    ChunkStopsW W (fun y s => table ms (k + 2) (blockName g) [.ref "Enumerator" a] { c with blk := some y } s)
      (fun s => ArrEnumRecv s.heap a b) h ys.length (seqR ys) := by
  intro y st J Q hP hst hJ _ h0 hy
  exact arr_enum_chunkStopsE hg hmsg hbW ha hfuel y st J Q hP hst hJ h0 (by
    intro i hi s v hJs hu hR
    rcases hy i hi s v hJs hu hR with h1 | ⟨d, w, s', h1, -, hQ⟩
    · exact .inl h1
    · exact .inr (.inl ⟨d, w, s', h1, hQ⟩))

/-- 配列の `each` の Enumerator の `%each_pack`（書き換えてよい番地つき、途中で止まりうる形）: 配列の要素を順に渡す
（`arr_packSeqR` の一般化）。Enumerator と配列の番地は書き換えない番地とする。 -/
theorem arr_packStopsW {W : Nat → Prop} {ms : Methods} {k a b : Nat} {fs : List (String × Value)} {ys : List Value} {c : Ctx}
    {h : Heap} (hms : EnumrFree ms) (haW : ¬ W a) (hbW : ¬ W b) (hf : fieldsGet h a = some fs)
    (hrecv : Env.lookup fs enumrRecv = .ref "Array" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "each") (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel) :
    PackStopsW W (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) h ys.length (seqR ys) :=
  fun y st J Q hst => arr_enum_chunkStopsW (.inl rfl) (hms _ (by decide)) hbW ha hfuel y st J Q
    ⟨fs, hst.fieldsGet haW hf, hrecv, hmeth⟩ hst

/-- **配列の `each` の Enumerator の `take_while`**: 配列の要素を順にブロックに渡し、ブロックの値が truthy なあいだ集め、
truthy でない要素で止めた新しい配列を返す。 -/
theorem enumr_arr_take_while {ms : Methods} {k a b : Nat} {fs : List (String × Value)} {ys : List Value} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#take_while&") (hf : fieldsGet h a = some fs)
    (hrecv : Env.lookup fs enumrRecv = .ref "Array" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "each") (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (S : List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hSe : ∀ vs s (e : Env), S vs s → S vs { s with env := e })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (hi : i < ys.length) vs s, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap → h.length < s.heap.length →
      ∃ v' s', Y [ys[i]] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.frames.length = s.frames.length ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        (if v'.truthy then J (i + 1) (vs ++ [ys[i]]) s' else S vs s')) :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#take_while") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ arrGet s'.heap h.length = some vs ∧ HeapUpd (fun j => h.length ≤ j) h s'.heap ∧
      (J ys.length vs s' ∨ S vs s') := by
  have hal : a < h.length := fieldsGet_lt hf
  have hbl : b < h.length := arrGet_lt ha
  refine enumr_take_while_stopsW hms1 (ValsOther.of_meth hf hmeth)
    (arr_packStopsW (W := (· = h.length)) (k := k + 2) hms (by omega) (by omega) (fieldsGet_append_list hf _) hrecv hmeth
      (arrGet_append_list ha _) hfuel)
    Y st J S hst hJe hJh hJq hSe hJ0 ?_
  intro i hi vs s v hJ hu hl ⟨_, hv⟩
  subst hv
  exact hY i hi vs s hJ hu hl

/-- **Range の `each` の Enumerator の `each`・`%each_pack`（Enumerator 自身を書き換えてよい形）**: 番地 `a` の
Enumerator が Range `lo..up` の `each` を覚えていれば、`e.each { ... }`・`%each_pack` は Range の要素を順にブロックに渡す。
ブロックは途中で `break` か例外で抜けてよく、Enumerator の番地 `a` を書き換えてよい（`arr_enum_chunkStopsE` の Range 版）。 -/
theorem range_enum_chunkStopsE {g : String} (hg : g = "Enumerator#%each_pack" ∨ g = "Enumerator#each") {W : Nat → Prop}
    {ms : Methods} {k a : Nat} {lo up : Int} {x : Bool} {c : Ctx} {h : Heap}
    (hmsg : NoDef ms (blockName g)) (hfuel : rangeLen lo up x < c.fuel)
    (y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop) (hP : EnumRecv st.heap a (.range lo up x))
    (hst : HeapUpd W h st.heap)
    (hJ : ∀ i s (e : Env), J i s → J i { s with env := e }) (h0 : J 0 st)
    (hy : ∀ i (_ : i < rangeLen lo up x) s v, J i s → HeapUpd W h s.heap → seqR (rangeVals lo up x) i s.heap v →
      (∃ v' s', y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', y [v] s = (.error (.brkOut d w), s') ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', y [v] s = (.error (.exc cl m rv), s') ∧
        ∀ (E : Env), Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 2) (blockName g) [.ref "Enumerator" a] { c with blk := some y } st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J (rangeLen lo up x) s') ∨ (∃ e, r = .error e ∧ Q e s')) := by
  have := enum_chunkStopsE (k := k) hg hmsg (eachStopsOn_range lo up x (fun _ => True)) (fun _ _ => trivial)
    (fun call blk c st => sendBlock_range (c := c) (st := st) call lo up x "each" [] blk) (by simpa using hfuel)
    y st J Q hP hst hJ h0 (fun i hi s v => hy i (by simpa using hi) s v)
  simpa using this

/-- **Range の `each` の Enumerator の `each`・`%each_pack`（Enumerator 自身を書き換えてよい形、`break` だけで抜ける形）**:
`range_enum_chunkStopsE` の系（`arr_enum_chunkStopsW` の Range 版）。 -/
theorem range_enum_chunkStopsW {g : String} (hg : g = "Enumerator#%each_pack" ∨ g = "Enumerator#each") {W : Nat → Prop}
    {ms : Methods} {k a : Nat} {lo up : Int} {x : Bool} {c : Ctx} {h : Heap}
    (hmsg : NoDef ms (blockName g)) (hfuel : rangeLen lo up x < c.fuel) :
    ChunkStopsW W (fun y s => table ms (k + 2) (blockName g) [.ref "Enumerator" a] { c with blk := some y } s)
      (fun s => EnumRecv s.heap a (.range lo up x)) h (rangeVals lo up x).length (seqR (rangeVals lo up x)) := by
  intro y st J Q hP hst hJ _ h0 hy
  have := range_enum_chunkStopsE (k := k) hg hmsg hfuel y st J Q hP hst hJ h0 (by
    intro i hi s v hJs hu hR
    rcases hy i (by simpa using hi) s v hJs hu hR with h1 | ⟨d, w, s', h1, -, hQ⟩
    · exact .inl h1
    · exact .inr (.inl ⟨d, w, s', h1, hQ⟩))
  simpa using this

/-- Range の `each` の Enumerator の `%each_pack`（書き換えてよい番地つき、途中で止まりうる形）。
`range_enum_chunkStopsW` の系。 -/
theorem range_packStopsW {W : Nat → Prop} {ms : Methods} {k a : Nat} {lo up : Int} {x : Bool} {fs : List (String × Value)}
    {c : Ctx} {h : Heap} (hms : EnumrFree ms) (haW : ¬ W a) (hf : fieldsGet h a = some fs)
    (hrecv : Env.lookup fs enumrRecv = .range lo up x)
    (hmeth : Env.lookup fs enumrMeth = .sym "each") (hfuel : rangeLen lo up x < c.fuel) :
    PackStopsW W (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) h (rangeVals lo up x).length (seqR (rangeVals lo up x)) :=
  fun y st J Q hst => range_enum_chunkStopsW (.inl rfl) (hms _ (by decide)) hfuel y st J Q
    ⟨fs, hst.fieldsGet haW hf, hrecv, hmeth⟩ hst

/-- **Range の `each` の Enumerator の `take_while`**: 整数 `lo, lo + 1, ...` を順にブロックに渡し、ブロックの値が truthy な
あいだ集め、truthy でない値で止めた新しい配列を返す。 -/
theorem enumr_range_take_while {ms : Methods} {k a : Nat} {lo up : Int} {x : Bool} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#take_while&") (hf : fieldsGet h a = some fs)
    (hrecv : Env.lookup fs enumrRecv = .range lo up x)
    (hmeth : Env.lookup fs enumrMeth = .sym "each") (hfuel : rangeLen lo up x < c.fuel)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (S : List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hSe : ∀ vs s (e : Env), S vs s → S vs { s with env := e })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < rangeLen lo up x) vs s, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length →
      ∃ v' s', Y [.int (lo + i)] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.frames.length = s.frames.length ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        (if v'.truthy then J (i + 1) (vs ++ [.int (lo + i)]) s' else S vs s')) :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#take_while") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ arrGet s'.heap h.length = some vs ∧ HeapUpd (fun j => h.length ≤ j) h s'.heap ∧
      (J (rangeLen lo up x) vs s' ∨ S vs s') := by
  have hal : a < h.length := fieldsGet_lt hf
  have := enumr_take_while_stopsW hms1 (ValsOther.of_meth hf hmeth)
    (range_packStopsW (W := (· = h.length)) (k := k + 2) hms (by omega) (fieldsGet_append_list hf _) hrecv hmeth hfuel)
    Y st J S hst hJe hJh hJq hSe hJ0 (by
      intro i hi vs s v hJ hu hl ⟨hi', hv⟩
      subst hv
      have hi2 : i < rangeLen lo up x := by simpa using hi
      simpa [rangeVals_getElem] using hY i hi2 vs s hJ hu hl)
  simpa using this

end SpinelSem
