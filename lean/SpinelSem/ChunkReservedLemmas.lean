import SpinelSem.ChunkKeyWhileLemmas

/-!
# 段階73: `chunk` のブロックが `_` で始まるほかの Symbol を返したときの RuntimeError

docs/decisions/2026-12-03-chunk-reserved-key.md。CRuby の `chunk`（enum.c の `chunk_ii`）は、ブロックの値（キー）が
`:_alone`・`:_separator` 以外の `_` で始まる Symbol なら RuntimeError（`symbols beginning with an underscore are reserved`）を
起こす。意味論（`enumChunkPE`）は段階50 からこの手順どおりだが、段階70〜72 の一般の仕様はキーを `ChunkKey`（予約された
Symbol を含まない）に限っていた。段階73 でその場合の仕様を足した。予約された Symbol の名前 `ReservedSym` は `ChunkModel.lean`、
区切りを渡したあと決まった失敗で止まる形 `ChunkErrW` は `YieldProtocol.lean`、中心の繰り返しと受け渡しの段の仕様
（`arr_chunk_p_errK`・`enumr_chunk_pack_errK`・`enumr_chunk_each_errK`）は `ChunkPLemmas.lean`・`ChunkEachLemmas.lean` にある。
ここには次を置く。

- `enumr_map_errW`: **Enumerator の `map` の一般の仕様（`%each_pack` が途中で例外で止まるとき）**。それまでに渡された値について
  ブロックを呼んだあと、同じ例外で止まる
- `enumr_chunk_map_errK`: 予約された Symbol のキーで止まる `chunk` の Enumerator の `map`
-/

namespace SpinelSem

set_option linter.unusedSimpArgs false

/-! ### Enumerator の `map` -/

/-- **Enumerator の `map` が止まる形**（`enumr_map_yieldsW` の失敗版）: `%each_pack` が `n` 個を渡したあと例外で止まれば、
`map` も同じ例外で止まる。止まったときの状態は、`env`・`frames` を除いて `J n` を満たす（`vs` はそれまでに集めた値）。 -/
theorem enumr_map_errW {ms : Methods} {k a n : Nat} {cl m : String} {rv : Value} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#map&")
    (hpack : ChunkErrW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) (h ++ [.arr []]) n R (.exc cl m rv))
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) (vs ++ [v']) s') :
    ∃ s', table ms (k + 5) (blockName "Enumerator#map") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.error (.exc cl m rv), s') ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ ∃ (vs : List Value) (e : Env) (F : List Env), J n vs { s' with env := e, frames := F } := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : enumrMapBody.hasProcRet = false := by decide
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, invokeDefO, h1, h2, h3, procCallName, builtinEnumTarget_enumrMap]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod, hpr, withHomeO_false]
  simp [enumrMapBody, enumNeedBlockE, denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, arrLit, allocO, enumPushE,
    Methods.find?, MethodDef.optOk, MethodDef.withDefaults, defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, withHomeO,
    selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, Env.lookup, catchRetO, enumR, outOfModelE, bindO]
  subst hst
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  let q := st.heap.length
  let E1 : Env := [("%r", Value.ref "Array" q), ("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  let J' : Nat → St → Prop := fun i s => ∃ E F vs, s.frames = E :: F ∧
    List.lookup "%r" E = some (.ref "Array" q) ∧ List.lookup blockMarker E = some (.bool true) ∧
    List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none ∧
    vs.length = i ∧ arrGet s.heap q = some vs ∧ J i vs { s with frames := F }
  have hJ'0 : J' 0 (St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) (E1 :: st.frames)) := by
    refine ⟨E1, st.frames, [], rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [arrGet, q], ?_⟩
    have := hJe _ _ _ E1 (hJh _ _ _ [HeapObj.arr []] hJ0)
    simpa using this
  obtain ⟨s', hrun, hu, e, F', E, F, vs, hF, hr, hm, hx, hy, hc, hvl, hva, hJn⟩ := hpack
    (yieldBlkO [enumX] [enumX, enumY, cmpVar] ((do
      let __do_lift ← var "%r"
      let __do_lift_1 ← denoteArgs (table ms (k + 4)) [Expr.yield [Expr.var enumX]]
      dispatch (table ms (k + 4)) __do_lift "<<" __do_lift_1 : RubyM Value) { c with blk := some Y }))
    (St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) (E1 :: st.frames)) J' trivial (HeapUpd.refl _ _)
    (fun i s e ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJ⟩ => ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJe _ _ _ e hJ⟩)
    (fun i s t ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJ⟩ =>
      ⟨E, F, vs, hF, h1, h2, h3, h4, h5, h6, arrGet_append_list h7 t, hJh _ _ _ t hJ⟩)
    hJ'0 (by
      intro i hi s v ⟨E, F, vs, hF, hr, hm, hx, hy, hc, hvl, hva, hJs⟩ hus hR
      have hus' : HeapUpd (fun j => st.heap.length ≤ j) st.heap s.heap :=
        HeapUpd.mono (fun j (hj : j = st.heap.length) => Nat.le_of_eq hj.symm) ((HeapUpd.append _ _ _).trans hus)
      have hJ1 : J i vs { env := E.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ _ hJs
      obtain ⟨v', s2, hY2, he2, ⟨t, ht⟩, hJ2⟩ := hY i hi vs _ v hJ1 hus' (arrGet_lt hva) hR
      have hm1 : List.lookup blockMarker (E.set "%x" v) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hr1 : (E.set "%x" v).lookup "%r" = .ref "Array" q := by
        rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hr)]
      have hq2 : arrGet s2.heap q = some vs := by rw [ht]; exact arrGet_append_list hva _
      have hql : q < s2.heap.length := arrGet_lt hq2
      have hpush : arraySendO c.mode q "<<" [v'] s2 =
          (.ok (.ref "Array" q), { s2 with heap := s2.heap.set q (.arr (vs ++ [v'])) }) := by
        simp [arraySendO, hq2, St.setHeap]
      refine ⟨.ref "Array" q, St.mk s.env s2.out (s2.heap.set q (.arr (vs ++ [v'])))
        (restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v) :: s2.frames), ?_, rfl, ?_, ?_⟩
      · rw [yieldBlkO_cons hF]
        simp at he2
        simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, hr1,
          yieldM, yieldO, hm1, hY2, dispatch_array, hpush, he2]
      · rw [ht]
        exact (HeapUpd.append _ _ _).trans (HeapUpd.set (W := (· = st.heap.length)) rfl _)
      · refine ⟨restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v), s2.frames, vs ++ [v'], rfl, ?_, ?_, ?_, ?_, ?_,
          by simp [hvl], arrGet_set_self hql _, ?_⟩
        all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
        · simp [lookup_set_ne, hr]
        · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
        · simp
        · simp
        · simp
        · have := hJe _ _ _ s.env (hJq _ _ _ (.arr (vs ++ [v'])) hJ2)
          simpa using this)
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  have hcb := callBlockO_exc (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun
  erw [hcb]
  simp only [excFix_exc]
  refine ⟨_, rfl, ?_, vs, e, F, by simpa [popFrameSt] using hJn⟩
  exact heapUpd_alloc_mono hu

/-- **`chunk` の Enumerator の `map` が予約された Symbol のキーで止まる**: `xs.chunk { |x| key }.map { |k, v| ... }` は、
`xs` の先頭の `ks.length` 個のキーが `ChunkKey` で、次のキーが予約された Symbol なら、それまでに閉じた区切り
`[キー, 要素の配列]` を順にブロックに渡したあと、`chunkReservedError`（RuntimeError）で止まる。 -/
theorem enumr_chunk_map_errK {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value} {r : String}
    (hms : NoDef ms "Enumerator#map&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hj : ks.length < ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]'(by omega)] c' s = (.ok ks[i], s))
    (hkeyr : ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[ks.length]] c' s = (.ok (.sym r), s))
    (hck : ∀ v ∈ ks, ChunkKey v) (hr : ReservedSym r)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < (chunkAccK (ks.zip ys)).2.length) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → runR (chunkAccK (ks.zip ys)).2 i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) (vs ++ [v']) s') :
    ∃ s', table ms (k + 5) (blockName "Enumerator#map") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.error chunkReservedError, s') ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧
      ∃ (vs : List Value) (e : Env) (F : List Env), J (chunkAccK (ks.zip ys)).2.length vs { s' with env := e, frames := F } := by
  have hal : a < h.length := fieldsGet_lt hf
  have hwl : w < h.length := arrGet_lt hw
  have hbl : b < h.length := arrGet_lt ha
  have hpack := ChunkErrW.mono_R (fun _ _ _ h => runRF_runR h) (enumr_chunk_pack_errK (W := (· = h.length)) (k := k) (c := c)
    hms0 hms1 hms2 (by omega) (by omega) (by omega) (fieldsGet_append_list hf _) hrecv hmeth (arrGet_append_list hw _)
    (arrGet_append_list ha _) hj hfuel
    (fun i hi k' c' s hm hu => hkey i hi k' c' s hm (heapUpd_alloc_mono hu))
    (fun k' c' s hm hu => hkeyr k' c' s hm (heapUpd_alloc_mono hu)) hck hr)
  exact enumr_map_errW hms hpack Y st J hst hJe hJh hJq hJ0 hY

end SpinelSem
