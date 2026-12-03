import SpinelSem.SliceRunLemmas

/-!
# 段階63: ブロックを覚える `chunk` の Enumerator の `map`

docs/decisions/2026-12-03-chunk-map.md。`xs.chunk { |x| key }.map { |k, v| ... }` は、Enumerator の `map`（Enumerable の本体の
`each` を `%each_pack` にしたもの）が、呼び出しの前に作った結果の配列 `%r` に、ブロックの値を `<<` で足していく。
`<<` はヒープの決まった番地を書き換えるので、段階60 の `ChunkYields`（ブロックはヒープを末尾に伸ばすだけ）では扱えない。
そこで、書き換えてよい番地 `W` を引数にした `ChunkYieldsW`（`ChunkEachLemmas.lean`）で、段階60 の補題を示し直す。

- `chunkYieldsW_fwd`・`arr_chunk_y_yieldsW`: 受け渡しの段と、組の配列の `%chunk_y`（`W` つき）
- `enumr_chunk_pack_yieldsW`: chunk の Enumerator の `%each_pack`（Enumerable の本体が呼ぶ `each`）も区切りを順に渡す
- `enumr_map_yieldsW`: **Enumerator の `map` の一般の仕様**。`%each_pack` が値を順に渡すなら、`map` は新しい配列を作り、
  ブロックの値を順に集めたものを返す（ブロックはヒープの末尾に足すだけ。不変条件は集めた値の列も受け取る）
- `enumr_chunk_map`: 上の2つを組み合わせた、chunk の Enumerator の `map`
- 区切りの中身: `chunkRuns_flatten`（つなぐと元の要素の列）・`chunkRuns_sum_length`・`chunkRuns_ne_nil`（空の区切りはない）・
  `chunkRuns_keys_adj`（となりの区切りのキーは違う）・`chunkRuns_key_mem`（区切りのキーはどれかの要素のキー）
-/

namespace SpinelSem

set_option linter.unusedSimpArgs false

theorem HeapUpd.mono {W W' : Nat → Prop} {H H' : Heap} (hW : ∀ i, W i → W' i) (hu : HeapUpd W H H') : HeapUpd W' H H' :=
  ⟨hu.1, fun i hi hw => hu.2 i hi (fun h => hw (hW i h))⟩

/-- **受け渡しの段（書き換えてよい番地つき）**: 段階60 の `chunkYields_fwd` の `ChunkYieldsW` 版。 -/
theorem chunkYieldsW_fwd {W : Nat → Prop} {inner : Blk → St → Outcome Value} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop}
    {ls : List String} (hrs : ∀ (E : Env) (v : Value), List.lookup "%x" E = none → (∀ z ∈ ls, List.lookup z E = none) →
      restoreVars E ls (E.set "%x" v) = E)
    (hin : ChunkYieldsW W inner (fun _ => True) h n R) (call : Callee) (c0 : Ctx) :
    ChunkYieldsW W (fun Y s => callBlockO (inner (yieldBlkO [enumX] ls (denote call (.yield [.var enumX]) { c0 with blk := some Y }))) s)
      (fun s => List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "%x" s.env = none ∧
        ∀ z ∈ ls, List.lookup z s.env = none) h n R := by
  intro Y st J ⟨hm, hx, hls⟩ hst hJe hJh hJ0 hY
  let E0 := st.env
  let J' : Nat → St → Prop := fun i s => ∃ F, s.frames = E0 :: F ∧ J i { s with frames := F }
  obtain ⟨r, s', hrun, he', hh', F, hF, hJn⟩ := hin
    (yieldBlkO [enumX] ls (denote call (.yield [.var enumX]) { c0 with blk := some Y }))
    { st with frames := E0 :: st.frames } J' trivial hst
    (fun i s e ⟨F, hF, hJ⟩ => ⟨F, hF, hJe _ _ e hJ⟩)
    (fun i s t ⟨F, hF, hJ⟩ => ⟨F, hF, hJh _ _ t hJ⟩)
    ⟨st.frames, rfl, by simpa using hJ0⟩ (by
      intro i hi s v ⟨F, hF, hJs⟩ hext hR
      have hm1 : List.lookup blockMarker (E0.set "%x" v) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hJ1 : J i { env := E0.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ hJs
      obtain ⟨v', s2, hY2, he2, ht2, hJ2⟩ := hY i hi _ v hJ1 hext hR
      refine ⟨v', { s2 with env := s.env, frames := E0 :: s2.frames }, ?_, rfl, ht2, s2.frames, rfl, ?_⟩
      · rw [yieldBlkO_cons hF]
        simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, Env.lookup_set_self,
          yieldM, yieldO, hm1, hY2]
        simp at he2
        rw [he2, hrs _ _ hx hls]
      · simpa using hJe _ _ s.env hJ2)
  refine ⟨r, { s' with env := E0, frames := F }, callBlockO_ok hrun hF, rfl, hh', ?_⟩
  simpa using hJe _ _ E0 hJn

/-- 組の配列 `[xs, pr]` の `%chunk_y`（書き換えてよい番地つき）。 -/
theorem arr_chunk_y_yieldsF {W : Nat → Prop} {ms : Methods} {k w b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value}
    (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&") (hwW : ¬ W w) (hbW : ¬ W b)
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v) :
    ChunkYieldsW W (fun y s => table ms (k + 3) (blockName (methodKey "Array" chunkYName)) [.ref "Array" w]
      { c with blk := some y } s) (fun _ => True) h (chunkRuns (ks.zip ys)).length (runRF h.length (chunkRuns (ks.zip ys))) := by
  intro Y st J _ hst hJe hJh hJ0 hY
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
  have hin := arr_chunk_p_yieldsF (k := k) hms2 hbW ha hlen hfuel hkey hplain
  have hfw := chunkYieldsW_fwd (ls := [enumX]) (fun E v hx _ => restore_x_set hx v) hin (table ms (k + 2))
    { c with blk := some Y }
  obtain ⟨r, s', hr, he', hh', hJn⟩ := hfw Y (St.mk [("%block", .bool true), ("self", .ref "Array" w)] st.out
    st.heap st.frames) J ⟨rfl, rfl, by simp [enumX]⟩ hst hJe hJh (by simpa using hJe _ _ _ hJ0) hY
  dsimp only [blockM] at hr ⊢
  simp only [denote] at hr
  rw [hr]
  exact ⟨r, _, rfl, rfl, hh', by simpa using hJe _ _ st.env hJn⟩

/-- **`chunk` の Enumerator の `%each_pack`**（Enumerable の本体が呼ぶ `each`。書き換えてよい番地つき）: 番地 `a` の Enumerator が
組の配列 `[xs, pr]`（番地 `w`）の `%chunk_y` を覚えていれば、`xs` の区切りを順にブロックに渡す。 -/
theorem enumr_chunk_pack_yieldsF {W : Nat → Prop} {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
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
    ChunkYieldsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (chunkRuns (ks.zip ys)).length (runRF h.length (chunkRuns (ks.zip ys))) := by
  intro Y st J _ hst hJe hJh hJ0 hY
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
  have hin := arr_chunk_y_yieldsF (k := k) (c := c) hms1 hms2 hwW hbW hw ha hlen hfuel hkey hplain
  have hfw := chunkYieldsW_fwd (ls := [enumX, enumY]) (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v)
    hin (table ms (k + 3)) { c with blk := some Y }
  obtain ⟨r, s', hr, he', hh', hJn⟩ := hfw Y (St.mk [("%block", .bool true), ("self", .ref "Enumerator" a)] st.out
    st.heap st.frames) J ⟨rfl, rfl, by simp [enumX, enumY]⟩ hst hJe hJh (by simpa using hJe _ _ _ hJ0) hY
  dsimp only [blockM] at hr ⊢
  simp only [denote] at hr
  dsimp only [chunkYName] at hr
  rw [hr]
  exact ⟨r, _, rfl, rfl, hh', by simpa using hJe _ _ st.env hJn⟩

/-- 段階63 の形（`runR`）。段階64 で `arr_chunk_y_yieldsF` の系にした（主張は変えていない）。 -/
theorem arr_chunk_y_yieldsW {W : Nat → Prop} {ms : Methods} {k w b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value}
    (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&") (hwW : ¬ W w) (hbW : ¬ W b)
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v) :
    ChunkYieldsW W (fun y s => table ms (k + 3) (blockName (methodKey "Array" chunkYName)) [.ref "Array" w]
      { c with blk := some y } s) (fun _ => True) h (chunkRuns (ks.zip ys)).length (runR (chunkRuns (ks.zip ys))) :=
  ChunkYieldsW.mono_R (fun _ _ _ h => runRF_runR h) (arr_chunk_y_yieldsF hms1 hms2 hwW hbW hw ha hlen hfuel hkey hplain)

/-- 段階63 の形（`runR`）。段階64 で `enumr_chunk_pack_yieldsF` の系にした（主張は変えていない）。 -/
theorem enumr_chunk_pack_yieldsW {W : Nat → Prop} {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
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
    ChunkYieldsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (chunkRuns (ks.zip ys)).length (runR (chunkRuns (ks.zip ys))) :=
  ChunkYieldsW.mono_R (fun _ _ _ h => runRF_runR h)
    (enumr_chunk_pack_yieldsF hms0 hms1 hms2 haW hwW hbW hf hrecv hmeth hw ha hlen hfuel hkey hplain)

/-- Enumerator の `map` の本体（Enumerable の `map` の `each` を `%each_pack` にしたもの）。 -/
def enumrMapBody : Expr :=
  enumNeedBlockE "map" (.seq (.assign enumR (.arr []))
    (.seq (.sendBlock .self "%each_pack" [] [enumX] [enumX, enumY, cmpVar] (enumPushE enumR (.yield [.var enumX]))) (.var enumR)))
theorem builtinEnumTarget_enumrMap :
    builtinEnumTarget? "Enumerator#map&" = some (enumMethod "Enumerator" "map" [] [] enumrMapBody, true) := by
  with_unfolding_all rfl

/-- **Enumerator の `map` の一般の仕様**: 番地 `a` の Enumerator の `%each_pack` が、`map` の作る結果の配列（番地 `h.length`）を
書き換えてよい形で `n` 個の値を順に渡すなら（`ChunkYieldsW`）、`map { ... }` は新しい配列を作り、ブロックの値を順に集めて返す。
ブロックはヒープの末尾に足すだけで、不変条件 `J i vs`（`vs` はそれまでに集めた値）を `J (i + 1) (vs ++ [v'])` に進めるものとする。
`J` は環境・ヒープの末尾への追加・結果の配列の書き換えで変わらないものとする。 -/
theorem enumr_map_yieldsW {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#map&")
    (hpack : ChunkYieldsW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) (h ++ [.arr []]) n R)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) (vs ++ [v']) s') :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#map") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ vs.length = n ∧ arrGet s'.heap h.length = some vs ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ J n vs s' := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : enumrMapBody.hasProcRet = false := by decide
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrMap]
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
  obtain ⟨r, s', hrun, he', hu, E, F, vs, hF, hr, hm, hx, hy, hc, hvl, hva, hJn⟩ := hpack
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
  have hcb := callBlockO_ok (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun hF
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  erw [hcb]
  simp only [hr]
  refine ⟨vs, _, rfl, rfl, hvl, hva, ?_, ?_⟩
  · exact HeapUpd.mono (fun j (hj : j = st.heap.length) => Nat.le_of_eq hj.symm) ((HeapUpd.append _ _ _).trans hu)
  · have := hJe _ _ _ st.env hJn
    simpa using this

/-- 末尾に空の配列を足して、その番地だけを書き換えたヒープは、元のヒープの番地を変えていない。 -/
theorem heapUpd_alloc_mono {h H : Heap} (hu : HeapUpd (· = h.length) (h ++ [HeapObj.arr []]) H) :
    HeapUpd (fun j => h.length ≤ j) h H :=
  HeapUpd.mono (fun j (hj : j = h.length) => Nat.le_of_eq hj.symm) ((HeapUpd.append _ _ _).trans hu)

/-- **`chunk` の Enumerator の `map`**: `xs.chunk { |x| key }.map { |k, v| ... }` は、区切り `[キー, 要素の配列]` を順にブロックに渡し、
ブロックの値を集めた新しい配列を返す。キーの Proc は状態を変えず、ブロックはヒープの末尾に足すだけのもの。 -/
theorem enumr_chunk_map {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value}
    (hms : NoDef ms "Enumerator#map&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < (chunkRuns (ks.zip ys)).length) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → runR (chunkRuns (ks.zip ys)) i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) (vs ++ [v']) s') :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#map") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ vs.length = (chunkRuns (ks.zip ys)).length ∧ arrGet s'.heap h.length = some vs ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ J (chunkRuns (ks.zip ys)).length vs s' := by
  have hal : a < h.length := fieldsGet_lt hf
  have hwl : w < h.length := arrGet_lt hw
  have hbl : b < h.length := arrGet_lt ha
  have hpack := enumr_chunk_pack_yieldsW (W := (· = h.length)) (k := k) (c := c) hms0 hms1 hms2
    (by omega) (by omega) (by omega) (fieldsGet_append_list hf _) hrecv hmeth (arrGet_append_list hw _)
    (arrGet_append_list ha _) hlen hfuel
    (fun i hi k' c' s hm hu => hkey i hi k' c' s hm (heapUpd_alloc_mono hu)) hplain
  exact enumr_map_yieldsW hms hpack Y st J hst hJe hJh hJq hJ0 hY

/-! ### `chunk` の区切りの中身（`chunkRuns` の性質） -/

/-- 途中の状態の区切りの要素をつないだもの。 -/
def chunkFlat (st : ChunkSt) : List Value := ((st.2 ++ st.1.toList).map (·.2)).flatten

theorem chunkStep_flat (st : ChunkSt) (kx : Value × Value) : chunkFlat (chunkStep st kx) = chunkFlat st ++ [kx.2] := by
  obtain ⟨cur, acc⟩ := st
  obtain ⟨k, x⟩ := kx
  cases cur with
  | none => simp [chunkStep, chunkFlat]
  | some ws =>
    obtain ⟨w, s⟩ := ws
    by_cases h : w = k <;> simp [chunkStep, chunkFlat, h]

theorem foldl_chunkStep_flat (l : List (Value × Value)) (st : ChunkSt) :
    chunkFlat (l.foldl chunkStep st) = chunkFlat st ++ l.map (·.2) := by
  induction l generalizing st with
  | nil => simp
  | cons kx l ih => simp [List.foldl, ih, chunkStep_flat]

/-- **区切りをつなぐと元の要素の列**。 -/
theorem chunkRuns_flatten (kxs : List (Value × Value)) :
    ((chunkRuns kxs).map (·.2)).flatten = kxs.map (·.2) := by
  have := foldl_chunkStep_flat kxs (none, [])
  simpa [chunkFlat, chunkAcc, chunkRuns] using this

/-- 区切りの長さの和は要素の数。 -/
theorem chunkRuns_sum_length (kxs : List (Value × Value)) :
    ((chunkRuns kxs).map (·.2.length)).sum = kxs.length := by
  have h := congrArg List.length (chunkRuns_flatten kxs)
  rw [List.length_flatten] at h
  simpa [Function.comp_def] using h

/-- 途中の状態のどの区切りも空でない。 -/
def ChunkNe (st : ChunkSt) : Prop := ∀ r ∈ st.2 ++ st.1.toList, r.2 ≠ []

theorem chunkStep_ne {st : ChunkSt} (h : ChunkNe st) (kx : Value × Value) : ChunkNe (chunkStep st kx) := by
  obtain ⟨cur, acc⟩ := st
  obtain ⟨k, x⟩ := kx
  cases cur with
  | none =>
    intro r hr
    simp [chunkStep] at hr
    rcases hr with hr | rfl
    · exact h r (by simp [hr])
    · simp
  | some ws =>
    obtain ⟨w, s⟩ := ws
    by_cases hw : w = k
    · intro r hr
      simp [chunkStep, hw] at hr
      rcases hr with hr | rfl
      · exact h r (by simp [hr])
      · simp
    · intro r hr
      simp [chunkStep, hw] at hr
      rcases hr with hr | rfl | rfl
      · exact h r (by simp [hr])
      · exact h _ (by simp)
      · simp

/-- **どの区切りも空でない**。 -/
theorem chunkRuns_ne_nil (kxs : List (Value × Value)) : ∀ r ∈ chunkRuns kxs, r.2 ≠ [] := by
  have : ∀ (l : List (Value × Value)) st, ChunkNe st → ChunkNe (l.foldl chunkStep st) := by
    intro l
    induction l with
    | nil => intro st h; exact h
    | cons kx l ih => intro st h; exact ih _ (chunkStep_ne h kx)
  have h := this kxs (none, []) (by intro r hr; simp at hr)
  intro r hr
  exact h r (by simpa [chunkRuns, chunkAcc] using hr)

/-- 途中の状態のキーの並びは、となりどうしで違う（ためている区切りがなければ、渡し終えた区切りもない）。 -/
def ChunkKeys (st : ChunkSt) : Prop := AdjAll (· ≠ ·) ((st.2 ++ st.1.toList).map (·.1)) ∧ (st.1 = none → st.2 = [])

theorem chunkStep_keys {st : ChunkSt} (h : ChunkKeys st) (kx : Value × Value) : ChunkKeys (chunkStep st kx) := by
  obtain ⟨cur, acc⟩ := st
  obtain ⟨k, x⟩ := kx
  obtain ⟨hadj, hnone⟩ := h
  cases cur with
  | none =>
    have hacc : acc = [] := hnone rfl
    subst hacc
    simp [ChunkKeys, chunkStep]
  | some ws =>
    obtain ⟨w, s⟩ := ws
    by_cases hw : w = k
    · subst hw
      simpa [ChunkKeys, chunkStep] using hadj
    · simp only [ChunkKeys, chunkStep, hw, ite_false]
      refine ⟨?_, by simp⟩
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.singleton_append] at hadj ⊢
      rw [show acc.map (·.1) ++ w :: [k] = (acc.map (·.1) ++ [w]) ++ [k] by simp, adjAll_concat]
      refine ⟨by simpa using hadj, ?_⟩
      intro v hv
      simp at hv
      subst hv; exact hw

/-- **となりの区切りのキーは違う**（`chunk` は同じキーが続くところをまとめる）。 -/
theorem chunkRuns_keys_adj (kxs : List (Value × Value)) : AdjAll (· ≠ ·) ((chunkRuns kxs).map (·.1)) := by
  have : ∀ (l : List (Value × Value)) st, ChunkKeys st → ChunkKeys (l.foldl chunkStep st) := by
    intro l
    induction l with
    | nil => intro st h; exact h
    | cons kx l ih => intro st h; exact ih _ (chunkStep_keys h kx)
  have h := (this kxs (none, []) (by simp [ChunkKeys])).1
  simpa [chunkRuns, chunkAcc] using h


/-- 途中の状態のどの区切りのキーも、どれかの要素のキー。 -/
def ChunkKeyMem (kxs : List (Value × Value)) (st : ChunkSt) : Prop := ∀ r ∈ st.2 ++ st.1.toList, r.1 ∈ kxs.map (·.1)

theorem chunkStep_keyMem {kxs : List (Value × Value)} {st : ChunkSt} (h : ChunkKeyMem kxs st) {kx : Value × Value}
    (hkx : kx ∈ kxs) : ChunkKeyMem kxs (chunkStep st kx) := by
  obtain ⟨cur, acc⟩ := st
  obtain ⟨k, x⟩ := kx
  have hk : k ∈ kxs.map (·.1) := List.mem_map.2 ⟨(k, x), hkx, rfl⟩
  cases cur with
  | none =>
    intro r hr
    simp [chunkStep] at hr
    rcases hr with hr | rfl
    · exact h r (by simp [hr])
    · exact hk
  | some ws =>
    obtain ⟨w, s⟩ := ws
    by_cases hw : w = k
    · intro r hr
      simp [chunkStep, hw] at hr
      rcases hr with hr | rfl
      · exact h r (by simp [hr])
      · exact hk
    · intro r hr
      simp [chunkStep, hw] at hr
      rcases hr with hr | rfl | rfl
      · exact h r (by simp [hr])
      · exact h _ (by simp)
      · exact hk

/-- **区切りのキーは、どれかの要素のキー**。 -/
theorem chunkRuns_key_mem (kxs : List (Value × Value)) : ∀ r ∈ chunkRuns kxs, r.1 ∈ kxs.map (·.1) := by
  have : ∀ (l : List (Value × Value)), (∀ kx ∈ l, kx ∈ kxs) → ∀ st, ChunkKeyMem kxs st →
      ChunkKeyMem kxs (l.foldl chunkStep st) := by
    intro l
    induction l with
    | nil => intro _ st h; exact h
    | cons kx l ih =>
      intro hl st h
      exact ih (fun y hy => hl y (by simp [hy])) _ (chunkStep_keyMem h (hl kx (by simp)))
  have h := this kxs (fun _ h => h) (none, []) (by intro r hr; simp at hr)
  intro r hr
  exact h r (by simpa [chunkRuns, chunkAcc] using hr)

end SpinelSem
