import SpinelSem.EndlessAseqLemmas
import SpinelSem.PartitionLemmas

/-!
# 終わりのない列の `take(n)`・`find`・`take_while`

docs/decisions/2026-12-05-endless-take-chunk-raise.md。約束ごと `PackUntilW`（遅くとも `N` 番目で `break` すれば止まる。
`YieldProtocol.lean`）を前提にして、Enumerator の `find`・`take_while` の一般の仕様を、自分では終わらない `%each_pack` にも
使える形にする。`take(n)` は `first(n)` と証明を共有した（`EndlessAseqLemmas.lean` の `enumr_take_untilW`）。

- `enumr_find_endW`: **Enumerator の `find` の一般の仕様**。`%each_pack` が `n` 個を渡して終わる形（`PackStopsW`）と、`N` 番目までに
  止まる形（`PackUntilW`）の両方を1つの証明で示す
- `enumr_aseq_inf_take`・`enumr_aseq_inf_find`・`enumr_aseq_inf_take_while`: 終わりのない ArithmeticSequence の当てはめ
-/

namespace SpinelSem

/-! ## Enumerator の `find` -/

/-- Enumerator の `find` の本体（Enumerable#find の `each` を `%each_pack` にしたもの）。 -/
def enumrFindBody : Expr :=
  .ite (.var enumU) (enumNeedBlockE "find" (.seq (.assign enumR .nil)
    (.seq (.sendBlock .self "%each_pack" [] [enumX] [enumX, enumY, cmpVar]
      (.ite (.yield [.var enumX]) (.seq (.assign enumR (.var enumX)) (.brk .nil)) .nil)) (.var enumR))))
    (enumNeedBlockE "find" (.seq (.assign enumF (.bool false)) (.seq (.assign enumR .nil)
      (.seq (.sendBlock .self "%each_pack" [] [enumX] [enumX, enumY, cmpVar]
        (.ite (.yield [.var enumX])
          (.seq (.assign enumF (.bool true)) (.seq (.assign enumR (.var enumX)) (.brk .nil))) .nil))
        (.ite (.orOp (.var enumF) (.isA (.var cmpA) "NilClass")) (.var enumR) (.send (.var cmpA) "call" []))))))

theorem builtinEnumTarget_enumrFind :
    builtinEnumTarget? "Enumerator#find&" =
      some (enumMethod "Enumerator" "find" [cmpA] [enumOptU] enumrFindBody, true) := by
  kernel_rfl

/-- **Enumerator の `find` の一般の仕様（2つの終わり方をまとめた形）**: 番地 `a` の Enumerator の `%each_pack` が値を順に渡す
（`R i`）とき、`find { ... }` はブロックの値が truthy でないあいだ不変条件 `J i` を進め、truthy な値が来たらその値を返す。
ブロックはヒープの末尾に足すだけで、`frames` の長さを変えない。不変条件 `J i` を、ブロックの値 `v'` が truthy なら止まったときの
性質 `S v` に、そうでなければ `J (i + 1)` にする。

- `PackStopsW`（値を `n` 個渡して終わる。途中で `break` してよい）なら、最後まで見つからなければ nil を返して `J n`、見つかれば `S v`
- `PackUntilW`（`N` 番目までに `break` すれば止まる。終わりのない列も満たす）なら、`J (N + 1)` が成り立たない（`N` 番目までに
  必ず見つかる）とき、見つけた値 `v` を返して `S v` -/
theorem enumr_find_endW {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#find&")
    {pack : Blk → St → Outcome Value}
    (hpk : pack = fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s)
    (Y : Blk) (st : St) (J : Nat → St → Prop) (S : Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hSe : ∀ v s (e : Env), S v s → S v { s with env := e })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < n) s v, J i s → HeapUpd (fun _ => False) h s.heap → R i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.frames.length = s.frames.length ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        (if v'.truthy then S v s' else J (i + 1) s')) :
    (PackStopsW (fun _ => False) pack h n R →
      ∃ v s', table ms (k + 5) (blockName "Enumerator#find") [.ref "Enumerator" a] { c with blk := some Y } st =
          (.ok v, s') ∧
        s'.env = st.env ∧ HeapUpd (fun _ => False) h s'.heap ∧ ((v = .nil ∧ J n s') ∨ S v s')) ∧
    (∀ N, n = N + 1 → PackUntilW (fun _ => False) pack h N R → (∀ s, ¬ J n s) →
      ∃ v s', table ms (k + 5) (blockName "Enumerator#find") [.ref "Enumerator" a] { c with blk := some Y } st =
          (.ok v, s') ∧
        s'.env = st.env ∧ HeapUpd (fun _ => False) h s'.heap ∧ S v s') := by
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
  let J' : Nat → St → Prop := fun i s => ∃ E F, s.frames = E :: F ∧ F.length = st.frames.length ∧
    List.lookup "%r" E = some .nil ∧ List.lookup blockMarker E = some (.bool true) ∧
    List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none ∧ J i { s with frames := F }
  let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ ∃ E F v, s.frames = E :: F ∧
    List.lookup "%r" E = some v ∧ HeapUpd (fun _ => False) st.heap s.heap ∧ S v { s with frames := F }
  have hJ'0 : J' 0 (St.mk E1 st.out st.heap (E1 :: st.frames)) :=
    ⟨E1, st.frames, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simpa using hJe _ _ E1 hJ0⟩
  have hJe' : ∀ i s (e : Env), J' i s → J' i { s with env := e } :=
    fun i s e ⟨E, F, hF, h0, h1, h2, h3, h4, h5, hJ⟩ => ⟨E, F, hF, h0, h1, h2, h3, h4, h5, hJe _ _ e hJ⟩
  have hJh' : ∀ i s (t : Heap), J' i s → J' i { s with heap := s.heap ++ t } :=
    fun i s t ⟨E, F, hF, h0, h1, h2, h3, h4, h5, hJ⟩ => ⟨E, F, hF, h0, h1, h2, h3, h4, h5, hJh _ _ t hJ⟩
  have hblk : ∀ i (_ : i < n) s v, J' i s → HeapUpd (fun _ => False) st.heap s.heap → R i s.heap v →
      (∃ v' s', YB [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd (fun _ => False) s.heap s'.heap ∧ J' (i + 1) s') ∨
      (∃ d w s', YB [v] s = (.error (.brkOut d w), s') ∧ d < (E1 :: st.frames).length ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) := by
    intro i hi s v ⟨E, F, hF, hFl, hr, hm, hx, hy, hc, hJs⟩ hus hR
    subst hYB
    have hJ1 : J i { env := E.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ hJs
    obtain ⟨v', s2, hY2, he2, hf2, ⟨t, ht⟩, hJ2⟩ := hY i hi _ v hJ1 hus hR
    have hm1 : List.lookup blockMarker (E.set "%x" v) = some (.bool true) := by
      rw [lookup_set_ne _ _ (by decide)]; exact hm
    simp at he2 hf2
    by_cases hv' : v'.truthy = true
    · right
      simp only [hv', ite_true] at hJ2
      simp only [Value.truthy] at hv'
      refine ⟨F.length, .nil, St.mk s.env s2.out s2.heap
        (restoreVars E [enumX, enumY, cmpVar] ((E.set "%x" v).set "%r" v) :: s2.frames), ?_, by simp [hFl], ?_⟩
      · rw [yieldBlkO_cons hF]
        simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
          yieldM, yieldO, hm1, hY2, hv', he2, breakM, RubyM.throw, Env.lookup_set_self, assign]
      · refine fun _ => ⟨by rw [hFl], _, s2.frames, v, rfl, ?_, ?_, ?_⟩
        · simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
          simp [lookup_set_self]
        · rw [ht]; exact hus.trans (HeapUpd.append _ _ _)
        · rename_i E'
          have := hSe _ _ E' hJ2
          simpa using this
    · left
      simp only [hv'] at hJ2
      simp only [Value.truthy] at hv'
      refine ⟨.nil, St.mk s.env s2.out s2.heap
        (restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v) :: s2.frames), ?_, rfl, ?_, ?_⟩
      · rw [yieldBlkO_cons hF]
        simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
          yieldM, yieldO, hm1, hY2, hv', he2]
      · rw [ht]; exact HeapUpd.append _ _ _
      · refine ⟨restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v), s2.frames, rfl, by rw [hf2, hFl], ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
        · simp [lookup_set_ne, hr]
        · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
        · simp
        · simp
        · simp
        · have := hJe _ _ s.env hJ2
          simpa using this
  subst hpk
  refine ⟨fun hpack => ?_, fun N hN hpack hJN => ?_⟩
  · obtain ⟨r, s', hrun, hcase⟩ := hpack YB (St.mk E1 st.out st.heap (E1 :: st.frames)) J' Q (HeapUpd.refl _ _)
      hJe' hJh' hJ'0 hblk
    rcases hcase with ⟨v', rfl, he', hu, E, F, hF, -, hr, -, -, -, -, hJn⟩ | ⟨e, rfl, he, E, F, v, hF, hr, hu, hSn⟩
    · have hcb := callBlockO_ok (st := St.mk E1 st.out st.heap st.frames) hrun hF
      simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
      erw [hcb]
      simp [hr]
      exact ⟨.nil, _, ⟨rfl, rfl⟩, rfl, hu, .inl ⟨rfl, by simpa using hJe _ _ st.env hJn⟩⟩
    · subst he
      have hcb := callBlockO_brkOut (st := St.mk E1 st.out st.heap st.frames) hrun hF
      simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
      erw [hcb]
      simp [hr]
      exact ⟨v, _, ⟨rfl, rfl⟩, rfl, hu, .inr (by simpa using hSe _ _ st.env hSn)⟩
  · obtain ⟨e, s', hrun, he, E, F, v, hF, hr, hu, hSn⟩ := hpack YB (St.mk E1 st.out st.heap (E1 :: st.frames)) J' Q
      (HeapUpd.refl _ _) hJe' hJh' hJ'0 (fun i hi s v hJ hu hR => (hblk i (by omega) s v hJ hu hR).imp_left fun hok =>
        ⟨Nat.lt_of_not_le fun hge => by
          obtain ⟨_, s', -, -, -, E, F, -, -, -, -, -, -, -, hJs⟩ := hok
          have hiN : i = N := by omega
          subst hiN
          rw [← hN] at hJs
          exact hJN _ hJs, hok⟩)
    subst he
    have hcb := callBlockO_brkOut (st := St.mk E1 st.out st.heap st.frames) hrun hF
    simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
    erw [hcb]
    simp [hr]
    exact ⟨v, _, ⟨rfl, rfl⟩, rfl, hu, by simpa using hSe _ _ st.env hSn⟩

/-! ## 終わりのない ArithmeticSequence の `find`・`take_while` -/

/-- **終わりのない ArithmeticSequence の `find`**: 番地 `a` の Enumerator が内部の配列 `[a', a', nil, s, false]`（番地 `w`）の
`%aseq_y` を覚えていれば、`find { ... }` はブロックに `a' + i * s` を順に渡し、ブロックの値が truthy になった値を返す。
ブロックの値が truthy でないあいだ不変条件 `J i` を進め、truthy なら止まったときの性質 `S` にする。`N` 番目までに必ず見つかる
（`J (N + 1)` が成り立たない）こと、`N` 番目までの値が Fixnum の範囲に収まり、`N` が燃料より小さいこと。 -/
theorem enumr_aseq_inf_find {ms : Methods} {k a w N : Nat} {fs : List (String × Value)} {a' s : Int} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Array#%aseq_y&") (hms2 : NoDef ms "Enumerator#find&")
    (hf : fieldsGet st.heap a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym aseqName)
    (hw : arrGet st.heap w = some [.int a', .int a', .nil, .int s, .bool false]) (hs : s ≠ 0)
    (hfa : fixnumOk a' = true) (hfs : fixnumOk s = true) (hfix : ∀ i ≤ N, fixnumOk (a' + i * s) = true)
    (hfuel : N < c.fuel)
    (Y : Blk) (J : Nat → St → Prop) (S : Value → St → Prop)
    (hJe : ∀ i x (e : Env), J i x → J i { x with env := e })
    (hJh : ∀ i x (t : Heap), J i x → J i { x with heap := x.heap ++ t })
    (hSe : ∀ v x (e : Env), S v x → S v { x with env := e })
    (hJ0 : J 0 st) (hJN : ∀ x, ¬ J (N + 1) x)
    (hY : ∀ i, i ≤ N → ∀ x, J i x → HeapUpd (fun _ => False) st.heap x.heap →
      ∃ v' x', Y [.int (a' + i * s)] x = (.ok v', x') ∧ x'.env = x.env ∧ x'.frames.length = x.frames.length ∧
        (∃ t, x'.heap = x.heap ++ t) ∧ (if v'.truthy then S (.int (a' + i * s)) x' else J (i + 1) x')) :
    ∃ v x', table ms (k + 5) (blockName "Enumerator#find") [.ref "Enumerator" a] { c with blk := some Y } st = (.ok v, x') ∧
      x'.env = st.env ∧ HeapUpd (fun _ => False) st.heap x'.heap ∧ S v x' :=
  (enumr_find_endW (n := N + 1) hms2 rfl Y st J S rfl hJe hJh hSe hJ0
    (fun i hi x v hJ hu hR => by simp only [infR] at hR; subst hR; exact hY i (by omega) x hJ hu)).2 N rfl
    (enumr_aseq_inf_untilW (k := k) (hms "Enumerator#%each_pack&" (by decide)) hms1 (fun h => h) (fun h => h) hf hrecv hmeth
      hw hs hfa hfs hfix hfuel) hJN

/-- **終わりのない ArithmeticSequence の `take_while`**: `find` と同じ前提で、`take_while { ... }` はブロックの値が truthy なあいだ
`a' + i * s` を新しい配列に集め、truthy でない値が来たらそこで止めて返す。`N` 番目までにブロックが truthy でない値を返す
（`J (N + 1)` が成り立たない）こと。 -/
theorem enumr_aseq_inf_take_while {ms : Methods} {k a w N : Nat} {fs : List (String × Value)} {a' s : Int} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Array#%aseq_y&") (hms2 : NoDef ms "Enumerator#take_while&")
    (hf : fieldsGet st.heap a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym aseqName)
    (hw : arrGet st.heap w = some [.int a', .int a', .nil, .int s, .bool false]) (hs : s ≠ 0)
    (hfa : fixnumOk a' = true) (hfs : fixnumOk s = true) (hfix : ∀ i ≤ N, fixnumOk (a' + i * s) = true)
    (hfuel : N < c.fuel)
    (Y : Blk) (J : Nat → List Value → St → Prop) (S : List Value → St → Prop)
    (hJe : ∀ i vs x (e : Env), J i vs x → J i vs { x with env := e })
    (hJh : ∀ i vs x (t : Heap), J i vs x → J i vs { x with heap := x.heap ++ t })
    (hJq : ∀ i vs x (o : HeapObj), J i vs x → J i vs { x with heap := x.heap.set st.heap.length o })
    (hSe : ∀ vs x (e : Env), S vs x → S vs { x with env := e })
    (hJ0 : J 0 [] st) (hJN : ∀ vs x, ¬ J (N + 1) vs x)
    (hY : ∀ i, i ≤ N → ∀ vs x, J i vs x → HeapUpd (fun j => st.heap.length ≤ j) st.heap x.heap →
      st.heap.length < x.heap.length →
      ∃ v' x', Y [.int (a' + i * s)] x = (.ok v', x') ∧ x'.env = x.env ∧ x'.frames.length = x.frames.length ∧
        (∃ t, x'.heap = x.heap ++ t) ∧
        (if v'.truthy then J (i + 1) (vs ++ [.int (a' + i * s)]) x' else S vs x')) :
    ∃ vs x', table ms (k + 5) (blockName "Enumerator#take_while") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" st.heap.length), x') ∧
      x'.env = st.env ∧ arrGet x'.heap st.heap.length = some vs ∧ HeapUpd (fun j => st.heap.length ≤ j) st.heap x'.heap ∧
      S vs x' := by
  have hal := fieldsGet_lt hf
  have hwl := arrGet_lt hw
  exact (enumr_take_while_endW (n := N + 1) hms2 (ValsOther.of_meth hf hmeth) rfl Y st J S rfl hJe hJh hJq hSe hJ0
    (fun i hi vs x v hJ hu hl hR => by simp only [infR] at hR; subst hR; exact hY i (by omega) vs x hJ hu hl)).2.2 N rfl
    (enumr_aseq_inf_untilW (W := (· = st.heap.length)) (k := k) (hms "Enumerator#%each_pack&" (by decide)) hms1
      (Nat.ne_of_lt hal) (Nat.ne_of_lt hwl) (fieldsGet_append_list hf [.arr []]) hrecv hmeth
      (arrGet_append_list hw [.arr []]) hs hfa hfs hfix hfuel) hJN

end SpinelSem
