import SpinelSem.EndlessIndexLemmas
import SpinelSem.WithIndexLemmas

/-!
# 段階103: 終わりのない列の `with_index(offset)` と、`with_index` の Enumerator の `each`

docs/decisions/2026-12-05-endless-with-index.md。段階102 の `enumr_each_with_index_untilW` は添字を 0 から数える
`each_with_index` だけだった。添字を `o` から数える `with_index(o) { ... }` と、ブロックなしの `with_index(o)`・`each_with_index` が
返す Enumerator の `each { ... }` を、同じ本体の繰り返し `wi_core_untilW`（`EndlessIndexLemmas.lean`）から示す。

- `enumr_with_index_untilW`: **Enumerator の `with_index(o)` の一般の仕様（自分では終わらない形）**
- `enumr_wi_each_untilW`: **`with_index(o)` の Enumerator の `each` の一般の仕様**（段階103 で意味論に足した `%with_index_each`。
  覚えた Enumerator がブロックの値を使うメソッドなら意味論の対象外）
- `enumr_aseq_inf_with_index`・`enumr_aseq_inf_wi_each`: 終わりのない ArithmeticSequence の当てはめ
- `enumr_first_zero`: どの Enumerator でも `first(0)`・`take(0)` は `each` を呼ばずに新しい空の配列を返す
-/

namespace SpinelSem

/-- **Enumerator の `with_index(o)` の一般の仕様（自分では終わらない形）**: 番地 `a` の Enumerator の `%each_pack` が、遅くとも `N` 番目で
`break` すれば止まる形（`PackUntilW`）で値を順に渡す（`R i`）とき、`with_index(o) { |v, i| ... }` は `i` 番目の値と添字 `o + i` を
ブロックに渡す。ブロックは `N` より前では成功して不変条件を進めるか `break w` で抜け、遅くとも `N` 番目で抜ける。そのとき
`with_index(o)` はその `brkOut d w` を、ブロックが抜けたときの状態のまま返す。`enumr_each_with_index_untilW` の添字を `o` から数える形。
添字 `o + j`（`j ≤ N`）が整数のモードに収まること。 -/
theorem enumr_with_index_untilW {ms : Methods} {k a N : Nat} {c : Ctx}
    {h : Heap} {R : Nat → Heap → Value → Prop} {o : Int}
    (hms : NoDef ms "Enumerator#with_index&")
    (hfit : ∀ j : Nat, j ≤ N → Fits c.mode (o + j))
    (hpack : PackUntilW (fun _ => False) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) h N R)
    (Y : Blk) (st : St) (J : Nat → St → Prop) (Q : Nat → Value → St → Prop) (hst : ∃ t, st.heap = h ++ t)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i, i ≤ N → ∀ s v, J i s → s.frames.length = st.frames.length → (∃ t, s.heap = h ++ t) → R i s.heap v →
      (i < N ∧ ∃ v' s', Y [v, .int (o + i)] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.frames.length = s.frames.length ∧
        (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s') ∨
      (∃ d w s', Y [v, .int (o + i)] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        Q d w s')) :
    ∃ d w s', table ms (k + 5) (blockName "Enumerator#with_index") [.ref "Enumerator" a, .int o] { c with blk := some Y } st =
        (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ (∃ t, s'.heap = h ++ t) ∧ Q d w s' := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : (enumrWithIndexE ((Expr.var enumU).ite (Expr.int 0) (Expr.var cmpA))).hasProcRet = false := by decide
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_withIndex]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, Methods.find?]
  simp only [hpr, withHomeO_false]
  simp [enumrWithIndexE, denote, rubym, selfKey, cmpA, enumU, blockGivenM, blockMarker, isAM]
  simp [enumI, Env.set, Env.lookup, List.lookup, List.filter, selfVal, evalSelf, liftE, denoteArgs_nil]
  simp [selfKey]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  generalize hYB : yieldBlkO _ _ _ = YB
  have hYB' : yieldBlkO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 4)) wiBodyE { c with blk := some Y }) = YB := by
    rw [← hYB]; congr 1; simp [wiBodyE, denote, rubym, enumI]
  subst hYB'
  obtain ⟨d, w, s', hrun, hd, ht, hQ⟩ := wi_core_untilW hfit hpack Y st
    [("%i", Value.int o), ("%block", Value.bool true), ("self", Value.ref "Enumerator" a), ("%a", Value.int o)]
    rfl rfl rfl rfl rfl J Q hst hJe hJh hJ0 hY
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  erw [hrun]
  exact ⟨d, w, s', rfl, hd, ht, hQ⟩


theorem builtinEnumTarget_wiEach :
    builtinEnumTarget? "Enumerator#%with_index_each&" = some (enumMethod "Enumerator" "%with_index_each" [cmpA] []
      (.caseWhen (.ivar enumrMeth) [enumrValueKinds.map CasePat.sym]
       [outOfModelE "Enumerator#each on a with_index of a method that uses the block value", enumrWithIndexE (.var cmpA)]), true) := by
  with_unfolding_all rfl

/-- 値を2つ受けてそのまま `yield` するブロック `|%x, %y| yield %x, %y` の1回ぶん（外のブロックが値を返す場合）。 -/
theorem fwdBlk2_ok {call : Callee} {c0 : Ctx} {Y : Blk} {E0 : Env} {F : List Env} {s s2 : St} {v u v' : Value}
    (hm : List.lookup blockMarker E0 = some (.bool true)) (hx : List.lookup "%x" E0 = none)
    (hy : List.lookup "%y" E0 = none) (hF : s.frames = E0 :: F)
    (hY2 : Y [v, u] { env := (E0.set "%x" v).set "%y" u, out := s.out, heap := s.heap, frames := F } = (.ok v', s2))
    (he2 : s2.env = (E0.set "%x" v).set "%y" u) :
    yieldBlkO [enumX, enumY] [enumX, enumY] (denote call (.yield [.var enumX, .var enumY]) { c0 with blk := some Y }) [v, u] s =
      (.ok v', { s2 with env := s.env, frames := E0 :: s2.frames }) := by
  have hm1 : List.lookup blockMarker ((E0.set "%x" v).set "%y" u) = some (.bool true) := by
    rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hm
  have hxv : List.lookup "%x" ((E0.set "%x" v).set "%y" u) = some v := by
    rw [lookup_set_ne _ _ (by decide), lookup_set_self]
  rw [yieldBlkO_cons hF]
  simp [bindParams, yieldArgs, enumX, enumY, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, Env.lookup_set_self,
    Env.lookup_of_lookup hxv, yieldM, yieldO, hm1, hY2]
  rw [he2]
  simp [restoreVars, hx, hy, Env.set, filter_ne_of_lookup_none hx, filter_ne_of_lookup_none hy]

/-- 値を2つ受けてそのまま `yield` するブロックの1回ぶん（外のブロックが `break` する場合）。 -/
theorem fwdBlk2_brk {call : Callee} {c0 : Ctx} {Y : Blk} {E0 : Env} {F : List Env} {s s2 : St} {v u w : Value} {d : Nat}
    (hm : List.lookup blockMarker E0 = some (.bool true)) (hF : s.frames = E0 :: F)
    (hY2 : Y [v, u] { env := (E0.set "%x" v).set "%y" u, out := s.out, heap := s.heap, frames := F } = (.error (.brkOut d w), s2)) :
    yieldBlkO [enumX, enumY] [enumX, enumY] (denote call (.yield [.var enumX, .var enumY]) { c0 with blk := some Y }) [v, u] s =
      (.error (.brkOut d w), s2) := by
  have hm1 : List.lookup blockMarker ((E0.set "%x" v).set "%y" u) = some (.bool true) := by
    rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hm
  have hxv : List.lookup "%x" ((E0.set "%x" v).set "%y" u) = some v := by
    rw [lookup_set_ne _ _ (by decide), lookup_set_self]
  rw [yieldBlkO_cons hF]
  simp [bindParams, yieldArgs, enumX, enumY, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, Env.lookup_set_self,
    Env.lookup_of_lookup hxv, yieldM, yieldO, hm1, hY2]

/-- **`with_index(o)` の Enumerator の `each` の一般の仕様（自分では終わらない形）**: 番地 `a` の Enumerator が、番地 `b` の
Enumerator の `with_index(o)` を覚えていて、`b` がブロックの値を使うメソッドを覚えていなければ、`each { |v, i| ... }` は `b` の
`with_index(o) { |v, i| ... }` と同じく、`b` の `%each_pack` の `i` 番目の値と添字 `o + i` をブロックに渡し、ブロックが `break` で
抜けたところで止まる。 -/
theorem enumr_wi_each_untilW {ms : Methods} {k a b N : Nat} {fs fsb : List (String × Value)} {sm : String} {c : Ctx}
    {h : Heap} {R : Nat → Heap → Value → Prop} {o : Int}
    (hms0 : NoDef ms "Enumerator#each&") (hms1 : NoDef ms "Enumerator#%with_index_each&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "with_index") (harg : Env.lookup fs enumrArg = .int o)
    (hfb : fieldsGet h b = some fsb) (hmb : Env.lookup fsb enumrMeth = .sym sm)
    (hcs : patsMatch c.mode (.sym sm) (enumrValueKinds.map CasePat.sym) = .ok false)
    (hfit : ∀ j : Nat, j ≤ N → Fits c.mode (o + j))
    (hpack : PackUntilW (fun _ => False) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" b] { c with blk := some y } s) h N R)
    (Y : Blk) (st : St) (J : Nat → St → Prop) (Q : Nat → Value → St → Prop) (hst : ∃ t, st.heap = h ++ t)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i, i ≤ N → ∀ s v, J i s → s.frames.length = st.frames.length → (∃ t, s.heap = h ++ t) → R i s.heap v →
      (i < N ∧ ∃ v' s', Y [v, .int (o + i)] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.frames.length = s.frames.length ∧
        (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s') ∨
      (∃ d w s', Y [v, .int (o + i)] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        Q d w s')) :
    ∃ d w s', table ms (k + 6) (blockName "Enumerator#each") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ (∃ t, s'.heap = h ++ t) ∧ Q d w s' := by
  obtain ⟨t0, ht0⟩ := hst
  have hf' : fieldsGet st.heap a = some fs := by rw [ht0]; exact fieldsGet_append_list hf _
  have hfb' : fieldsGet st.heap b = some fsb := by rw [ht0]; exact fieldsGet_append_list hfb _
  obtain ⟨h1, h2, h3⟩ := hms0
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrEach]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, enumrEachE, Methods.find?]
  have hpr : (Expr.blockGiven.ite
                    ((Expr.ivar enumrMeth).caseWhen (List.map (fun k => [CasePat.sym k.fst]) enumrKinds)
                      (List.map (enumrCallE false) enumrKinds ++ [outOfModelE "Enumerator of this method"]))
                    Expr.self).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf', hmeth]
  have hcs17 : caseSelect c.mode (Value.sym "with_index") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 17 := by
    cases c.mode <;> rfl
  simp only [hcs17, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE false)) _ 17 (by decide)]
  simp [enumrKinds, enumrCallE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf', hrecv, harg, denoteArgs_cons,
    denoteArgs_nil, List.lookup]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  generalize hFW : yieldBlkO _ _ _ = FW
  have hFW' : yieldBlkO [enumX, enumY] [enumX, enumY]
      (denote (table ms (k + 5)) (.yield [.var enumX, .var enumY]) { c with blk := some Y }) = FW := by
    rw [← hFW]; congr 1
  clear hFW
  -- `%with_index_each`
  obtain ⟨w1, w2, w3⟩ := hms1
  simp only [callBlockO]
  rw [show k + 5 = (k + 4) + 1 by omega, table_succ]
  simp only [blockName] at w1 w2 w3 ⊢
  simp [invokeO, w1, w2, w3, procCallName, builtinEnumTarget_wiEach]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, Methods.find?]
  have hpr2 : (Expr.caseWhen (.ivar enumrMeth) [enumrValueKinds.map CasePat.sym]
        [outOfModelE "Enumerator#each on a with_index of a method that uses the block value", enumrWithIndexE (.var cmpA)]).hasProcRet = false := by
    decide
  simp only [hpr2, withHomeO_false]
  simp [denote, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, cmpA, hfb', hmb]
  simp only [hcs]
  simp [pickM, denoteList, enumrWithIndexE, denote, rubym, liftE, Env.set, enumI, blockGivenM, blockMarker, List.lookup,
    selfVal, evalSelf, denoteArgs_nil, bindO, catchRetO, selfKey, isAM]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  generalize hYB : yieldBlkO _ _ _ = YB
  have hYB' : yieldBlkO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 4)) wiBodyE { c with blk := some FW }) = YB := by
    rw [← hYB]; congr 1; simp [wiBodyE, denote, rubym, enumI]
  subst hYB'
  let E0 : Env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  let st0 : St := ⟨E0, st.out, st.heap, E0 :: st.frames⟩
  let J0 : Nat → St → Prop := fun i s => ∃ E F, s.frames = E :: F ∧ F.length = st.frames.length ∧
    List.lookup blockMarker E = some (.bool true) ∧ List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧
    J i { s with frames := F }
  have hJ00 : J0 0 st0 := by
    refine ⟨E0, st.frames, rfl, rfl, rfl, rfl, rfl, ?_⟩
    have := hJe _ _ E0 hJ0
    simpa using this
  obtain ⟨d, w, s', hrun, -, ht, hd, hQ⟩ := wi_core_untilW hfit hpack FW st0
    [("%i", .int o), ("%block", .bool true), ("self", .ref "Enumerator" b), ("%a", .int o)] rfl rfl rfl rfl rfl J0 (fun d w s => d < st.frames.length ∧ Q d w s)
    ⟨t0, ht0⟩
    (fun i s e ⟨E, F, hF, hFl, h1, h2, h3, hJ⟩ => ⟨E, F, hF, hFl, h1, h2, h3, hJe _ _ e hJ⟩)
    (fun i s t ⟨E, F, hF, hFl, h1, h2, h3, hJ⟩ => ⟨E, F, hF, hFl, h1, h2, h3, hJh _ _ t hJ⟩)
    hJ00 (by
      intro i hi s v ⟨E, F, hF, hFl, hm, hx, hy, hJs⟩ _ hus hR
      have hJ1 : J i { env := (E.set "%x" v).set "%y" (.int (o + i)), out := s.out, heap := s.heap, frames := F } :=
        hJe _ _ _ hJs
      rcases hY i hi _ v hJ1 hFl hus hR with
        ⟨hiN, v', s2, hY2, he2, hf2, ⟨t, ht⟩, hJ2⟩ | ⟨d, w, s2, hY2, hd, ⟨t, ht⟩, hQ2⟩
      · left
        refine ⟨hiN, v', { s2 with env := s.env, frames := E :: s2.frames }, ?_, rfl, ?_, ⟨t, ht⟩, ?_⟩
        · subst hFW'; exact fwdBlk2_ok hm hx hy hF hY2 he2
        · simp at hf2; simp [hF, hf2]
        · refine ⟨E, s2.frames, rfl, by simp at hf2; rw [hf2, hFl], hm, hx, hy, ?_⟩
          have := hJe _ _ s.env hJ2
          simpa using this
      · right
        refine ⟨d, w, s2, ?_, by simp [st0]; omega, ⟨t, ht⟩, hd, hQ2⟩
        subst hFW'; exact fwdBlk2_brk hm hF hY2)
  have hdn : d ≠ st.frames.length := by omega
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  erw [hrun]
  exact ⟨d, w, s', by simp [hdn], hd, ht, hQ⟩


/-! ## 終わりのない ArithmeticSequence の当てはめ -/

/-- **終わりのない ArithmeticSequence の `with_index(o)`**: 番地 `a` の Enumerator が内部の配列 `[a', a', nil, s, false]`（番地 `w`）の
`%aseq_y` を覚えていれば、`with_index(o) { |v, i| ... }` はブロックに `a' + i * s` と添字 `o + i` を順に渡す。ブロックは `N` より前では
成功して不変条件を進めるか `break` で抜け、遅くとも `N` 番目で抜けること。値が Fixnum の範囲に収まり、`N` が燃料より小さく、
添字が整数のモードに収まること。 -/
theorem enumr_aseq_inf_with_index {ms : Methods} {k a w N : Nat} {fs : List (String × Value)} {a' s o : Int} {c : Ctx}
    {st : St}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Array#%aseq_y&") (hms2 : NoDef ms "Enumerator#with_index&")
    (hf : fieldsGet st.heap a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym aseqName)
    (hw : arrGet st.heap w = some [.int a', .int a', .nil, .int s, .bool false]) (hs : s ≠ 0)
    (hfa : fixnumOk a' = true) (hfs : fixnumOk s = true) (hfix : ∀ i ≤ N, fixnumOk (a' + i * s) = true)
    (hfuel : N < c.fuel) (hfit : ∀ j : Nat, j ≤ N → Fits c.mode (o + j))
    (Y : Blk) (J : Nat → St → Prop) (Q : Nat → Value → St → Prop)
    (hJe : ∀ i x (e : Env), J i x → J i { x with env := e })
    (hJh : ∀ i x (t : Heap), J i x → J i { x with heap := x.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i, i ≤ N → ∀ x, J i x → x.frames.length = st.frames.length → (∃ t, x.heap = st.heap ++ t) →
      (i < N ∧ ∃ v' x', Y [.int (a' + i * s), .int (o + i)] x = (.ok v', x') ∧ x'.env = x.env ∧
        x'.frames.length = x.frames.length ∧ (∃ t, x'.heap = x.heap ++ t) ∧ J (i + 1) x') ∨
      (∃ d v x', Y [.int (a' + i * s), .int (o + i)] x = (.error (.brkOut d v), x') ∧ d < st.frames.length ∧
        (∃ t, x'.heap = x.heap ++ t) ∧ Q d v x')) :
    ∃ d v x', table ms (k + 5) (blockName "Enumerator#with_index") [.ref "Enumerator" a, .int o] { c with blk := some Y } st =
        (.error (.brkOut d v), x') ∧ d < st.frames.length ∧ (∃ t, x'.heap = st.heap ++ t) ∧ Q d v x' :=
  enumr_with_index_untilW hms2 hfit
    (enumr_aseq_inf_untilW (k := k) (hms "Enumerator#%each_pack&" (by decide)) hms1 (fun h => h) (fun h => h) hf hrecv hmeth
      hw hs hfa hfs hfix hfuel)
    Y st J Q ⟨[], by simp⟩ hJe hJh hJ0
    (fun i hi x v hJ hfl hh hR => by simp only [infR] at hR; subst hR; exact hY i hi x hJ hfl hh)

/-- **終わりのない ArithmeticSequence の `with_index(o)` の Enumerator の `each`**: 番地 `a` の Enumerator が、終わりのない
ArithmeticSequence（番地 `b`、内部の配列は番地 `w`）の `with_index(o)` を覚えていれば、`each { |v, i| ... }` は
`enumr_aseq_inf_with_index` と同じく `a' + i * s` と添字 `o + i` をブロックに渡す（`a.step(nil, s).with_index(o).each { ... }`、
`o = 0` なら `a.step(nil, s).each_with_index.each { ... }`）。 -/
theorem enumr_aseq_inf_wi_each {ms : Methods} {k a b w N : Nat} {fs fsb : List (String × Value)} {a' s o : Int} {c : Ctx}
    {st : St}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Array#%aseq_y&") (hms2 : NoDef ms "Enumerator#each&")
    (hms3 : NoDef ms "Enumerator#%with_index_each&")
    (hf : fieldsGet st.heap a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "with_index") (harg : Env.lookup fs enumrArg = .int o)
    (hfb : fieldsGet st.heap b = some fsb) (hrecvb : Env.lookup fsb enumrRecv = .ref "Array" w)
    (hmethb : Env.lookup fsb enumrMeth = .sym aseqName)
    (hw : arrGet st.heap w = some [.int a', .int a', .nil, .int s, .bool false]) (hs : s ≠ 0)
    (hfa : fixnumOk a' = true) (hfs : fixnumOk s = true) (hfix : ∀ i ≤ N, fixnumOk (a' + i * s) = true)
    (hfuel : N < c.fuel) (hfit : ∀ j : Nat, j ≤ N → Fits c.mode (o + j))
    (Y : Blk) (J : Nat → St → Prop) (Q : Nat → Value → St → Prop)
    (hJe : ∀ i x (e : Env), J i x → J i { x with env := e })
    (hJh : ∀ i x (t : Heap), J i x → J i { x with heap := x.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i, i ≤ N → ∀ x, J i x → x.frames.length = st.frames.length → (∃ t, x.heap = st.heap ++ t) →
      (i < N ∧ ∃ v' x', Y [.int (a' + i * s), .int (o + i)] x = (.ok v', x') ∧ x'.env = x.env ∧
        x'.frames.length = x.frames.length ∧ (∃ t, x'.heap = x.heap ++ t) ∧ J (i + 1) x') ∨
      (∃ d v x', Y [.int (a' + i * s), .int (o + i)] x = (.error (.brkOut d v), x') ∧ d < st.frames.length ∧
        (∃ t, x'.heap = x.heap ++ t) ∧ Q d v x')) :
    ∃ d v x', table ms (k + 6) (blockName "Enumerator#each") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.error (.brkOut d v), x') ∧ d < st.frames.length ∧ (∃ t, x'.heap = st.heap ++ t) ∧ Q d v x' :=
  enumr_wi_each_untilW hms2 hms3 hf hrecv hmeth harg hfb hmethb (by cases c.mode <;> rfl) hfit
    (enumr_aseq_inf_untilW (k := k) (hms "Enumerator#%each_pack&" (by decide)) hms1 (fun h => h) (fun h => h) hfb hrecvb
      hmethb hw hs hfa hfs hfix hfuel)
    Y st J Q ⟨[], by simp⟩ hJe hJh hJ0
    (fun i hi x v hJ hfl hh hR => by simp only [infR] at hR; subst hR; exact hY i hi x hJ hfl hh)

/-! ## ブロックなしの `each_with_index`（段階104） -/

theorem builtinEnumTarget_enumrEachWithIndexNB :
    builtinEnumTarget? "Enumerator#each_with_index" = some (enumMethod "Enumerator" "each_with_index" [] []
      (.caseWhen (.ivar enumrMeth) [enumrValueKinds.map CasePat.sym]
        [outOfModelE "Enumerator#each_with_index on a method that uses the block value", enumrWithIndexE (.int 0)]), false) := by
  with_unfolding_all rfl

/-- **`e.each_with_index`（ブロックなし。`e` は番地 `b` の Enumerator で、覚えたメソッド `sm` はブロックの値を使わない）は、
ヒープの末尾に、`e` の `with_index` を添字 0 で覚えた Enumerator を作る**（`enumerator_with_index` の `RETURN_SIZED_ENUMERATOR`。
`with_index_enumr` の `with_index(0)` と同じ形）。 -/
theorem each_with_index_enumr {ms : Methods} {k b : Nat} {fs : List (String × Value)} {sm : String} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hr : NoDef ms "Enumerator#each_with_index")
    (hf : fieldsGet st.heap b = some fs) (hmeth : Env.lookup fs enumrMeth = .sym sm)
    (hcs : patsMatch c.mode (.sym sm) (enumrValueKinds.map CasePat.sym) = .ok false) :
    ∃ fs', dispatch (table ms (k + 2)) (.ref "Enumerator" b) "each_with_index" [] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs'] }) ∧
      EnumSt (st.heap ++ [.fields fs']) st.heap.length (.ref "Enumerator" b) (.sym "with_index") (.int 0) 0 none := by
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h4, h5, h6⟩ := hms "Enumerator#initialize" (by decide)
  rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]
  rw [table_succ]
  simp [invokeO, methodKey, h1, h2, h3, procCallName, builtinEnumTarget_enumrEachWithIndexNB, invokeBuiltinO, invokeDefO,
    enumMethod]
  have hpr : (Expr.caseWhen (.ivar enumrMeth) [enumrValueKinds.map CasePat.sym]
        [outOfModelE "Enumerator#each_with_index on a method that uses the block value", enumrWithIndexE (.int 0)]).hasProcRet = false := by
    decide
  simp only [hpr, withHomeO_false]
  simp [denote, selfKey, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf, hmeth]
  simp only [hcs]
  simp [pickM, denoteList, enumrWithIndexE, denote, rubym, blockGivenM, blockMarker, isAM]
  simp [enumI, Env.set, List.lookup, List.filter, denoteArgs_nil, denoteArgs_cons, newObj, ctorName, methodKey]
  simp [denote, rubym, selfVal, evalSelf, liftE, List.lookup, selfKey, var, Env.lookup, symLit]
  simp only [table_succ]
  simp [invokeO, h4, h5, h6, procCallName, builtinEnumTarget_enumrInit, invokeBuiltinO, invokeDefO, enumrInitM]
  have hpr3 : ((Expr.assign ctorKey ((Expr.var ctorKey).send "%alloc" [])).seq
                    ((Expr.ivarSet enumrRecv (Expr.var cmpA)).seq
                      ((Expr.ivarSet enumrMeth (Expr.var cmpB)).seq
                        ((Expr.ivarSet enumrArg (Expr.var enumE3)).seq (Expr.var ctorKey))))).hasProcRet = false := by decide
  simp only [hpr3, withHomeO_false]
  simp [denote, rubym, dispatch, dispatchO, allocName, allocO, ivarSet, ivarSetO, curRef, List.lookup, ctorKey, cmpA, cmpB,
    enumE3, Env.set, List.filter, fieldsGet, St.setHeap, denoteArgs_nil, enumrArg, enumrMeth, enumrRecv, Env.lookup]
  refine ⟨_, fieldsGet_append_self _ _, ?_, ?_, ?_, .inr ⟨rfl, ?_⟩, ?_, ?_⟩ <;>
    simp [Env.lookup, List.lookup, enumrRecv, enumrMeth, enumrArg, enumrPos, enumrDone, enumrHasPeek, Value.truthy]

/-! ## `first(0)`・`take(0)` -/

/-- **Enumerator の `first(0)`・`take(0)`**: どの Enumerator（番地 `a`。覚えたメソッドは `m`）でも、`first(0)`・`take(0)`（`g`）は
`%each_pack` を呼ばずに新しい空の配列をヒープの末尾に置いて返し、ほかの状態を変えない（Enumerable の `enum_take` の
`len == 0` の枝。終わりのない列でも止まる）。 -/
theorem enumr_first_zero {ms : Methods} {k a : Nat} {fs : List (String × Value)} {m g : String} {c : Ctx} {st : St}
    (hg : g = "Enumerator#first" ∨ g = "Enumerator#take")
    (hms : NoDef ms g) (hf : fieldsGet st.heap a = some fs) (hmeth : Env.lookup fs enumrMeth = .sym m) :
    table ms (k + 5) g [.ref "Enumerator" a, .int 0] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr []] }) := by
  rcases hg with rfl | rfl
  case' inr =>
    obtain ⟨h1, h2, h3⟩ := hms
    rw [table_succ]
    simp [invokeO, h1, h2, h3, show ¬ "Enumerator#take" = procCallName from by decide, builtinEnumTarget_enumrTake]
    simp only [invokeBuiltinO, invokeDefO, enumMethod]
    have hpr : ((enumTakeE (.var cmpA)).eachTo "%each_pack").hasProcRet = false := by decide
    simp only [hpr, withHomeO_false]
    simp [binop, binopO, enumTakeE, enumFoldE, enumEachE, enumPushE, Expr.eachTo, denote, rubym,
      selfKey, List.lookup, cmpA, enumR, var, Env.lookup, isAM, isAVH,
      catchRetO, liftE, denoteArgs_nil, arrLit, allocO, bindO]
    have r1 : ("Integer" ∈ reservedClassNames) = True := by simp; decide
    simp [r1]
  case' inl =>
    obtain ⟨h1, h2, h3⟩ := hms
    rw [table_succ]
    simp [invokeO, h1, h2, h3, show ¬ "Enumerator#first" = procCallName from by decide, builtinEnumTarget_enumrFirst]
    simp only [invokeBuiltinO, invokeDefO, enumMethod]
    have hpr : enumrFirstBody.hasProcRet = false := by decide
    simp only [hpr, withHomeO_false]
    have hm' : List.lookup enumrMeth fs = some (.sym m) := by
      unfold Env.lookup at hmeth; split at hmeth <;> simp_all
    simp [enumMethod, binop, binopO, hm', enumrFirstBody, enumFirstM, enumTakeE, enumFoldE, enumEachE, enumPushE, Expr.eachTo, aseqP, denote, rubym,
      ivar, ivarO, curRef, ctorKey, selfKey, hf, List.lookup, enumU, cmpA, enumR, var, Env.lookup, isAM, isAVH,
      catchRetO, selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, arrLit, allocO, bindO]
    have r1 : ("Integer" ∈ reservedClassNames) = True := by simp; decide
    by_cases hma : m = aseqName <;> simp [hma, Value.truthy, r1, isAV]
  all_goals simp [List.lookup, Value.className, classAncestors, objectTail, evalBinOp_lt, evalBinOp_eq]

end SpinelSem
