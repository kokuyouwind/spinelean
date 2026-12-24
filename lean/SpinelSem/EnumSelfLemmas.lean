import SpinelSem.EndlessAseqLemmas
import SpinelSem.PartitionLemmas

/-!
# 長さより大きい `first(n)` と、Enumerator 自身を書き換えるブロック

docs/decisions/2026-12-06-enum-self-next.md。

- `enumr_take_stopsW`: **Enumerator の `first(n)`・`take(n)` の一般の仕様（終わりのある列）**。`%each_pack` が `N` 個の値を
  渡して終わる形（`PackStopsW`）なら、`n ≥ 1` について、はじめの `min n N` 個を並べた新しい配列を返す。`n` が長さより大きければ
  全部の値。`enumr_take_untilW` は `n` 個目で止まる場合だけを扱っていた
- `enumr_take_seqR`・`enumr_arr_take`・`enumr_range_take`・`enumr_aseq_take`: 値の列で言う形と、配列・Range の `each`、
  終わりのある ArithmeticSequence の Enumerator への当てはめ（はじめの `n` 個 `ys.take n`）
- `arr_enum_chunkStopsW`（`PartitionLemmas.lean`）: 配列の `each` の Enumerator の `each`・`%each_pack` は、ブロックが Enumerator 自身
  （`next` が書き換える位置）を書き換えても配列の要素を順に渡す
-/

namespace SpinelSem

/-- **Enumerator の `first(n)`・`take(n)` の一般の仕様（終わりのある列）**（`1 ≤ n ≤ 2^30`）: 番地 `a` の Enumerator の `%each_pack` が、
結果の配列（番地 `h.length`）を書き換えてよい形で `N` 個の値 `f 0, ..., f (N - 1)` を順に渡し、途中で `break` で抜けてよいなら
（`PackStopsW`）、`first(n)`・`take(n)`（`g`）は新しい配列 `[f 0, ..., f (min n N - 1)]` を返す。`n ≤ N` なら `n` 個目を受け取った
ところで止め、`N < n` なら `%each_pack` を最後まで回して全部を集める。出力とローカル変数は変えず、ヒープは末尾に足して、
`%each_pack` が書き換えてよい番地だけを書き換える。 -/
theorem enumr_take_stopsW {ms : Methods} {k a n N : Nat} {fs : List (String × Value)} {m g : String} {c : Ctx} {h : Heap}
    {R : Nat → Heap → Value → Prop} {f : Nat → Value} (hg : g = "Enumerator#first" ∨ g = "Enumerator#take")
    (hms : NoDef ms g) (hf : fieldsGet h a = some fs) (hmeth : Env.lookup fs enumrMeth = .sym m)
    (hn : 0 < n)
    (hpack : PackStopsW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (h ++ [.arr []]) N R)
    (hRf : ∀ i H v, R i H v → v = f i)
    (st : St) (hst : st.heap = h) (hn30 : n ≤ 1073741824 := by omega) :
    ∃ s', table ms (k + 5) g [.ref "Enumerator" a, .int n] c st = (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ s'.out = st.out ∧ arrGet s'.heap h.length = some ((List.range (min n N)).map f) ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap := by
  have hlt : ¬ ((n : Int) < 0) := by omega
  have hbig : ¬ (1073741824 < (n : Int)) := by omega
  have hne : ¬ ((n : Int) = 0) := by omega
  subst hst
  have hf' : fieldsGet st.heap a = some fs := hf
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
      catchRetO, selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, arrLit, allocO, bindO]
    have r1 : ("Integer" ∈ reservedClassNames) = True := by simp; decide
    simp [Value.truthy, r1]
    simp [List.lookup, Value.className, classAncestors, objectTail, evalBinOp_lt, evalBinOp_eq, evalBinOp_gt, hlt, hbig,
      show n ≠ 0 by omega]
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
      ivar, ivarO, curRef, ctorKey, selfKey, hf', List.lookup, enumU, cmpA, enumR, var, Env.lookup, isAM, isAVH,
      catchRetO, selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, arrLit, allocO, bindO]
    have r1 : ("Integer" ∈ reservedClassNames) = True := by simp; decide
    by_cases hma : m = aseqName <;> simp [hma, Value.truthy, r1, isAV]
    all_goals simp [List.lookup, Value.className, classAncestors, objectTail, evalBinOp_lt, evalBinOp_eq, evalBinOp_gt, hlt, hbig,
      show n ≠ 0 by omega]
  all_goals
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey]
    generalize hY : yieldBlkO _ _ _ = Y
    let q := st.heap.length
    let E0 : Env := [("%r", .ref "Array" q), ("self", .ref "Enumerator" a), ("%a", .int n)]
    let J : Nat → St → Prop := fun i s => i < n ∧ s.out = st.out ∧ ∃ E, s.frames = E :: st.frames ∧
      List.lookup "%r" E = some (.ref "Array" q) ∧ List.lookup "%a" E = some (.int n) ∧
      List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none ∧
      arrGet s.heap q = some ((List.range i).map f)
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ n ≤ N ∧ s.out = st.out ∧
      ∃ E, s.frames = E :: st.frames ∧
      List.lookup "%r" E = some (.ref "Array" q) ∧ arrGet s.heap q = some ((List.range n).map f) ∧
      HeapUpd (· = q) (st.heap ++ [.arr []]) s.heap
    obtain ⟨r, s', hcall, hcase⟩ := hpack Y
      { env := E0, out := st.out, heap := st.heap ++ [.arr []], frames := E0 :: st.frames } J Q (HeapUpd.refl _ _)
      (fun i s e h => h)
      (fun i s t ⟨hin, hso, E, hsf, h1, h2, h3, h4, h5, hva⟩ => ⟨hin, hso, E, hsf, h1, h2, h3, h4, h5, arrGet_append_list hva t⟩)
      ⟨hn, rfl, E0, rfl, rfl, rfl, rfl, rfl, rfl, by simp [arrGet, q]⟩ (by
        intro i hiN s v ⟨hin, hso, E, hsf, hr, ha, hx, hy, hc, hva⟩ hu hR
        have hv := hRf _ _ _ hR
        subst hY hv
        rw [yieldBlkO_cons hsf]
        have hr1 : (E.set "%x" (f i)).lookup "%r" = .ref "Array" q :=
          Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hr)
        have ha1 : (E.set "%x" (f i)).lookup "%a" = .int n :=
          Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact ha)
        have hql : q < s.heap.length := arrGet_lt hva
        have hpush : arraySendO c.mode q "<<" [f i] { env := E.set "%x" (f i), out := s.out, heap := s.heap, frames := st.frames } =
            (.ok (.ref "Array" q),
              { env := E.set "%x" (f i), out := s.out, heap := s.heap.set q (.arr ((List.range i).map f ++ [f i])),
                frames := st.frames }) := by
          simp [arraySendO, hva, St.setHeap]
        have hlen : arraySendO c.mode q "length" []
              { env := E.set "%x" (f i), out := s.out, heap := s.heap.set q (.arr ((List.range i).map f ++ [f i])),
                frames := st.frames } =
            (.ok (.int ((i : Int) + 1)),
              { env := E.set "%x" (f i), out := s.out, heap := s.heap.set q (.arr ((List.range i).map f ++ [f i])),
                frames := st.frames }) := by
          simp [arraySendO, arrGet_set_self hql]
        simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, hr1, ha1,
          Env.lookup_set_self, dispatch_array, hpush, hlen, binop, binopO, evalBinOp_eq]
        have hrng : (List.range i).map f ++ [f i] = (List.range (i + 1)).map f := by
          simp [List.range_succ]
        have hrE : List.lookup "%r" (restoreVars E ["%x", enumY, cmpVar] (E.set "%x" (f i))) = some (.ref "Array" q) := by
          simp only [enumY, cmpVar, lookup_restore_xyc hx hy hc]; simp [lookup_set_ne, hr]
        by_cases hlast : i + 1 = n
        · right
          have hd : ((i : Int) + 1 = n) := by omega
          simp [hd, breakM, RubyM.throw]
          refine ⟨st.frames.length, .nil, _, ⟨⟨rfl, rfl⟩, rfl⟩, by omega, fun _ => ⟨rfl, by omega, hso, _, rfl, hrE, ?_, ?_⟩⟩
          · simp only [hrng, hlast]; exact arrGet_set_self hql _
          · exact hu.trans (HeapUpd.set (W := (· = st.heap.length)) rfl _)
        · left
          have hd : ¬ ((i : Int) + 1 = n) := by omega
          simp [hd]
          refine ⟨_, _, ⟨rfl, rfl⟩, rfl, HeapUpd.set (W := (· = st.heap.length)) rfl _, by omega, hso, _, rfl, hrE, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [enumY, cmpVar, lookup_restore_xyc hx hy hc]; simp [lookup_set_ne, ha]
          · simp [enumY, cmpVar, lookup_restore_xyc hx hy hc]
          · simp [enumY, cmpVar, lookup_restore_xyc hx hy hc]
          · simp [enumY, cmpVar, lookup_restore_xyc hx hy hc]
          · simp only [hrng]; exact arrGet_set_self hql _)
    simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
    rcases hcase with ⟨v', rfl, -, hu, hNn, hso, E, hsf, hr, -, -, -, -, hva⟩ | ⟨e, rfl, rfl, hnN, hso, E, hsf, hr, hva, hu⟩
    · have hcb := callBlockO_ok (st := St.mk E0 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hcall hsf
      erw [hcb]
      simp only [hr]
      have hmin : min n N = N := Nat.min_eq_right (by omega)
      refine ⟨_, rfl, rfl, hso, by rw [hmin]; exact hva, ?_⟩
      exact HeapUpd.mono (fun j (hj : j = st.heap.length) => Nat.le_of_eq hj.symm) ((HeapUpd.append _ _ _).trans hu)
    · have hcb := callBlockO_brkOut (st := St.mk E0 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hcall hsf
      erw [hcb]
      simp only [hr]
      have hmin : min n N = n := Nat.min_eq_left hnN
      refine ⟨_, rfl, rfl, hso, by rw [hmin]; exact hva, ?_⟩
      exact HeapUpd.mono (fun j (hj : j = st.heap.length) => Nat.le_of_eq hj.symm) ((HeapUpd.append _ _ _).trans hu)


/-- はじめの `min n ys.length` 個の添字で `ys` を読んだ列は `ys.take n`。 -/
theorem range_min_map_getD (ys : List Value) (n : Nat) :
    (List.range (min n ys.length)).map (fun i => ys.getD i .nil) = ys.take n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    have hi : i < ys.length := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- **値の列で言う `first(n)`・`take(n)`**（`1 ≤ n ≤ 2^30`）: `%each_pack` が列 `ys` を順に渡して終わる形（`seqR ys` の `PackStopsW`）なら、
`first(n)`・`take(n)` は `ys.take n` の新しい配列を返す（`n` が長さより大きければ `ys` 全部）。 -/
theorem enumr_take_seqR {ms : Methods} {k a n : Nat} {fs : List (String × Value)} {m g : String} {c : Ctx} {h : Heap}
    {ys : List Value} (hg : g = "Enumerator#first" ∨ g = "Enumerator#take")
    (hms : NoDef ms g) (hf : fieldsGet h a = some fs) (hmeth : Env.lookup fs enumrMeth = .sym m) (hn : 0 < n)
    (hpack : PackStopsW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (h ++ [.arr []]) ys.length (seqR ys))
    (st : St) (hst : st.heap = h) (hn30 : n ≤ 1073741824 := by omega) :
    ∃ s', table ms (k + 5) g [.ref "Enumerator" a, .int n] c st = (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ s'.out = st.out ∧ arrGet s'.heap h.length = some (ys.take n) ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap := by
  have hRf : ∀ i H v, seqR ys i H v → v = ys.getD i .nil := by
    rintro i H v ⟨hi, rfl⟩
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  obtain ⟨s', h1, h2, h3, h4, h5⟩ := enumr_take_stopsW hg hms hf hmeth hn hpack hRf st hst
  exact ⟨s', h1, h2, h3, by rw [h4, range_min_map_getD], h5⟩

/-- **配列の `each` の Enumerator の `first(n)`・`take(n)`**（`1 ≤ n ≤ 2^30`）: `xs.each.first(n)` は `xs.take n` の新しい配列
（`n` が長さより大きければ `xs` 全部）。 -/
theorem enumr_arr_take {ms : Methods} {k a b n : Nat} {fs : List (String × Value)} {g : String} {ys : List Value} {c : Ctx}
    {h : Heap} (hg : g = "Enumerator#first" ∨ g = "Enumerator#take") (hms : EnumrFree ms) (hmsg : NoDef ms g)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "each") (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel) (hn : 0 < n)
    (st : St) (hst : st.heap = h) (hn30 : n ≤ 1073741824 := by omega) :
    ∃ s', table ms (k + 5) g [.ref "Enumerator" a, .int n] c st = (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ s'.out = st.out ∧ arrGet s'.heap h.length = some (ys.take n) ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap := by
  have hal : a < h.length := fieldsGet_lt hf
  have hbl : b < h.length := arrGet_lt ha
  exact enumr_take_seqR hg hmsg hf hmeth hn
    (arr_packStopsW (W := (· = h.length)) (k := k + 2) hms (by omega) (by omega) (fieldsGet_append_list hf _) hrecv hmeth
      (arrGet_append_list ha _) hfuel) st hst

/-- **Range の `each` の Enumerator の `first(n)`・`take(n)`**（`1 ≤ n ≤ 2^30`）: `(lo..up).each.first(n)` は、Range の値の列の
はじめの `n` 個（長さより大きければ全部）の新しい配列。 -/
theorem enumr_range_take {ms : Methods} {k a n : Nat} {lo up : Int} {x : Bool} {fs : List (String × Value)} {g : String}
    {c : Ctx} {h : Heap} (hg : g = "Enumerator#first" ∨ g = "Enumerator#take") (hms : EnumrFree ms) (hmsg : NoDef ms g)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .range lo up x)
    (hmeth : Env.lookup fs enumrMeth = .sym "each") (hfuel : rangeLen lo up x < c.fuel) (hn : 0 < n)
    (st : St) (hst : st.heap = h) (hn30 : n ≤ 1073741824 := by omega) :
    ∃ s', table ms (k + 5) g [.ref "Enumerator" a, .int n] c st = (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ s'.out = st.out ∧ arrGet s'.heap h.length = some ((rangeVals lo up x).take n) ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap := by
  have hal : a < h.length := fieldsGet_lt hf
  exact enumr_take_seqR hg hmsg hf hmeth hn
    (range_packStopsW (W := (· = h.length)) (k := k + 2) hms (by omega) (fieldsGet_append_list hf _) hrecv hmeth hfuel) st hst

/-- **終わりのある ArithmeticSequence の `first(n)`・`take(n)`**（`1 ≤ n ≤ 2^30`）: `a.step(b, s).first(n)`・`(a..b).step(s).first(n)` は
`stepVals a b x s` のはじめの `n` 個（長さより大きければ全部）の新しい配列。 -/
theorem enumr_aseq_take {ms : Methods} {k a w n : Nat} {fs : List (String × Value)} {r : Value} {a' b s : Int} {x : Bool}
    {g : String} {c : Ctx} {h : Heap} (hg : g = "Enumerator#first" ∨ g = "Enumerator#take") (hmsg : NoDef ms g)
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%aseq_y&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym aseqName)
    (hw : arrGet h w = some [r, .int a', .int b, .int s, .bool x])
    (hr : (r = .int a' ∧ x = false) ∨ r = .range a' b x) (hs : s ≠ 0)
    (hfuel : (stepVals a' b x s).length < c.fuel) (hn : 0 < n) (st : St) (hst : st.heap = h) (hn30 : n ≤ 1073741824 := by omega) :
    ∃ s', table ms (k + 5) g [.ref "Enumerator" a, .int n] c st = (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ s'.out = st.out ∧ arrGet s'.heap h.length = some ((stepVals a' b x s).take n) ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap := by
  have hal : a < h.length := fieldsGet_lt hf
  have hwl : w < h.length := arrGet_lt hw
  exact enumr_take_seqR hg hmsg hf hmeth hn
    (enumr_aseq_packW (W := (· = h.length)) hms0 hms1 (by omega) (by omega) (fieldsGet_append_list hf _) hrecv hmeth
      (arrGet_append_list hw _) hr hs hfuel) st hst

end SpinelSem
