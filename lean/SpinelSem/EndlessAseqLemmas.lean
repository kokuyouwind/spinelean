import SpinelSem.EndlessStepLemmas

/-!
# 終わりのない ArithmeticSequence の `first(n)`・`next`・`peek`

docs/decisions/2026-12-05-endless-aseq.md。終わりのない列の `%each_pack` は自分では終わらないので、の `PackStopsW`
（値を `n` 個渡して終わる形）を満たさない。`first(n)`・`next`・`peek` はどれもブロックの `break` で `%each_pack` を止めるので、
「遅くとも `N` 番目で `break` すれば止まる」形 `PackUntilW`（`YieldProtocol.lean`）と `PackSeqU`（`WithIndexLemmas.lean`）を前提にする。

- `arr_aseq_y_inf_untilW`・`enumr_aseq_inf_untilW`: 終わりのない列の `%aseq_y`・`%each_pack` は `a + i * s` を渡し、`break` で止まる
- `int_step_inf_aseq`: ブロックなしの `a.step(nil, s)` が終わりのない ArithmeticSequence を作る
- `enumr_first_untilW`: Enumerator の `first(n)`（`n ≥ 1`）の一般の仕様。`enumr_aseq_inf_first` はその当てはめ
- `enumr_aseq_inf_next`・`enumr_aseq_inf_peek`: 終わりのない列の `next`・`peek`（`enum_next_u`・`enum_peek_u` の当てはめ）
-/

namespace SpinelSem

/-! ## 終わりのない ArithmeticSequence の `%each_pack` -/

/-- 終わりのない列の `i` 番目の値（`a + i * s`）。 -/
def infR (a s : Int) : Nat → Heap → Value → Prop := fun i _ v => v = .int (a + i * s)

/-- **終わりのない列の内部の配列 `[a, a, nil, s, false]` の `%aseq_y`**: 幅 `s` が 0 でなく、`a`・`s` と `N` 番目までの値
`a + i * s` が Fixnum の範囲に収まり、`N` が燃料より小さければ、値 `a + i * s` を順にブロックに渡し、ブロックの `break` で止まる。 -/
theorem arr_aseq_y_inf_untilW {W : Nat → Prop} {ms : Methods} {k w N : Nat} {a s : Int} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Array#%aseq_y&") (hwW : ¬ W w)
    (hw : arrGet h w = some [.int a, .int a, .nil, .int s, .bool false]) (hs : s ≠ 0)
    (hfa : fixnumOk a = true) (hfs : fixnumOk s = true) (hfix : ∀ i ≤ N, fixnumOk (a + i * s) = true)
    (hfuel : N < c.fuel) :
    PackUntilW W (fun y st => table ms (k + 3) (blockName (methodKey "Array" aseqName)) [.ref "Array" w]
      { c with blk := some y } st) h N (infR a s) := by
  intro y st J Q hst hJ hJh h0 hy
  have hw' := hst.arrGet hwW hw
  obtain ⟨h1, h2, h3⟩ := hms
  dsimp only
  rw [table_succ]
  simp only [blockName, methodKey, aseqName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName]
  simp [builtinEnumTarget_arrAseqY, invokeBuiltinO, invokeBlockO, enumMethod, Methods.find?]
  have hpr : aseqEachE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [aseqEachE, aseqAt, denote, rubym, selfVal, evalSelf, liftE, List.lookup, selfKey, denoteArgs_cons, denoteArgs_nil,
    dispatch_array, arraySendO, hw', arrIndex, blockMarker, normIndex]
  have hnil : ∀ n, isAVH st.heap (Value.int n) "NilClass" = false := fun _ => rfl
  simp only [hnil, Bool.false_eq_true, ite_false]
  let P0 : Env := [("%block", Value.bool true), ("self", Value.ref "Array" w)]
  let c' : Ctx := { mode := c.mode, fuel := c.fuel, blk := some y }
  let blk : List Value → St → Outcome Value := fun ws s =>
    (blockM [enumX] [enumX, enumY] (do let l ← denoteArgs (table ms (k + 2)) [Expr.var enumX]; yieldM l)).run ws c' s
  let st0 : St := { env := P0, out := st.out, heap := st.heap, frames := st.frames }
  have hcall : (if isAVH st.heap (.int a) "Range" = true then
        sendBlock (table ms (k + 2)) (.int a) "step" [Value.int s]
          (blockM [enumX] [enumX, enumY] do
            let __do_lift ← denoteArgs (table ms (k + 2)) [Expr.var enumX]
            yieldM __do_lift) c' st0
      else
        sendBlock (table ms (k + 2)) (.int a) "step" [Value.nil, Value.int s]
          (blockM [enumX] [enumX, enumY] do
            let __do_lift ← denoteArgs (table ms (k + 2)) [Expr.var enumX]
            yieldM __do_lift) c' st0) =
      catchBrkO (blockLoop (fixBlk blk) (stepInfNext a s) 0 c.fuel st0) (fun _ st' => (.ok (.int a), st')) := by
    simp [isAVH, isAV, reservedClassNames, classAncestors, objectTail, Value.className, sendBlock_int, blockSendO, stepMoreO,
      numStepO, infStepO, hs, hfa, hfs]
    rfl
  simp only [c', st0, P0] at hcall
  rw [hcall]
  let I : Nat → St → Prop := fun i s => J i s ∧ HeapUpd W h s.heap ∧ s.env = P0
  let Q' : Error → St → Prop := fun e s => ∃ d w, e = .brkOut d w ∧ Q e s
  have hstep : ∀ i s', i ≤ N → I i s' →
      (i < N ∧ ∃ v s'', fixBlk blk [.int (a + i * s)] s' = (.ok v, s'') ∧ I (i + 1) s'') ∨
      (∃ e s'', fixBlk blk [.int (a + i * s)] s' = (.error e, s'') ∧ Q' e s'') := by
    intro i s' hi ⟨hJs, hhs, hes⟩
    have hf : fixBlk blk [.int (a + i * s)] s' = blk [.int (a + i * s)] s' := by
      simp [fixBlk, fixBlk.fixVal, hfix i hi]
    rw [hf]
    have hJ1 := hJ i s' (P0.set enumX (.int (a + i * s))) hJs
    have hmk : List.lookup blockMarker (P0.set enumX (.int (a + i * s))) = some (.bool true) := by
      simp [P0, Env.set, List.lookup, blockMarker, enumX]
    rcases hy i hi _ _ hJ1 hhs rfl with ⟨hlt, v, s'', h1, he1, hh1, hJ2⟩ | ⟨d, w, s'', h1, -, hQ⟩
    · left
      refine ⟨hlt, v, { s'' with env := P0 }, ?_, hJ _ _ _ hJ2, hhs.trans hh1, rfl⟩
      simp [blk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var,
        yieldM, yieldO, hmk, c', h1, Env.lookup_set_self]
      rw [he1]; simp [P0, restoreVars, Env.set, List.lookup, enumX, enumY]
    · right
      refine ⟨_, { s'' with env := restoreVars s'.env [enumX, enumY] s''.env }, ?_, d, w, rfl, hQ _⟩
      simp [blk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var,
        yieldM, yieldO, hmk, c', h1, Env.lookup_set_self]
  obtain ⟨e, s', hl, d, w, rfl, hQ⟩ := blockLoop_endless_stops (f := fun i : Nat => .int (a + i * s))
    (fun i st => rfl) I Q' N hstep c.fuel 0 st0 (by omega) (by omega) ⟨hJ 0 st P0 h0, hst, rfl⟩
  refine ⟨_, _, ?_, hQ⟩
  erw [hl]; rfl

/-- **終わりのない ArithmeticSequence の `%each_pack`**: 番地 `a` の Enumerator が内部の配列 `[a', a', nil, s, false]`（番地 `w`）の
`%aseq_y` を覚えていれば、`%each_pack` は値 `a' + i * s` を順に渡し、ブロックの `break` で止まる。 -/
theorem enumr_aseq_inf_untilW {W : Nat → Prop} {ms : Methods} {k a w N : Nat} {fs : List (String × Value)}
    {a' s : Int} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%aseq_y&") (haW : ¬ W a) (hwW : ¬ W w)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym aseqName)
    (hw : arrGet h w = some [.int a', .int a', .nil, .int s, .bool false]) (hs : s ≠ 0)
    (hfa : fixnumOk a' = true) (hfs : fixnumOk s = true) (hfix : ∀ i ≤ N, fixnumOk (a' + i * s) = true)
    (hfuel : N < c.fuel) :
    PackUntilW W (fun y st => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } st) h N (infR a' s) :=
  packUntilW_layer (ls := [enumX, enumY]) (table ms (k + 3)) c
    (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v)
    (arr_aseq_y_inf_untilW hms1 hwW hw hs hfa hfs hfix hfuel)
    (fun Y st hst => enumr_aseq_pack_unfold hms0 (hst.fieldsGet haW hf) hrecv hmeth) ⟨rfl, rfl, by simp [enumX, enumY]⟩

/-! ## Enumerator の `first(n)` -/

/-- Enumerator の `first` の本体（引数なしの ArithmeticSequence は自分の式、ほかは Enumerable#first の `each` を `%each_pack` にしたもの）。 -/
def enumrFirstBody : Expr :=
  .ite (.andOp aseqP (.var enumU)) (.send (.ivar enumrRecv) "%aseq_first" [])
    ((enumFirstM "Enumerator" "first").body.eachTo "%each_pack")

theorem builtinEnumTarget_enumrFirst :
    builtinEnumTarget? "Enumerator#first" =
      some (enumMethod "Enumerator" "first" [cmpA] [enumOptU] enumrFirstBody, false) := by
  kernel_rfl

theorem builtinEnumTarget_enumrTake :
    builtinEnumTarget? "Enumerator#take" =
      some (enumMethod "Enumerator" "take" [cmpA] [] ((enumTakeE cmpA).eachTo "%each_pack"), false) := by
  kernel_rfl

/-- **Enumerator の `first(n)`・`take(n)` の一般の仕様**（`1 ≤ n ≤ 2^30`、`take` を足した）: 番地 `a` の Enumerator の
`%each_pack` が、結果の配列（番地 `h.length`）を書き換えてよい形で値 `f 0, f 1, ...` を順に渡し、`n - 1` 番目までに `break` で
止まるなら（`PackUntilW`）、`first(n)`・`take(n)`（`g`）は `n` 個目を受け取ったところで止めて、新しい配列 `[f 0, ..., f (n - 1)]` を
返す。出力とローカル変数は変えず、ヒープは末尾に足して、`%each_pack` が書き換えてよい番地だけを書き換える。どちらも
Enumerable の `enum_take` の手順（`enumTakeE`）で、`first` は ArithmeticSequence の引数なしの形を先に分けるだけなので、
証明を共有する。 -/
theorem enumr_take_untilW {ms : Methods} {k a n : Nat} {fs : List (String × Value)} {m g : String} {c : Ctx} {h : Heap}
    {f : Nat → Value} (hg : g = "Enumerator#first" ∨ g = "Enumerator#take")
    (hms : NoDef ms g) (hf : fieldsGet h a = some fs) (hmeth : Env.lookup fs enumrMeth = .sym m)
    (hn : 0 < n)
    (hpack : PackUntilW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (h ++ [.arr []]) (n - 1) (fun i _ v => v = f i))
    (st : St) (hst : st.heap = h) (hn30 : n ≤ 1073741824 := by omega) :
    ∃ s', table ms (k + 5) g [.ref "Enumerator" a, .int n] c st = (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ s'.out = st.out ∧ arrGet s'.heap h.length = some ((List.range n).map f) ∧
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
    have hpr : ((enumTakeE cmpA).eachTo "%each_pack").hasProcRet = false := by decide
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
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ ∃ E, s.frames = E :: st.frames ∧
      List.lookup "%r" E = some (.ref "Array" q) ∧ List.lookup "%a" E = some (.int n) ∧
      List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none ∧
      arrGet s.heap q = some ((List.range i).map f)
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ s.out = st.out ∧ ∃ E, s.frames = E :: st.frames ∧
      List.lookup "%r" E = some (.ref "Array" q) ∧ arrGet s.heap q = some ((List.range n).map f) ∧
      HeapUpd (· = q) (st.heap ++ [.arr []]) s.heap
    obtain ⟨e, s', hcall, he, hso, E, hsf, hr, hva, hu⟩ := hpack Y
      { env := E0, out := st.out, heap := st.heap ++ [.arr []], frames := E0 :: st.frames } J Q (HeapUpd.refl _ _)
      (fun i s e h => h)
      (fun i s t ⟨hso, E, hsf, h1, h2, h3, h4, h5, hva⟩ => ⟨hso, E, hsf, h1, h2, h3, h4, h5, arrGet_append_list hva t⟩)
      ⟨rfl, E0, rfl, rfl, rfl, rfl, rfl, rfl, by simp [arrGet, q]⟩ (by
        intro i hi s v ⟨hso, E, hsf, hr, ha, hx, hy, hc, hva⟩ hu hv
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
          refine ⟨st.frames.length, .nil, _, ⟨⟨rfl, rfl⟩, rfl⟩, by omega, fun _ => ⟨rfl, hso, _, rfl, hrE, ?_, ?_⟩⟩
          · simp only [hrng, hlast]; exact arrGet_set_self hql _
          · exact hu.trans (HeapUpd.set (W := (· = st.heap.length)) rfl _)
        · left
          have hd : ¬ ((i : Int) + 1 = n) := by omega
          simp [hd]
          refine ⟨by omega, _, _, ⟨rfl, rfl⟩, rfl, HeapUpd.set (W := (· = st.heap.length)) rfl _, hso, _, rfl, hrE, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [enumY, cmpVar, lookup_restore_xyc hx hy hc]; simp [lookup_set_ne, ha]
          · simp [enumY, cmpVar, lookup_restore_xyc hx hy hc]
          · simp [enumY, cmpVar, lookup_restore_xyc hx hy hc]
          · simp [enumY, cmpVar, lookup_restore_xyc hx hy hc]
          · simp only [hrng]; exact arrGet_set_self hql _)
    subst he
    have hcb := callBlockO_brkOut (st := St.mk E0 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hcall hsf
    simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
    erw [hcb]
    simp only [hr]
    refine ⟨_, rfl, rfl, hso, hva, ?_⟩
    exact HeapUpd.mono (fun j (hj : j = st.heap.length) => Nat.le_of_eq hj.symm) ((HeapUpd.append _ _ _).trans hu)

/-- **Enumerator の `first(n)` の一般の仕様**（`1 ≤ n ≤ 2^30`、ブロックなし）: 番地 `a` の Enumerator の `%each_pack` が、結果の配列
（番地 `h.length`）を書き換えてよい形で値 `f 0, f 1, ...` を順に渡し、`n - 1` 番目までに `break` で止まるなら（`PackUntilW`）、
`first(n)` は `n` 個目を受け取ったところで止めて、新しい配列 `[f 0, ..., f (n - 1)]` を返す。出力とローカル変数は変えず、
ヒープは末尾に足して、`%each_pack` が書き換えてよい番地だけを書き換える。終わりのない列（`PackUntilW`）にも、長さが `n` より
大きい終わりのある列（`packUntilW_of_packStopsW`）にも使える。`enumr_take_untilW` の `first` の場合。 -/
theorem enumr_first_untilW {ms : Methods} {k a n : Nat} {fs : List (String × Value)} {m : String} {c : Ctx} {h : Heap}
    {f : Nat → Value}
    (hms : NoDef ms "Enumerator#first") (hf : fieldsGet h a = some fs) (hmeth : Env.lookup fs enumrMeth = .sym m)
    (hn : 0 < n)
    (hpack : PackUntilW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (h ++ [.arr []]) (n - 1) (fun i _ v => v = f i))
    (st : St) (hst : st.heap = h) (hn30 : n ≤ 1073741824 := by omega) :
    ∃ s', table ms (k + 5) "Enumerator#first" [.ref "Enumerator" a, .int n] c st = (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ s'.out = st.out ∧ arrGet s'.heap h.length = some ((List.range n).map f) ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap :=
  enumr_take_untilW (.inl rfl) hms hf hmeth hn hpack st hst hn30

/-! ## 終わりのない ArithmeticSequence を作る -/

/-- `a.step(nil, s)`（ブロックなし。Integer の `a`・`s`、`s ≠ 0`）は、ヒープの末尾に内部の配列 `[a, a, nil, s, false]` と、
その `%aseq_y` を覚えた Enumerator（終わりのない ArithmeticSequence）を作る。 -/
theorem int_step_inf_aseq {ms : Methods} {k : Nat} {a s : Int} {c : Ctx} {st : St} (hms : EnumrFree ms)
    (hr : NoDef ms "Integer#step") (hs : s ≠ 0) :
    ∃ fs, dispatch (table ms (k + 2)) (.int a) "step" [.nil, .int s] c st =
      (.ok (.ref "Enumerator" (st.heap.length + 1)),
        { st with heap := st.heap ++ [.arr [.int a, .int a, .nil, .int s, .bool false], .fields fs] }) ∧
      EnumSt (st.heap ++ [.arr [.int a, .int a, .nil, .int s, .bool false], .fields fs]) (st.heap.length + 1)
        (.ref "Array" st.heap.length) (.sym aseqName) .nil 0 none := by
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h4, h5, h6⟩ := hms "Enumerator#initialize" (by decide)
  have hb : isBuiltinMethod "Integer" "step" = false := by decide
  simp [dispatch, dispatchO, primSendO, runtimeName, Value.className, hb]
  rw [table_succ]
  simp [invokeO, methodKey, h1, h2, h3, procCallName, builtinEnumTarget_intStep, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : aseqNumMakeE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [aseqNumMakeE, aseqMakeE, denote, rubym, selfVal, evalSelf, liftE, List.lookup, selfKey, denoteArgs_cons, denoteArgs_nil,
    newObj, ctorName, methodKey, var, cmpA, cmpB, enumU, table_succ]
  simp [show isAVH st.heap Value.nil "NilClass" = true from rfl]
  simp [hs, arrLit, bindO, invokeO, h4, h5, h6, procCallName, builtinEnumTarget_enumrInit, invokeBuiltinO, invokeDefO, enumrInitM]
  have hpr2 : ((Expr.assign ctorKey ((Expr.var ctorKey).send "%alloc" [])).seq
                    ((Expr.ivarSet enumrRecv (Expr.var cmpA)).seq
                      ((Expr.ivarSet enumrMeth (Expr.var cmpB)).seq
                        ((Expr.ivarSet enumrArg (Expr.var enumE3)).seq (Expr.var ctorKey))))).hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [denote, rubym, dispatch, dispatchO, allocName, allocO, ivarSet, ivarSetO, curRef, List.lookup, ctorKey, cmpA, cmpB,
    enumE3, Env.set, List.filter, fieldsGet, St.setHeap, denoteArgs_nil, enumrArg, enumrMeth, enumrRecv, Env.lookup]
  obtain ⟨h7, h8, h9⟩ := hms "Enumerator#%aseq_form" (by decide)
  have hpr3 : aseqFormE.hasProcRet = false := by decide
  simp [aseqNumFormE, denote, rubym, var, Env.lookup, List.lookup, enumU, enumV, Value.truthy, aseqFormName, table_succ, invokeO,
    methodKey, h7, h8, h9, procCallName, builtinEnumTarget_aseqForm, invokeBuiltinO, invokeDefO, enumMethod, hpr3, withHomeO_false]
  simp [aseqFormE, aseqP, denote, rubym, ivar, ivarO, ivarSet, ivarSetO, curRef, selfVal, evalSelf, liftE, List.lookup, selfKey,
    fieldsGet, Env.lookup, Env.set, St.setHeap, enumrMeth, aseqFormIvar, cmpA, var, catchRetO, ctorKey, bindO]
  refine ⟨[("@%form", Value.sym "step:es"), ("@%arg", Value.nil), ("@%meth", Value.sym aseqName), ("@%recv", Value.ref "Array" st.heap.length)],
    by simp [fieldsGet], ?_, ?_, ?_, .inr ⟨rfl, ?_⟩, ?_, ?_⟩ <;>
    simp [Env.lookup, List.lookup, enumrRecv, enumrMeth, enumrArg, enumrPos, enumrDone, enumrHasPeek, Value.truthy]

/-! ## 終わりのない ArithmeticSequence の `first(n)` -/

/-- **終わりのない ArithmeticSequence の `first(n)`・`take(n)`**（`1 ≤ n ≤ 2^30`、`take` を足した）: 番地 `a` の Enumerator が内部の配列 `[a', a', nil, s, false]` の
`%aseq_y` を覚えていれば、`first(n)`・`take(n)`（`g`）は新しい配列 `[a', a' + s, ..., a' + (n - 1) * s]` を返す。値が Fixnum の範囲に収まり
（`n - 1` 番目まで）、`n` が燃料より小さいこと。 -/
theorem enumr_aseq_inf_take {ms : Methods} {k a w n : Nat} {fs : List (String × Value)} {a' s : Int} {g : String} {c : Ctx}
    {st : St} (hg : g = "Enumerator#first" ∨ g = "Enumerator#take")
    (hms : EnumrFree ms) (hms1 : NoDef ms "Array#%aseq_y&") (hms2 : NoDef ms g)
    (hf : fieldsGet st.heap a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym aseqName)
    (hw : arrGet st.heap w = some [.int a', .int a', .nil, .int s, .bool false]) (hs : s ≠ 0)
    (hfa : fixnumOk a' = true) (hfs : fixnumOk s = true) (hfix : ∀ i < n, fixnumOk (a' + i * s) = true)
    (hn : 0 < n) (hfuel : n ≤ c.fuel) (hn30 : n ≤ 1073741824 := by omega) :
    ∃ s', table ms (k + 5) g [.ref "Enumerator" a, .int n] c st =
        (.ok (.ref "Array" st.heap.length), s') ∧
      s'.env = st.env ∧ s'.out = st.out ∧
      arrGet s'.heap st.heap.length = some ((List.range n).map (fun i => .int (a' + i * s))) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap s'.heap := by
  have hal := fieldsGet_lt hf
  have hwl := arrGet_lt hw
  have hpack := enumr_aseq_inf_untilW (W := (· = st.heap.length)) (k := k) (N := n - 1)
    (c := c) (hms "Enumerator#%each_pack&" (by decide)) hms1 (Nat.ne_of_lt hal) (Nat.ne_of_lt hwl) (fieldsGet_append_list hf [.arr []]) hrecv hmeth
    (arrGet_append_list hw [.arr []]) hs hfa hfs (fun i hi => hfix i (by omega)) (by omega)
  exact enumr_take_untilW (f := fun i => .int (a' + i * s)) hg hms2 hf hmeth hn
    (fun y st0 J Q h0 hJe hJh hJ0 hy => hpack y st0 J Q h0 hJe hJh hJ0 (fun i hi s0 v hJ hu hR => hy i hi s0 v hJ hu hR))
    st rfl

/-- **終わりのない ArithmeticSequence の `first(n)`**（`1 ≤ n ≤ 2^30`）: 番地 `a` の Enumerator が内部の配列 `[a', a', nil, s, false]` の
`%aseq_y` を覚えていれば、`first(n)` は新しい配列 `[a', a' + s, ..., a' + (n - 1) * s]` を返す。値が Fixnum の範囲に収まり
（`n - 1` 番目まで）、`n` が燃料より小さいこと。`enumr_aseq_inf_take` の `first` の場合。 -/
theorem enumr_aseq_inf_first {ms : Methods} {k a w n : Nat} {fs : List (String × Value)} {a' s : Int} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Array#%aseq_y&") (hms2 : NoDef ms "Enumerator#first")
    (hf : fieldsGet st.heap a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym aseqName)
    (hw : arrGet st.heap w = some [.int a', .int a', .nil, .int s, .bool false]) (hs : s ≠ 0)
    (hfa : fixnumOk a' = true) (hfs : fixnumOk s = true) (hfix : ∀ i < n, fixnumOk (a' + i * s) = true)
    (hn : 0 < n) (hfuel : n ≤ c.fuel) (hn30 : n ≤ 1073741824 := by omega) :
    ∃ s', table ms (k + 5) "Enumerator#first" [.ref "Enumerator" a, .int n] c st =
        (.ok (.ref "Array" st.heap.length), s') ∧
      s'.env = st.env ∧ s'.out = st.out ∧
      arrGet s'.heap st.heap.length = some ((List.range n).map (fun i => .int (a' + i * s))) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap s'.heap :=
  enumr_aseq_inf_take (.inl rfl) hms hms1 hms2 hf hrecv hmeth hw hs hfa hfs hfix hn hfuel

/-! ## 終わりのない ArithmeticSequence の `next`・`peek` -/

/-- 自分では終わらない `%each_pack`（ヒープは末尾に足すだけ）から、`next`・`peek` の前提 `PackSeqU` が出る。 -/
theorem packSeqU_of_untilW {ms : Methods} {c : Ctx} {h : Heap} {a d N : Nat} {R : Nat → Heap → Value → Prop}
    (hp : ∀ k, PackUntilW (fun _ => False) (fun y s => table ms (k + d + 2) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) h N R) : PackSeqU ms c h a d N R := by
  intro k y st J Q hst hJe hJh hJ0 hy
  exact hp k y st J Q (by rw [hst]; exact HeapUpd.refl _ _) hJe hJh hJ0 (fun i hi s v hJ hu hR => by
    rcases hy i hi s v hJ (heapUpd_false_iff.1 hu) hR with ⟨hlt, v', s', h1, h2, ⟨t, h3⟩, h4⟩ | hb
    · exact .inl ⟨hlt, v', s', h1, h2, by rw [h3]; exact HeapUpd.append _ _ _, h4⟩
    · exact .inr hb)

/-- ArithmeticSequence の `%next_ok`（`next` を意味論で扱えるかの検査）は nil を返し、状態を変えない。 -/
theorem aseq_nextOkNil {ms : Methods} {a w : Nat} {fs : List (String × Value)} {h : Heap}
    (hms : EnumrFree ms) (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym aseqName) : NextOkNil ms h a := by
  refine ⟨PlainRoot.base hf hrecv (by simp) (fun c b hc => ⟨by simp_all, _, hmeth, by decide, by decide⟩), ?_⟩
  intro k c st hh
  subst hh
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#%next_ok" (by decide)
  rw [table_succ]
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_nextOk, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : enumrNextOkE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [enumrNextOkE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, hmeth, List.lookup, isAM, isAVH,
    caseM, caseO, caseSelect, denoteList]
  have r1 : ("Enumerator" ∈ reservedClassNames) = True := by simp; decide
  have r2 : ("Hash" ∈ reservedClassNames) = True := by simp; decide
  have i1 : isAV (Value.ref "Array" w) "Enumerator" = false := by rfl
  have i2 : isAV (Value.ref "Array" w) "Hash" = false := by rfl
  have r3 : ("Array" ∈ reservedClassNames) = True := by simp; decide
  have i3 : isAV (Value.ref "Array" w) "Array" = true := by rfl
  have pm2 : patsMatch c.mode (Value.sym "%aseq_y") (enumrChangeNames.map CasePat.sym) = .ok false := by
    cases c.mode <;> rfl
  simp [r1, r2, r3, i1, i2, i3, aseqName, Except.map, pickM]
  simp only [aseqName] at hmeth
  simp [ivar, ivarO, curRef, ctorKey, selfKey, List.lookup, hf, hmeth, caseM, caseO, pm2, Except.map, Except.bind, pickM, rubym,
    catchRetO]

/-- 終わりのない ArithmeticSequence の Enumerator の `%each_pack` は、`i` 番目までに止まる形 `PackSeqU`（深さ 2、値 `infR`）を満たす。 -/
theorem aseq_inf_packSeqU {ms : Methods} {a w N : Nat} {fs : List (String × Value)} {a' s : Int} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Array#%aseq_y&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym aseqName)
    (hw : arrGet h w = some [.int a', .int a', .nil, .int s, .bool false]) (hs : s ≠ 0)
    (hfa : fixnumOk a' = true) (hfs : fixnumOk s = true) (hfix : ∀ i ≤ N, fixnumOk (a' + i * s) = true)
    (hfuel : N < c.fuel) : PackSeqU ms c h a 2 N (infR a' s) :=
  packSeqU_of_untilW (fun k => enumr_aseq_inf_untilW (k := k) (hms "Enumerator#%each_pack&" (by decide)) hms1
    (fun h => h) (fun h => h) hf hrecv hmeth hw hs hfa hfs hfix hfuel)

/-- **終わりのない ArithmeticSequence の `next`**: 番地 `a` の Enumerator が内部の配列 `[a', a', nil, s, false]`（番地 `w`）の
`%aseq_y` を覚え、次に返す位置が `i`（`peek` で覚えた値がない）なら、`next` は `a' + i * s` を返し、位置を `i + 1` に進める
（ほかの番地は変えない）。値が `i` 番目まで Fixnum の範囲に収まり、`i` が燃料より小さいこと。 -/
theorem enumr_aseq_inf_next {ms : Methods} {k a w i : Nat} {a' s : Int} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Array#%aseq_y&")
    (hE : EnumSt st.heap a (.ref "Array" w) (.sym aseqName) .nil i none)
    (hw : arrGet st.heap w = some [.int a', .int a', .nil, .int s, .bool false]) (hs : s ≠ 0)
    (hfa : fixnumOk a' = true) (hfs : fixnumOk s = true) (hfix : ∀ j ≤ i, fixnumOk (a' + j * s) = true)
    (hfuel : i < c.fuel) (hm : c.mode = .cruby ∨ i + 1 < 9223372036854775807) :
    ∃ t st', table ms (k + 5) "Enumerator#next" [.ref "Enumerator" a] c st = (.ok (.int (a' + i * s)), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧
      EnumSt st'.heap a (.ref "Array" w) (.sym aseqName) .nil (i + 1) none ∧
      st'.heap.length = (st.heap ++ t).length ∧ ∀ q, q ≠ a → st'.heap[q]? = (st.heap ++ t)[q]? := by
  obtain ⟨fs, hf, hrecv, hmeth, -⟩ := id hE
  obtain ⟨v, t, st', h1, hv, rest⟩ := enum_next_u (k := k) hms hE
    (aseq_inf_packSeqU hms hms1 hf hrecv hmeth hw hs hfa hfs hfix hfuel)
    (nextOkNilD_mono (nextOkNilD_of (aseq_nextOkNil hms hf hrecv hmeth)) 2) hm
  simp only [infR] at hv
  subst hv
  exact ⟨t, st', by simpa using h1, rest⟩

/-- **終わりのない ArithmeticSequence の `peek`**: `next` と同じ値 `a' + i * s` を返して覚える（位置は進めない）。 -/
theorem enumr_aseq_inf_peek {ms : Methods} {k a w i : Nat} {a' s : Int} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Array#%aseq_y&")
    (hE : EnumSt st.heap a (.ref "Array" w) (.sym aseqName) .nil i none)
    (hw : arrGet st.heap w = some [.int a', .int a', .nil, .int s, .bool false]) (hs : s ≠ 0)
    (hfa : fixnumOk a' = true) (hfs : fixnumOk s = true) (hfix : ∀ j ≤ i, fixnumOk (a' + j * s) = true)
    (hfuel : i < c.fuel) (hm : c.mode = .cruby ∨ i + 1 < 9223372036854775807) :
    ∃ t st', table ms (k + 5) "Enumerator#peek" [.ref "Enumerator" a] c st = (.ok (.int (a' + i * s)), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧
      EnumSt st'.heap a (.ref "Array" w) (.sym aseqName) .nil i (some (.int (a' + i * s))) ∧
      st'.heap.length = (st.heap ++ t).length ∧ ∀ q, q ≠ a → st'.heap[q]? = (st.heap ++ t)[q]? := by
  obtain ⟨fs, hf, hrecv, hmeth, -⟩ := id hE
  obtain ⟨v, t, st', h1, hv, rest⟩ := enum_peek_u (k := k) hms hE
    (aseq_inf_packSeqU hms hms1 hf hrecv hmeth hw hs hfa hfs hfix hfuel)
    (nextOkNilD_mono (nextOkNilD_of (aseq_nextOkNil hms hf hrecv hmeth)) 2) hm
  simp only [infR] at hv
  subst hv
  exact ⟨t, st', by simpa using h1, rest⟩

end SpinelSem
