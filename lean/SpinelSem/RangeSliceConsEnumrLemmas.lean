import SpinelSem.EnumrCallLemmas
import SpinelSem.ArrConsEnumrLemmas

/-!
# Range から直接作った `each_slice`・`each_cons` の Enumerator

docs/decisions/2026-12-08-range-slice-cons-enumr.md。`(lo..up).each_slice(k)`・`(lo..up).each_cons(k)`（ブロックなし）は、Range と
メソッドの名前と `k` を覚えた Enumerator になる。その `%each_pack` は、Range の `each_slice`・`each_cons` に、受けた値をそのまま
`yield` するブロックをつけて呼ぶ。Range の `each_slice`・`each_cons` はどちらも組み込みではなく Enumerable の本体で、区切りや窓を
組み立てるブロックを Range の組み込みの `each` に渡す。

- `range_each_cons_enumr`: ブロックなしの `(lo..up).each_cons(n)` が作る Enumerator
- `range_each_cons_stopsGEF`・`range_cons_enumr_chunkStopsE`・`range_cons_wi_reverse_each_stopsE`: `each_cons` の窓を順に渡す
  （配列の版 `arr_each_cons_stopsGEF` などの、組み込みの `each` を Range の `each` にしたもの）
- `slice_blk_stepB`: 区切りを組み立てるブロックの1回ぶんの、組み込みの `each` が呼ぶ形（`blockO`。`slice_blk_runEQ` から）
- `range_each_slice_stopsGEF`・`range_slice_enumr_chunkStopsE`・`range_slice_wi_reverse_each_stopsE`: `each_slice` の区切りを順に渡す
-/

namespace SpinelSem

/-! ## Range の `each` を値の列で言う形 -/

/-- **途中で止まりうる組み込みの `Range#each`（値の列の形）**: `each_range_stops` の、`i` 回目に渡す値を `(rangeVals a b x)[i]` で
言う形（`each_arr_stops` と同じ形にして、配列の版の補題の組み立てをそのまま使う）。 -/
theorem each_range_stopsV {blk : List Value → St → Outcome Value} {a b : Int} {x : Bool} {bound : Nat} {st : St}
    (I : Nat → St → Prop) (Q : Error → St → Prop)
    (hstep : ∀ i (hi : i < (rangeVals a b x).length) s, I i s →
      (∃ v s', blk [(rangeVals a b x)[i]] s = (.ok v, s') ∧ I (i + 1) s') ∨
      (∃ e s', blk [(rangeVals a b x)[i]] s = (.error e, s') ∧ Q e s'))
    (hbound : rangeLen a b x < bound) (h0 : I 0 st) :
    (∃ s', blockSendO mode blk bound (.range a b x) "each" [] st = (.ok (.range a b x), s') ∧ I (rangeLen a b x) s') ∨
    (∃ e s', blockSendO mode blk bound (.range a b x) "each" [] st = (brkResult e, s') ∧ Q e s') :=
  each_range_stops I Q (fun i hi s hI => by
    have := hstep i (by simpa using hi) s hI
    simpa using this) hbound h0

/-- Range の Enumerable の本体に渡すブロックつきの呼び出しは、その本体を呼ぶ（`sendBlock_array_enum` の Range 版）。 -/
theorem sendBlock_range_enum (call : Callee) (lo up : Int) (x : Bool) {f : String} (hf : enumFallback "Range" f true = true)
    (vs : List Value) (blk : Block) (c : Ctx) (st : St) :
    sendBlock call (.range lo up x) f vs blk c st =
      callBlockO (call (blockName (methodKey "Range" f)) (.range lo up x :: vs)
        { c with blk := some (yieldBlkO blk.ps blk.ls (blk.body c)) }) st := by
  simp [sendBlock, blockDispatchO, hf]

/-! ## `each_cons` -/

/-- **Integer の Range の `each_slice`・`each_cons` は、個数の上限（`enumBufE`）を見ない**: `size` が決まる受け手なので、本体 `k` と同じ。 -/
theorem denote_rangeBuf (call : Callee) (k : Expr) (c : Ctx) (st : St) {lo up : Int} {x : Bool}
    (hself : List.lookup selfKey st.env = some (.range lo up x)) :
    denote call (enumBufOfE "Range" k) c st = denote call k c st := by
  have hfb : enumFallback "Range" "end" false = false := by decide
  have he : ∀ inv, primSendO c.mode inv (.range lo up x) "end" [] st = (.ok (.int up), st) := fun _ => rfl
  simp [enumBufOfE, denote, rubym, selfVal, evalSelf, liftE, hself, denoteArgs_nil, dispatch, dispatchO, hfb, he, isAVH, isAV,
    Value.className, classAncestors, objectTail, reservedClassNames]

theorem rangeBuf_hasProcRet (k : Expr) : (enumBufOfE "Range" k).hasProcRet = k.hasProcRet := by
  simp [enumBufOfE, enumBufE, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE]

/-- Range の `each_cons` の本体。`arrEachConsBody` に、終わりが数でない Range の個数の検査（`enumBufOfE`）を足したもの。 -/
def rangeEachConsBody : Expr :=
  enumSizeArgE "each_cons" "invalid size" (.ite .blockGiven
    (enumBufOfE "Range" (.seq (.assign enumR (.arr []))
      (.seq (.sendBlock .self "each" [] [enumX] [enumX, enumY, cmpVar] consBlkE) .self)))
    (enumrNewE "each_cons" (.var cmpA)))

theorem builtinEnumTarget_rangeEachConsB :
    builtinEnumTarget? "Range#each_cons&" =
      some (enumMethod "Range" "each_cons" [cmpA] [] rangeEachConsBody, true) := by
  kernel_rfl

theorem builtinEnumTarget_rangeEachCons : ∃ E, builtinEnumTarget? "Range#each_cons" =
    some (enumMethod "Range" "each_cons" [cmpA] [] (enumSizeArgE "each_cons" "invalid size"
      (.ite .blockGiven E (enumrNewE "each_cons" (.var cmpA)))), false) ∧ E.hasProcRet = false :=
  ⟨_, by with_unfolding_all rfl, by with_unfolding_all decide⟩

/-- **ブロックなしの `(lo..up).each_cons(n)`**（`0 < n < 2^62`）は、ヒープの末尾に、受け手の Range と `each_cons` と `n` を覚えた
Enumerator を作る（`range_each_slice_enumr` の `each_cons` 版）。 -/
theorem range_each_cons_enumr {ms : Methods} {k : Nat} {lo up : Int} {x : Bool} {c : Ctx} {st : St} {n : Int}
    (hms : EnumrFree ms) (hr : NoDef ms "Range#each_cons") (hn : 0 < n) (hn' : n < 2 ^ 62) :
    ∃ fs, dispatch (table ms (k + 2)) (.range lo up x) "each_cons" [.int n] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      fieldsGet (st.heap ++ [.fields fs]) st.heap.length = some fs ∧ Env.lookup fs enumrRecv = .range lo up x ∧
      Env.lookup fs enumrMeth = .sym "each_cons" ∧ Env.lookup fs enumrArg = .int n := by
  obtain ⟨E, ht, hE⟩ := builtinEnumTarget_rangeEachCons
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h4, h5, h6⟩ := hms "Enumerator#initialize" (by decide)
  have hpr : (enumSizeArgE "each_cons" "invalid size" (.ite .blockGiven E (enumrNewE "each_cons" (.var cmpA)))).hasProcRet
      = false := by
    simp [enumSizeArgE, numNotIntE, outOfModelE, Expr.hasProcRet, Expr.hasProcRetList, hE, enumrNewE, argErrE]
  have hlt : ¬ (4611686018427387904 : Int) ≤ n := by omega
  have hle : ¬ n ≤ 0 := by omega
  have hfb : enumFallback "Range" "each_cons" false = true := by decide
  simp [dispatch, dispatchO, hfb]
  rw [table_succ]
  simp [invokeO, methodKey, h1, h2, h3, procCallName, ht, invokeBuiltinO, invokeDefO, enumMethod]
  simp only [hpr, withHomeO_false]
  simp [hlt, hle, enumSizeArgE, numNotIntE, argErrE, enumrNewE, denote, rubym, blockGivenM, blockMarker, selfVal, evalSelf, liftE, List.lookup, selfKey,
    denoteArgs_cons, denoteArgs_nil, newObj, ctorName, methodKey, symLit, cmpA, var, isAVH, isAV, Value.className,
    classAncestors, objectTail, reservedClassNames, evalBinOp_le, Env.lookup]
  simp only [table_succ]
  simp [invokeO, h4, h5, h6, procCallName, builtinEnumTarget_enumrInit, invokeBuiltinO, invokeDefO, enumrInitM]
  have hpr2 : ((Expr.assign ctorKey ((Expr.var ctorKey).send "%alloc" [])).seq
                    ((Expr.ivarSet enumrRecv (Expr.var cmpA)).seq
                      ((Expr.ivarSet enumrMeth (Expr.var cmpB)).seq
                        ((Expr.ivarSet enumrArg (Expr.var enumE3)).seq (Expr.var ctorKey))))).hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [denote, rubym, dispatch, dispatchO, allocName, allocO, ivarSet, ivarSetO, curRef, List.lookup, ctorKey, cmpA, cmpB,
    enumE3, Env.set, List.filter, fieldsGet, St.setHeap, denoteArgs_nil, enumrArg, enumrMeth, enumrRecv, Env.lookup, catchRetO]

/-- **Range の `each_cons(n) { ... }`（例外で抜けてよい形・窓の配列が新しいことつき）**: `lo..up`（`x` なら端を含まない）の
`each_cons(n)`（`0 < n < 2^62`）は、要素の列 `rangeVals lo up x` の長さ `n` の窓を、呼び出しの前のヒープ `h` より後ろの新しい配列にして
順に渡す。ブロックは成功して進むか、`break` か例外で抜けてよい。利用者のブロックは呼び出しの後に作った番地を書き換えない。
`arr_each_cons_stopsGEF` の、受け手が Range の場合（Range はヒープにないので、受け手を書き換えない前提は要らない）。 -/
theorem range_each_cons_stopsGEF {W : Nat → Prop} {ms : Methods} {k n : Nat} {lo up : Int} {x : Bool} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Range#each_cons&") (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : rangeLen lo up x < c.fuel)
    (hWt : ∀ j, h.length ≤ j → ¬ W j) :
    ChunkStopsE W (fun y s => table ms (k + 3) (blockName "Range#each_cons") [.range lo up x, .int n]
      { c with blk := some y } s) (fun _ => True) h (rangeLen lo up x + 1 - n)
      (fun i H v => eachConsR (rangeVals lo up x) n i H v ∧ ∃ q, v = .ref "Array" q ∧ h.length ≤ q) := by
  intro Y st J Q _ hst hJe hJh hJ0 hY
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : rangeEachConsBody.hasProcRet = false := by decide
  have hpr2 : consBlkE.hasProcRet = false := by decide
  have hlt : ¬ ((4611686018427387904 : Int) ≤ (n : Int)) := by omega
  have hn0 : n ≠ 0 := by omega
  let ys := rangeVals lo up x
  have hys : ys.length = rangeLen lo up x := rangeVals_length _ _ _
  dsimp only
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_rangeEachConsB]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod]
  simp [rangeEachConsBody, denote_rangeBuf (lo := lo) (up := up) (x := x), rangeBuf_hasProcRet, enumSizeArgE, numNotIntE, argErrE, enumrNewE, denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, arrLit, allocO,
    Methods.find?, Expr.hasProcRet, Expr.hasProcRetList, hpr2, cmpA, isAVH, isAV, Value.className, classAncestors, objectTail,
    reservedClassNames, evalBinOp_le, evalBinOp_ge, hlt, hn0,
    withHomeO, selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, Env.lookup, catchRetO, enumR, outOfModelE, bindO]
  rw [sendBlock_range]
  let Wi : Nat → Prop := fun j => W j ∨ h.length ≤ j
  let E1 : Env := [("%r", Value.ref "Array" st.heap.length), ("%block", Value.bool true), ("self", Value.range lo up x),
    ("%a", Value.int n)]
  let I : Nat → St → Prop := fun i s =>
    ConsInvV J ys n (.range lo up x) h Wi i { s with frames := s.env :: s.frames } ∧ HeapUpd Wi h s.heap
  let Q' : Error → St → Prop := fun e s => (∃ d w, e = .brkOut d w ∧ ∀ E : Env, Q e { s with env := E }) ∨
    ∃ cl m rv, e = .exc cl m rv ∧ ∀ E : Env, Q e { s with env := E }
  have h0 : I 0 (St.mk E1 st.out (st.heap ++ [.arr []]) st.frames) := by
    refine ⟨⟨E1, st.frames, st.env, st.heap, [.arr []], st.heap.length, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ => Nat.le_refl _, hst.1, .inr hst.1, ?_, Nat.zero_le _, ?_⟩,
      (hst.mono (fun j hj => .inl hj)).trans (HeapUpd.append _ _ _)⟩
    · rw [consPart_zero]; simp [arrGet]
    · rw [show 0 + 1 - n = 0 by omega]; simpa using hJ0
  have hstep : ∀ i (hi : i < ys.length) s, I i s →
      (∃ v s', (blockM [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) consBlkE)).run [ys[i]]
          { mode := c.mode, fuel := c.fuel, blk := some Y } s = (.ok v, s') ∧ I (i + 1) s') ∨
      (∃ e s', (blockM [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) consBlkE)).run [ys[i]]
          { mode := c.mode, fuel := c.fuel, blk := some Y } s = (.error e, s') ∧ Q' e s') := by
    intro i hi s ⟨hs, hu⟩
    rcases cons_blk_stepB (ms := ms) (k := k) (c := c) (Y := Y) (Q := Q) (Fl := st.frames.length) hn hn'
        (by rw [hys]; exact hfuel) hWt
        (fun j hj => hj) (fun j hj => .inl hj) hJe hJh
        (fun j hj s v hJ hu hR hq => hY j (by rw [← hys]; exact hj) s v hJ hu ⟨hR, hq⟩) i hi s hs hu
        (fun j hj => .inr (Nat.le_trans hu.1 hj)) with ⟨v', s', h1, h2, h3⟩ | ⟨d, w, s', h1, -, h3⟩ | ⟨cl, m, rv, s', h1, h2⟩
    · exact .inl ⟨v', s', h1, h3, hu.trans h2⟩
    · exact .inr ⟨_, s', h1, .inl ⟨d, w, rfl, h3⟩⟩
    · exact .inr ⟨_, s', h1, .inr ⟨cl, m, rv, rfl, h2⟩⟩
  dsimp only
  rcases each_range_stopsV (mode := c.mode) (bound := c.fuel) (a := lo) (b := up) (x := x)
      (blk := fun ws s => (blockM [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) consBlkE)).run ws
        { mode := c.mode, fuel := c.fuel, blk := some Y } s) I Q' hstep hfuel h0 with ⟨s', e, hI, hu'⟩ | ⟨e, s', e2, hq⟩
  · obtain ⟨E, F, E2, H1, t, q, hF, -, -, -, -, -, -, hself, hH, -, -, -, -, -, hJ⟩ := hI
    simp only [List.cons.injEq] at hF
    obtain ⟨rfl, rfl⟩ := hF
    erw [e]
    simp only [hself]
    refine ⟨_, _, rfl, .inl ⟨⟨_, rfl⟩, rfl, heapUpd_tail_iff.1 hu', ?_⟩⟩
    have := hJe _ _ st.env (hJh _ _ t hJ)
    rw [hH]; simpa [hys] using this
  · erw [e2]
    rcases hq with ⟨d, w, rfl, hQ⟩ | ⟨cl, m, rv, rfl, hQ⟩
    · exact ⟨_, _, rfl, .inr ⟨_, rfl, by simpa using hQ s'.env⟩⟩
    · exact ⟨_, _, rfl, .inr ⟨_, rfl, by simpa using hQ s'.env⟩⟩

/-- 番地 `b` の Enumerator が、Range の `each_cons(n)` を覚えていれば、その `%each_pack` は、受けた値をそのまま `yield` する
ブロックをつけて Range の `each_cons(n)` を呼ぶ。 -/
theorem range_cons_pack_unfold {ms : Methods} {k b : Nat} {lo up : Int} {x : Bool} {n : Int} {fs : List (String × Value)}
    {c : Ctx} {Y : Blk} {st : St} (hms0 : NoDef ms "Enumerator#%each_pack&") (hf : fieldsGet st.heap b = some fs)
    (hrecv : Env.lookup fs enumrRecv = .range lo up x) (hmeth : Env.lookup fs enumrMeth = .sym "each_cons")
    (harg : Env.lookup fs enumrArg = .int n) :
    table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b] { c with blk := some Y } st =
      blockCallEnd st.env (callBlockO (table ms (k + 3) (blockName "Range#each_cons") [.range lo up x, .int n]
        { c with blk := some (fwdBlk (table ms (k + 3)) c [enumX, enumY] Y) })
        { st with env := [("%block", .bool true), ("self", .ref "Enumerator" b)] }) := by
  obtain ⟨h1, h2, h3⟩ := hms0
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_pack]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, enumrEachE, Methods.find?]
  have hpr : (Expr.blockGiven.ite
                    ((Expr.ivar enumrMeth).caseWhen (List.map (fun k => [CasePat.sym k.fst]) enumrKinds)
                      (List.map (enumrCallE true) enumrKinds ++ [outOfModelE "Enumerator of this method"]))
                    Expr.self).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf, hmeth]
  have hcs : caseSelect c.mode (Value.sym "each_cons") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 11 := by
    cases c.mode <;> rfl
  simp only [hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE true)) _ 11 (by decide)]
  rw [show (enumrKinds.map (enumrCallE true))[11]'_ = enumrCallE true ("each_cons", true, false) from rfl,
    denote_enumrCallE_each_cons _ rfl hf hrecv (by decide)]
  simp [denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, harg,
    denoteArgs_cons, denoteArgs_nil, List.lookup]
  rw [sendBlock_range_enum _ _ _ _ (by decide)]
  rfl

/-- **Range の `each_cons(n)` の Enumerator の `%each_pack`（例外で抜けてよい形）**: 番地 `b` の Enumerator が `lo..up` の
`each_cons(n)`（`0 < n < 2^62`）を覚えていれば、その `%each_pack` は Range の要素の長さ `n` の窓を新しい配列（番地は呼び出しの前のヒープ
`h` より後ろ）にして順にブロックに渡す。ブロックは成功して進むか、`break` か例外で抜けてよい。ブロックは Enumerator `b` と、
呼び出しの後に作った番地を書き換えない。 -/
theorem range_cons_enumr_chunkStopsE {W : Nat → Prop} {ms : Methods} {k b n : Nat} {lo up : Int} {x : Bool}
    {fs : List (String × Value)} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Range#each_cons&") (hbW : ¬ W b)
    (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .range lo up x)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : rangeLen lo up x < c.fuel) :
    ChunkStopsE W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
      { c with blk := some y } s) (fun _ => True) h (rangeLen lo up x + 1 - n) (eachConsRF (rangeVals lo up x) n h.length) :=
  chunkStopsE_layer (ls := [enumX, enumY]) (table ms (k + 3)) c
    (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v)
    (range_each_cons_stopsGEF (k := k) hms1 hn hn' hfuel hWt)
    (fun Y st _ hst => range_cons_pack_unfold hms0 (hst.fieldsGet hbW hf) hrecv hmeth harg) ⟨rfl, rfl, by simp [enumX, enumY]⟩

/-- **Range の `each_cons(n)` の `with_index(o)` の Enumerator を `reverse_each { ... }` で回す（例外で抜けてよい形）**:
番地 `a` の Enumerator が番地 `b` の Enumerator の `with_index(o)` を覚え、`b` が `lo..up` の `each_cons(n)`（`0 < n < 2^62`）を
覚えていれば、ヒープの長さが `L` の状態から呼んだ `a` の `reverse_each { ... }` は、`i` 回目に番地 `L + 1` 以上の組の配列
`[x, o + (S - 1 - i)]` を渡す（`S` は窓の数 `n' + 1 - n`、`n'` は Range の要素の数。`x` は番地 `L + 1` 以上の配列で、中身は
Range の要素の `S - 1 - i` 番目からの長さ `n` の窓）。ブロックは成功して進むか、`break` か例外で抜けてよい。ブロックが書き換えてよい
番地 `W` は、呼び出しより後ろで `L` より前にあること。`arr_cons_wi_reverse_each_stopsE` の、一番内側が Range の `each_cons` の場合。 -/
theorem range_cons_wi_reverse_each_stopsE {W : Nat → Prop} {ms : Methods} {k a b L n : Nat} {lo up : Int} {x : Bool} {o : Int}
    {fs : List (String × Value)} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (hrev : NoDef ms "Enumerator#reverse_each&")
    (hcs : NoDef ms "Range#each_cons&")
    (hW : ∀ j, W j → h.length ≤ j ∧ j < L) (hL : h.length ≤ L) (hwr : WiRecv h a b o)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .range lo up x)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : rangeLen lo up x < c.fuel) (hmode : c.mode = .cruby ∨ rangeLen lo up x < 9223372036854775807)
    (hfit : ∀ j : Nat, j ≤ rangeLen lo up x + 1 - n → Fits c.mode (o + j)) :
    ChunkStopsE W (fun y s => table ms (k + 7) (blockName "Enumerator#reverse_each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => s.heap.length = L) h (rangeLen lo up x + 1 - n)
      (revR (rangeLen lo up x + 1 - n) (wiR (eachConsRF (rangeVals lo up x) n (L + 1)) o (L + 1))) := by
  have hbl := fieldsGet_lt hf
  have hlt : ∀ {q}, q < h.length → ¬ (W q ∨ q = L) :=
    fun hq hw => hw.elim (fun hw => by have := (hW _ hw).1; omega) (fun h => by omega)
  refine wi_reverse_each_stopsELR (k := k + 2) (Pb := fun _ => True) hms hwi hrev hW hL hwr
    (fun H hu hH => ⟨trivial, ?_⟩) ?_ ?_ (by omega) (hmode.imp id (fun h => by omega)) hfit
  · have hin := range_cons_enumr_chunkStopsE (W := fun j => W j ∨ j = L) (k := k) (c := c) (hms _ (by decide)) hcs
      (hlt hbl)
      (fun j hj hw => hw.elim (fun hw => by have := (hW j hw).2; omega) (fun h => by omega))
      (hu.fieldsGet (hlt hbl) hf) hrecv hmeth harg hn hn' hfuel
    rw [hH] at hin
    exact hin
  · intro i H t v ⟨⟨q, hv, hg⟩, hfr⟩
    exact ⟨⟨q, hv, arrGet_append_list hg t⟩, hfr⟩
  · intro i H H' v ⟨⟨q, hv, hg⟩, q', hv', hq'⟩ hu
    have hqq : q = q' := by rw [hv] at hv'; cases hv'; rfl
    subst hqq
    exact ⟨⟨q, hv, hu.arrGet (fun hw => hw.elim (fun hw => by have := (hW _ hw).2; omega) (fun h => by omega)) hg⟩,
      q, hv', hq'⟩

/-! ## `each_slice` -/

/-- **区切りを組み立てるブロックの1回ぶん（組み込みの `each` が呼ぶ形）**: `slice_blk_runEQ` の、ブロックを `blockO` で呼ぶ形。
ローカル変数 `s.env` が `each_slice` の本体の変数で、`frames` は呼び出し元のまま。不変条件は、ローカル変数を `frames` の先頭に
積んだ状態で `SliceInvV` を言う。 -/
theorem slice_blk_stepB {W Wi Wq : Nat → Prop} {ms : Methods} {k n : Nat} {sv : Value} {c : Ctx} {Y : Blk} {h : Heap}
    {ys : List Value} {J : Nat → St → Prop} {Q : Error → St → Prop} {Fl : Nat} (hn : 0 < n)
    (hWin : ∀ j, Wi j → W j ∨ h.length ≤ j) (hWW : ∀ j, W j → Wi j) (hWq : ∀ j, Wq j → Wi j)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hY : ∀ j, j < sliceLen ys.length n → ∀ s v, J j s → HeapUpd W h s.heap →
      eachSliceR ys n j s.heap v → (∃ q, v = .ref "Array" q ∧ Wq q) →
      (∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (j + 1) s') ∨
      (∃ d w s', Y [v] s = (.error (.brkOut d w), s') ∧ d < Fl ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E }))
    (i : Nat) (hi : i < ys.length) (s : St) (hs : SliceInvV J ys n sv Wq i { s with frames := s.env :: s.frames })
    (hu : HeapUpd Wi h s.heap) (hfresh : ∀ j, s.heap.length ≤ j → Wq j) :
    (∃ v' s', blockO [enumX] [enumX, enumY, cmpVar] (sliceBlkM (table ms (k + 2))
        { mode := c.mode, fuel := c.fuel, blk := some Y }) [ys[i]] s = (.ok v', s') ∧
        HeapUpd Wi s.heap s'.heap ∧ SliceInvV J ys n sv Wq (i + 1) { s' with frames := s'.env :: s'.frames }) ∨
    (∃ d w s', blockO [enumX] [enumX, enumY, cmpVar] (sliceBlkM (table ms (k + 2))
        { mode := c.mode, fuel := c.fuel, blk := some Y }) [ys[i]] s = (.error (.brkOut d w), s') ∧ d < Fl ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
    (∃ cl m rv s', blockO [enumX] [enumX, enumY, cmpVar] (sliceBlkM (table ms (k + 2))
        { mode := c.mode, fuel := c.fuel, blk := some Y }) [ys[i]] s = (.error (.exc cl m rv), s') ∧
        ∀ E : Env, Q (.exc cl m rv) { s' with env := E }) := by
  have hrun := slice_blk_runEQ (ms := ms) (k := k) (c := c) (Q := Q) (Fl := Fl) hn hWin hWW hWq hJe hJh hY i hi _ hs hu hfresh
    s.env s.frames rfl
  have hb : bindParams s.env [enumX] [ys[i]] = s.env.set "%x" ys[i] := by simp [bindParams, enumX]
  simp only [blockO, List.length_singleton, Nat.le_refl, and_self, true_or, ite_true, hb]
  rcases hrun with ⟨v', s', h1, h2, h3⟩ | ⟨d, w, s', h1, h2, h3⟩ | ⟨cl, m, rv, s', h1, h2⟩
  · left
    refine ⟨v', { s' with env := restoreVars s.env [enumX, enumY, cmpVar] s'.env }, by rw [h1]; rfl, h2, ?_⟩
    obtain ⟨E, F, rest⟩ := h3
    exact ⟨E, F, rest⟩
  · right; left
    exact ⟨d, w, { s' with env := restoreVars s.env [enumX, enumY, cmpVar] s'.env }, by rw [h1]; rfl, h2,
      fun E => by simpa using h3 E⟩
  · right; right
    exact ⟨cl, m, rv, { s' with env := restoreVars s.env [enumX, enumY, cmpVar] s'.env }, by rw [h1]; rfl,
      fun E => by simpa using h2 E⟩

/-- Range の `each_slice` の本体（Enumerable の `each_slice` の、ブロックなしなら Enumerator を作る形）。`enumrEachSliceBody` の
`%each_pack` が `each` になったもの。 -/
def rangeEachSliceBody : Expr :=
  enumSizeArgE "each_slice" "invalid slice size" (.ite .blockGiven
    (enumBufOfE "Range" <| .seq (.assign enumR (.arr []))
      (.seq (.sendBlock .self "each" [] [enumX] [enumX, enumY, cmpVar] (.seq (enumPushE enumR (.var enumX))
           (.ite (.binop .eq (.send (.var enumR) "length" []) (.var cmpA))
             (.seq (.yield [.var enumR]) (.assign enumR (.arr []))) .nil)))
         (.seq (.ite (.binop .gt (.send (.var enumR) "length" []) (.int 0)) (.yield [.var enumR]) .nil) .self)))
    (enumrNewE "each_slice" (.var cmpA)))

theorem builtinEnumTarget_rangeEachSliceB :
    builtinEnumTarget? "Range#each_slice&" =
      some (enumMethod "Range" "each_slice" [cmpA] [] rangeEachSliceBody, true) := by
  kernel_rfl

/-- **Range の `each_slice(n) { ... }`（例外で抜けてよい形・区切りの配列が新しいことつき）**: `lo..up`（`x` なら端を含まない）の
`each_slice(n)`（`0 < n < 2^62`）は、要素の列 `rangeVals lo up x` を `n` 個ずつに区切った、呼び出しの前のヒープ `h` より後ろの新しい
配列を順に渡す。ブロックは成功して進むか、`break` か例外で抜けてよい。`enumr_each_slice_stopsGEF` の、受け手が Range の場合
（中の繰り返しは Range の組み込みの `each`）。 -/
theorem range_each_slice_stopsGEF {W : Nat → Prop} {ms : Methods} {k n : Nat} {lo up : Int} {x : Bool} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Range#each_slice&") (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : rangeLen lo up x < c.fuel) :
    ChunkStopsE W (fun y s => table ms (k + 3) (blockName "Range#each_slice") [.range lo up x, .int n]
      { c with blk := some y } s) (fun _ => True) h (sliceLen (rangeLen lo up x) n)
      (fun i H v => eachSliceR (rangeVals lo up x) n i H v ∧ ∃ q, v = .ref "Array" q ∧ h.length ≤ q) := by
  intro Y st J Q _ hst hJe hJh hJ0 hY
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : rangeEachSliceBody.hasProcRet = false := by decide
  have hlt : ¬ ((4611686018427387904 : Int) ≤ (n : Int)) := by omega
  have hn0 : n ≠ 0 := by omega
  let ys := rangeVals lo up x
  have hys : ys.length = rangeLen lo up x := rangeVals_length _ _ _
  dsimp only
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_rangeEachSliceB]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod]
  simp [rangeEachSliceBody, denote_rangeBuf (lo := lo) (up := up) (x := x), rangeBuf_hasProcRet, enumSizeArgE, numNotIntE, argErrE, enumrNewE, denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, arrLit, allocO,
    enumPushE, Methods.find?, Expr.hasProcRet, Expr.hasProcRetList, cmpA, isAVH, isAV, Value.className, classAncestors, objectTail,
    reservedClassNames, evalBinOp_le, evalBinOp_ge, hlt, hn0,
    withHomeO, selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, Env.lookup, catchRetO, enumR, outOfModelE, bindO]
  rw [sendBlock_range]
  let Wi : Nat → Prop := fun j => W j ∨ h.length ≤ j
  let Wq : Nat → Prop := fun j => h.length ≤ j
  let E1 : Env := [("%r", Value.ref "Array" st.heap.length), ("%block", Value.bool true), ("self", Value.range lo up x),
    ("%a", Value.int n)]
  let ctx : Ctx := { mode := c.mode, fuel := c.fuel, blk := some Y }
  let I : Nat → St → Prop := fun i s =>
    SliceInvV J ys n (.range lo up x) Wq i { s with frames := s.env :: s.frames } ∧ HeapUpd Wi h s.heap
  let Q' : Error → St → Prop := fun e s => (∃ d w, e = .brkOut d w ∧ ∀ E : Env, Q e { s with env := E }) ∨
    ∃ cl m rv, e = .exc cl m rv ∧ ∀ E : Env, Q e { s with env := E }
  have h0 : I 0 (St.mk E1 st.out (st.heap ++ [.arr []]) st.frames) := by
    refine ⟨⟨E1, st.frames, st.env, st.heap, [.arr []], st.heap.length, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      Nat.le_refl _, hst.1, ?_, Nat.zero_le _, by simpa using hJ0⟩,
      (hst.mono (fun j hj => .inl hj)).trans (HeapUpd.append _ _ _)⟩
    rw [slicePart_zero]; simp [arrGet]
  have hstep : ∀ i (hi : i < ys.length) s, I i s →
      (∃ v s', blockO [enumX] [enumX, enumY, cmpVar] (sliceBlkM (table ms (k + 2)) ctx) [ys[i]] s = (.ok v, s') ∧
        I (i + 1) s') ∨
      (∃ e s', blockO [enumX] [enumX, enumY, cmpVar] (sliceBlkM (table ms (k + 2)) ctx) [ys[i]] s = (.error e, s') ∧
        Q' e s') := by
    intro i hi s ⟨hs, hu⟩
    rcases slice_blk_stepB (ms := ms) (k := k) (c := c) (Y := Y) (Q := Q) (Fl := st.frames.length) (Wq := Wq) hn
        (fun j hj => hj) (fun j hj => .inl hj) (fun j hj => .inr hj) hJe hJh
        (fun j hj s v hJ hu hR ⟨q, hq, hwq⟩ => hY j (by rw [← hys]; exact hj) s v hJ hu ⟨hR, q, hq, hwq⟩) i hi s hs hu
        (fun j hj => Nat.le_trans hu.1 hj) with ⟨v', s', h1, h2, h3⟩ | ⟨d, w, s', h1, -, h3⟩ | ⟨cl, m, rv, s', h1, h2⟩
    · exact .inl ⟨v', s', h1, h3, hu.trans h2⟩
    · exact .inr ⟨_, s', h1, .inl ⟨d, w, rfl, h3⟩⟩
    · exact .inr ⟨_, s', h1, .inr ⟨cl, m, rv, rfl, h2⟩⟩
  dsimp only
  rcases each_range_stopsV (mode := c.mode) (bound := c.fuel) (a := lo) (b := up) (x := x)
      (blk := fun ws s => blockO [enumX] [enumX, enumY, cmpVar] (sliceBlkM (table ms (k + 2)) ctx) ws s) I Q' hstep hfuel h0 with
    ⟨s', e, hI, hu'⟩ | ⟨e, s', e2, hq⟩
  · obtain ⟨E, F, E2, H1, t, q, hF, hr, hm, hx, hy, hc, ha, hself, hH, hq1, hq2, hg, hil, hJ⟩ := hI
    simp only [List.cons.injEq] at hF
    obtain ⟨hE, hFr⟩ := hF
    erw [e]
    rw [← hys] at hg hJ
    have hlen : (slicePart ys n ys.length).length = ys.length % n := slicePart_length (Nat.le_refl _)
    have hr0 : List.lookup "%r" s'.env = some (.ref "Array" q) := by rw [hE]; exact hr
    have hm0 : List.lookup blockMarker s'.env = some (.bool true) := by rw [hE]; exact hm
    have hs0 : List.lookup "self" s'.env = some (.range lo up x) := by rw [hE]; exact hself
    have hJs : J (ys.length / n) s' := by
      have := hJe _ _ s'.env (hJh _ _ t hJ); rw [← hH, ← hFr] at this; simpa using this
    have hUs : HeapUpd W h s'.heap := heapUpd_tail_iff.1 hu'
    dsimp only
    simp only [hr0]
    simp [dispatch_array, arraySendO, hg, hlen, evalBinOp, liftE, intBinOp]
    by_cases hz : ys.length % n = 0
    · have hJs' : J (sliceLen ys.length n) { s' with env := st.env } := by
        rw [sliceLen_of_dvd hn hz]; simpa using hJe _ _ st.env hJs
      have hzz : ¬ (0 : Int) < (ys.length : Int) % (n : Int) := by rw [← Int.natCast_emod]; omega
      simp [hzz, hs0]
      refine ⟨_, _, ⟨rfl, rfl⟩, .inl ⟨⟨_, rfl⟩, rfl, hUs, ?_⟩⟩
      rw [← hys]; exact hJs'
    · have hpos : 0 < ys.length % n := Nat.pos_of_ne_zero hz
      have hlt : ys.length / n < sliceLen ys.length n := by rw [sliceLen_of_ndvd hn hz]; omega
      have hR : eachSliceR ys n (ys.length / n) s'.heap (.ref "Array" q) := ⟨q, rfl, by rw [hg, slicePart_end hn]⟩
      have hyl : yieldM [Value.ref "Array" q] { mode := c.mode, fuel := c.fuel, blk := some Y } s' =
          Y [Value.ref "Array" q] s' := yieldM_run rfl hm0 _
      have hzz : (0 : Int) < (ys.length : Int) % (n : Int) := by rw [← Int.natCast_emod]; omega
      simp [hzz, denoteArgs_cons, denoteArgs_nil, denote, rubym, var, Env.lookup_of_lookup hr0]
      erw [hyl]
      rcases hY (ys.length / n) (by rw [← hys]; exact hlt) _ _ hJs hUs ⟨hR, q, rfl, hq2⟩ with
          ⟨v', s3, hY2, he3, hu3, hJ3⟩ | ⟨d, w, s3, hY2, hd, hQ⟩ | ⟨cl, m, rv, s3, hY2, hQ⟩
      · erw [hY2]
        simp [he3, hs0]
        refine ⟨_, _, ⟨rfl, rfl⟩, .inl ⟨⟨_, rfl⟩, rfl, hUs.trans hu3, ?_⟩⟩
        rw [← hys, sliceLen_of_ndvd hn hz]; simpa using hJe _ _ st.env hJ3
      · erw [hY2]
        exact ⟨_, _, rfl, .inr ⟨_, rfl, by simpa using hQ s3.env⟩⟩
      · erw [hY2]
        exact ⟨_, _, rfl, .inr ⟨_, rfl, by simpa using hQ _⟩⟩
  · erw [e2]
    rcases hq with ⟨d, w, rfl, hQ⟩ | ⟨cl, m, rv, rfl, hQ⟩
    · exact ⟨_, _, rfl, .inr ⟨_, rfl, by simpa using hQ s'.env⟩⟩
    · exact ⟨_, _, rfl, .inr ⟨_, rfl, by simpa using hQ s'.env⟩⟩

/-- 番地 `b` の Enumerator が、Range の `each_slice(n)` を覚えていれば、その `%each_pack` は、受けた値をそのまま `yield` する
ブロックをつけて Range の `each_slice(n)` を呼ぶ。 -/
theorem range_slice_pack_unfold {ms : Methods} {k b : Nat} {lo up : Int} {x : Bool} {n : Int} {fs : List (String × Value)}
    {c : Ctx} {Y : Blk} {st : St} (hms0 : NoDef ms "Enumerator#%each_pack&") (hf : fieldsGet st.heap b = some fs)
    (hrecv : Env.lookup fs enumrRecv = .range lo up x) (hmeth : Env.lookup fs enumrMeth = .sym "each_slice")
    (harg : Env.lookup fs enumrArg = .int n) :
    table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b] { c with blk := some Y } st =
      blockCallEnd st.env (callBlockO (table ms (k + 3) (blockName "Range#each_slice") [.range lo up x, .int n]
        { c with blk := some (fwdBlk (table ms (k + 3)) c [enumX, enumY] Y) })
        { st with env := [("%block", .bool true), ("self", .ref "Enumerator" b)] }) := by
  obtain ⟨h1, h2, h3⟩ := hms0
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_pack]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, enumrEachE, Methods.find?]
  have hpr : (Expr.blockGiven.ite
                    ((Expr.ivar enumrMeth).caseWhen (List.map (fun k => [CasePat.sym k.fst]) enumrKinds)
                      (List.map (enumrCallE true) enumrKinds ++ [outOfModelE "Enumerator of this method"]))
                    Expr.self).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf, hmeth]
  have hcs : caseSelect c.mode (Value.sym "each_slice") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 10 := by
    cases c.mode <;> rfl
  simp only [hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE true)) _ 10 (by decide)]
  rw [show (enumrKinds.map (enumrCallE true))[10]'_ = enumrCallE true ("each_slice", true, false) from rfl,
    denote_enumrCallE_each_slice _ rfl hf hrecv (by decide)]
  simp [denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, harg,
    denoteArgs_cons, denoteArgs_nil, List.lookup]
  rw [sendBlock_range_enum _ _ _ _ (by decide)]
  rfl

/-- **Range の `each_slice(n)` の Enumerator の `%each_pack`（例外で抜けてよい形）**: 番地 `b` の Enumerator が `lo..up` の
`each_slice(n)`（`0 < n < 2^62`）を覚えていれば、その `%each_pack` は Range の要素を `n` 個ずつに区切った新しい配列（番地は呼び出しの
前のヒープ `h` より後ろ）を順にブロックに渡す。ブロックは成功して進むか、`break` か例外で抜けてよい。ブロックは Enumerator `b` を
書き換えない。 -/
theorem range_slice_enumr_chunkStopsE {W : Nat → Prop} {ms : Methods} {k b n : Nat} {lo up : Int} {x : Bool}
    {fs : List (String × Value)} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Range#each_slice&") (hbW : ¬ W b)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .range lo up x)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_slice") (harg : Env.lookup fs enumrArg = .int n)
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : rangeLen lo up x < c.fuel) :
    ChunkStopsE W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
      { c with blk := some y } s) (fun _ => True) h (sliceLen (rangeLen lo up x) n)
      (eachSliceRF (rangeVals lo up x) n h.length) :=
  chunkStopsE_layer (ls := [enumX, enumY]) (table ms (k + 3)) c
    (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v)
    (range_each_slice_stopsGEF (k := k) hms1 hn hn' hfuel)
    (fun Y st _ hst => range_slice_pack_unfold hms0 (hst.fieldsGet hbW hf) hrecv hmeth harg) ⟨rfl, rfl, by simp [enumX, enumY]⟩

/-- **Range の `each_slice(n)` の `with_index(o)` の Enumerator を `reverse_each { ... }` で回す（例外で抜けてよい形）**:
番地 `a` の Enumerator が番地 `b` の Enumerator の `with_index(o)` を覚え、`b` が `lo..up` の `each_slice(n)`（`0 < n < 2^62`）を
覚えていれば、ヒープの長さが `L` の状態から呼んだ `a` の `reverse_each { ... }` は、`i` 回目に番地 `L + 1` 以上の組の配列
`[x, o + (S - 1 - i)]` を渡す（`S` は区切りの数 `sliceLen n' n`、`n'` は Range の要素の数。`x` は番地 `L + 1` 以上の配列で、中身は
`sliceAt (rangeVals lo up x) n (S - 1 - i)`）。ブロックは成功して進むか、`break` か例外で抜けてよい。ブロックが書き換えてよい
番地 `W` は、呼び出しより後ろで `L` より前にあること。`arr_slice_wi_reverse_each_stopsE` の、一番内側が Range の `each_slice` の場合。 -/
theorem range_slice_wi_reverse_each_stopsE {W : Nat → Prop} {ms : Methods} {k a b L n : Nat} {lo up : Int} {x : Bool} {o : Int}
    {fs : List (String × Value)} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (hrev : NoDef ms "Enumerator#reverse_each&")
    (hsl : NoDef ms "Range#each_slice&")
    (hW : ∀ j, W j → h.length ≤ j ∧ j < L) (hL : h.length ≤ L) (hwr : WiRecv h a b o)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .range lo up x)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_slice") (harg : Env.lookup fs enumrArg = .int n)
    (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : rangeLen lo up x < c.fuel) (hmode : c.mode = .cruby ∨ rangeLen lo up x < 9223372036854775807)
    (hfit : ∀ j : Nat, j ≤ sliceLen (rangeLen lo up x) n → Fits c.mode (o + j)) :
    ChunkStopsE W (fun y s => table ms (k + 7) (blockName "Enumerator#reverse_each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => s.heap.length = L) h (sliceLen (rangeLen lo up x) n)
      (revR (sliceLen (rangeLen lo up x) n) (wiR (eachSliceRF (rangeVals lo up x) n (L + 1)) o (L + 1))) := by
  have hbl := fieldsGet_lt hf
  have hSL : sliceLen (rangeLen lo up x) n ≤ rangeLen lo up x := sliceLen_le hn
  have hlt : ∀ {q}, q < h.length → ¬ (W q ∨ q = L) :=
    fun hq hw => hw.elim (fun hw => by have := (hW _ hw).1; omega) (fun h => by omega)
  refine wi_reverse_each_stopsELR (k := k + 2) (Pb := fun _ => True) hms hwi hrev hW hL hwr
    (fun H hu hH => ⟨trivial, ?_⟩) ?_ ?_ (by omega) (hmode.imp id (fun h => by omega)) hfit
  · have hin := range_slice_enumr_chunkStopsE (W := fun j => W j ∨ j = L) (k := k) (c := c) (hms _ (by decide)) hsl
      (hlt hbl) (hu.fieldsGet (hlt hbl) hf) hrecv hmeth harg hn hn' hfuel
    rw [hH] at hin
    exact hin
  · intro i H t v ⟨⟨q, hv, hg⟩, hfr⟩
    exact ⟨⟨q, hv, arrGet_append_list hg t⟩, hfr⟩
  · intro i H H' v ⟨⟨q, hv, hg⟩, q', hv', hq'⟩ hu
    have hqq : q = q' := by rw [hv] at hv'; cases hv'; rfl
    subst hqq
    exact ⟨⟨q, hv, hu.arrGet (fun hw => hw.elim (fun hw => by have := (hW _ hw).2; omega) (fun h => by omega)) hg⟩,
      q, hv', hq'⟩

end SpinelSem
