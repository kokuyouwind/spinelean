import SpinelSem.SliceWiRevEachLemmas

/-!
# 配列から直接作った `each_slice` の Enumerator

docs/decisions/2026-12-08-arr-slice-enumr.md。`xs.each_slice(k)`（ブロックなし）は、配列 `xs` と `each_slice` と `k` を覚えた
Enumerator になる。その `%each_pack` は、配列の組み込みの `each_slice` に、受けた値をそのまま `yield` するブロックをつけて呼ぶ。
これまでの補題は、覚えた受け手が Enumerator の場合（`xs.each.each_slice(k)`）だけだった。

- `blockLoop_slice_stops`・`each_slice_stops`: 組み込みの `Array#each_slice` の、ブロックが `break` か例外で抜けてよい形
  （`blockLoop_slice_inv`・`each_slice_inv` の一般化）
- `arr_slice_enumr_chunkStopsE`: 配列の `each_slice(n)` の Enumerator の `%each_pack` は、配列を `n` 個ずつに区切った新しい配列を
  順にブロックに渡す（`ChunkStopsE`。区切りの配列は呼び出しより後ろにある）
- `arr_slice_wi_reverse_each_stopsE`: その `with_index(o)` の Enumerator を `reverse_each { ... }` で回す
-/

namespace SpinelSem

/-- **`each_slice` の繰り返し（途中で止まりうる形）**: `blockLoop_slice_inv` の、ブロックが失敗 `e` で終わってよい形。
配列 `a` の中身はいつも `xs`。`i` 回目のブロックはヒープの末尾に置いた新しい配列 `sliceAt xs k i` を受け取り、不変条件を
`I (i + 1)` に進めるか、失敗 `e` で `Q e` を満たして終わる。 -/
theorem blockLoop_slice_stops {blk : List Value → St → Outcome Value} {a k : Nat} {xs : List Value} (hk : 0 < k)
    (I : Nat → St → Prop) (Q : Error → St → Prop) (harr : ∀ i s, I i s → arrGet s.heap a = some xs)
    (hstep : ∀ i, i < sliceLen xs.length k → ∀ s, I i s →
      (∃ v s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr (sliceAt xs k i)] } = (.ok v, s') ∧
        I (i + 1) s') ∨
      (∃ e s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr (sliceAt xs k i)] } = (.error e, s') ∧
        Q e s')) :
    ∀ n i s, sliceLen xs.length k - i < n → i ≤ sliceLen xs.length k → I i s →
      (∃ ws s', blockLoop (sliceBlk blk a k) (sliceNext a k) i n s = (.ok ws, s') ∧ I (sliceLen xs.length k) s') ∨
      (∃ e s', blockLoop (sliceBlk blk a k) (sliceNext a k) i n s = (.error e, s') ∧ Q e s') := by
  intro n
  induction n with
  | zero => intro i s h; omega
  | succ n ih =>
    intro i s hn hi hI
    have ha := harr i s hI
    by_cases hlt : i < sliceLen xs.length k
    · have hnx : sliceNext a k i s = some (.int i) := by
        simp [sliceNext, ha, (lt_sliceLen_iff hk).1 hlt]
      rcases hstep i hlt s hI with ⟨v, s1, h1, hI1⟩ | ⟨e, s1, h1, hQ⟩
      · have hb : sliceBlk blk a k [.int (i : Int)] s = (.ok v, s1) := by
          simp only [sliceBlk, ha, Int.toNat_natCast, allocO, bindO_ok]
          exact h1
        rcases ih (i + 1) s1 (by omega) (by omega) hI1 with ⟨ws, s2, h2, hI2⟩ | ⟨e, s2, h2, hQ⟩
        · exact .inl ⟨v :: ws, s2, by simp [blockLoop, hnx, hb, h2], hI2⟩
        · exact .inr ⟨e, s2, by simp [blockLoop, hnx, hb, h2], hQ⟩
      · have hb : sliceBlk blk a k [.int (i : Int)] s = (.error e, s1) := by
          simp only [sliceBlk, ha, Int.toNat_natCast, allocO, bindO_ok]
          exact h1
        exact .inr ⟨e, s1, by simp [blockLoop, hnx, hb], hQ⟩
    · have hi' : i = sliceLen xs.length k := by omega
      subst hi'
      have hnx : sliceNext a k (sliceLen xs.length k) s = none := by
        have : ¬ sliceLen xs.length k * k < xs.length := fun h => by
          have := (lt_sliceLen_iff hk).2 h
          omega
        simp [sliceNext, ha, this]
      exact .inl ⟨[], s, by simp [blockLoop, hnx], hI⟩

/-- **途中で止まりうる組み込みの `ary.each_slice(k) { ... }`**（`k` は正）: `blockLoop_slice_stops` を `each_slice` に当てた形。
回し切れば受け手を返して `I` を区切りの数まで進め、どこかで失敗 `e` で終われば `brkResult e` を返して `Q e` を満たす。 -/
theorem each_slice_stops {blk : List Value → St → Outcome Value} {a k : Nat} {xs : List Value} {bound : Nat} {st : St}
    (hk : 0 < k) (I : Nat → St → Prop) (Q : Error → St → Prop) (harr : ∀ i s, I i s → arrGet s.heap a = some xs)
    (hstep : ∀ i, i < sliceLen xs.length k → ∀ s, I i s →
      (∃ v s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr (sliceAt xs k i)] } = (.ok v, s') ∧
        I (i + 1) s') ∨
      (∃ e s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr (sliceAt xs k i)] } = (.error e, s') ∧
        Q e s'))
    (hbound : sliceLen xs.length k < bound) (h0 : I 0 st) :
    (∃ s', blockSendO mode blk bound (.ref "Array" a) "each_slice" [.int k] st = (.ok (.ref "Array" a), s') ∧
      I (sliceLen xs.length k) s') ∨
    (∃ e s', blockSendO mode blk bound (.ref "Array" a) "each_slice" [.int k] st = (brkResult e, s') ∧ Q e s') := by
  have hk' : ¬ ((k : Int) ≤ 0) := by omega
  rcases blockLoop_slice_stops hk I Q harr hstep bound 0 st (by omega) (by omega) h0 with ⟨ws, s', h, hI⟩ | ⟨e, s', h, hQ⟩
  · exact .inl ⟨s', by simp [blockSendO, eachSliceO, Int.toNat_natCast, h]; omega, hI⟩
  · refine .inr ⟨e, s', ?_, hQ⟩
    simp only [blockSendO, eachSliceO, hk', Int.toNat_natCast, h, ite_false]
    cases e <;> rfl

/-- **配列の `each_slice(n)` の Enumerator の `%each_pack`（例外で抜けてよい形）**: 番地 `b` の Enumerator が番地 `p` の配列 `ys` の
`each_slice(n)`（`0 < n`）を覚えていれば、その `%each_pack` は `ys` を `n` 個ずつに区切った新しい配列（番地は呼び出しの前のヒープ `h`
より後ろ）を順にブロックに渡す。ブロックは成功して進むか、`break` か例外で抜けてよい。ブロックは配列 `p` と Enumerator `b` を
書き換えない。 -/
theorem arr_slice_enumr_chunkStopsE {W : Nat → Prop} {ms : Methods} {k b p n : Nat} {fs : List (String × Value)}
    {ys : List Value} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hbW : ¬ W b) (hpW : ¬ W p)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" p)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_slice") (harg : Env.lookup fs enumrArg = .int n)
    (ha : arrGet h p = some ys) (hn : 0 < n) (hfuel : sliceLen ys.length n < c.fuel) :
    ChunkStopsE W (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
      { c with blk := some y } s) (fun _ => True) h (sliceLen ys.length n) (eachSliceRF ys n h.length) := by
  intro y st J Q _ hst hJe hJh hJ0 hy
  dsimp only
  have hf' := hst.fieldsGet hbW hf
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
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf', hmeth]
  have hcs : caseSelect c.mode (Value.sym "each_slice") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 10 := by
    cases c.mode <;> rfl
  simp only [hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE true)) _ 10 (by decide)]
  simp [enumrKinds, enumrCallE, aseqName, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf', hrecv, harg,
    denoteArgs_cons, denoteArgs_nil, List.lookup]
  rw [sendBlock_array]
  let P0 : Env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" b)]
  let c' : Ctx := { mode := c.mode, fuel := c.fuel, blk := some y }
  let blk : List Value → St → Outcome Value := fun ws s =>
    (blockM [enumX] [enumX, enumY] (do let l ← denoteArgs (table ms (k + 1)) [Expr.var enumX]; yieldM l)).run ws c' s
  let I : Nat → St → Prop := fun i s => J i s ∧ HeapUpd W h s.heap ∧ s.env = P0
  let Q' : Error → St → Prop := fun e s => (∃ d w, e = .brkOut d w ∧ Q e s) ∨
    ∃ cl m rv, e = .exc cl m rv ∧ ∀ (E : Env), Q e { s with env := E }
  have hstep : ∀ i, i < sliceLen ys.length n → ∀ s, I i s →
      (∃ v s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr (sliceAt ys n i)] } = (.ok v, s') ∧
        I (i + 1) s') ∨
      (∃ e s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr (sliceAt ys n i)] } = (.error e, s') ∧
        Q' e s') := by
    intro i hi s ⟨hJs, hhs, hes⟩
    let v : Value := .ref "Array" s.heap.length
    let s1 : St := { s with heap := s.heap ++ [.arr (sliceAt ys n i)] }
    have hJ1 := hJe i s1 (P0.set enumX v) (hJh i s [.arr (sliceAt ys n i)] hJs)
    have hhs1 : HeapUpd W h s1.heap := hhs.trans (HeapUpd.append _ _ _)
    have hR : eachSliceRF ys n h.length i { s1 with env := P0.set enumX v }.heap v :=
      ⟨⟨s.heap.length, rfl, by simp [s1, arrGet]⟩, s.heap.length, rfl, hhs.1⟩
    have hmk : List.lookup blockMarker (P0.set enumX v) = some (.bool true) := by
      simp [P0, Env.set, List.lookup, blockMarker, enumX]
    rcases hy i hi _ v hJ1 hhs1 hR with ⟨v', s', e1, he1, hh1, hJ2⟩ | ⟨d, w, s', e1, -, hQ⟩ | ⟨cl, m, rv, s', e1, hQ⟩
    · left
      refine ⟨v', { s' with env := P0 }, ?_, hJe _ _ _ hJ2, hhs1.trans hh1, rfl⟩
      simp [blk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var,
        yieldM, yieldO, hmk, c', e1, Env.lookup_set_self, s1, v]
      rw [he1]; simp [P0, restoreVars, Env.set, List.lookup, enumX, enumY]
    · right
      refine ⟨_, { s' with env := restoreVars s.env [enumX, enumY] s'.env }, ?_, .inl ⟨d, w, rfl, hQ _⟩⟩
      simp [blk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var,
        yieldM, yieldO, hmk, c', e1, Env.lookup_set_self, s1, v]
    · right
      refine ⟨.exc cl m rv, { s' with env := restoreVars P0 [enumX, enumY] s'.env }, ?_,
        .inr ⟨cl, m, rv, rfl, fun E => by simpa using hQ E⟩⟩
      simp [blk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var,
        yieldM, yieldO, hmk, c', e1, Env.lookup_set_self, s1, v]
  rcases each_slice_stops (mode := c.mode) (bound := c.fuel) (a := p) hn I Q'
      (fun i s hs => hs.2.1.arrGet hpW ha) hstep hfuel
      (show I 0 { env := P0, out := st.out, heap := st.heap, frames := st.frames } from ⟨hJe 0 st P0 hJ0, hst, rfl⟩) with
    ⟨s', e, hJ', hh', -⟩ | ⟨e, s', e2, hk⟩
  · refine ⟨.ok (.ref "Array" p), { s' with env := st.env }, ?_, .inl ⟨⟨_, rfl⟩, rfl, hh', hJe _ _ _ hJ'⟩⟩
    show (match catchRetO (blockSendO c'.mode blk c'.fuel _ _ _ _) with
      | (Except.ok v, st2) => _ | (Except.error e, st2) => _) = _
    rw [e]; rfl
  · rcases hk with ⟨d, w, rfl, hQ⟩ | ⟨cl, m, rv, rfl, hQ⟩
    · refine ⟨_, _, ?_, .inr ⟨_, rfl, hQ⟩⟩
      show (match catchRetO (blockSendO c'.mode blk c'.fuel _ _ _ _) with
          | (Except.ok v, st2) => _ | (Except.error e, st2) => _) = _
      rw [e2]; rfl
    · refine ⟨_, _, ?_, .inr ⟨_, rfl, by simpa using hQ s'.env⟩⟩
      show (match catchRetO (blockSendO c'.mode blk c'.fuel _ _ _ _) with
          | (Except.ok v, st2) => _ | (Except.error e, st2) => _) = _
      rw [e2]; rfl

/-- **配列の `each_slice(n)` の `with_index(o)` の Enumerator を `reverse_each { ... }` で回す（例外で抜けてよい形）**:
番地 `a` の Enumerator が番地 `b` の Enumerator の `with_index(o)` を覚え、`b` が番地 `p` の配列 `ys` の `each_slice(n)`（`0 < n`）を
覚えていれば、ヒープの長さが `L` の状態から呼んだ `a` の `reverse_each { ... }` は、`i` 回目に番地 `L + 1` 以上の組の配列
`[x, o + (S - 1 - i)]` を渡す（`S` は区切りの数 `sliceLen n' n`、`n'` は `ys` の長さ。`x` は番地 `L + 1` 以上の配列で、中身は
`sliceAt ys n (S - 1 - i)`）。ブロックは成功して進むか、`break` か例外で抜けてよい。ブロックが書き換えてよい番地 `W` は、
呼び出しより後ろで `L` より前にあること。`revChainS_slice_wi_reverse_each_stopsE` の、一番内側が配列の `each_slice` の場合。 -/
theorem arr_slice_wi_reverse_each_stopsE {W : Nat → Prop} {ms : Methods} {k a b p L n : Nat} {o : Int}
    {ys : List Value} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (hrev : NoDef ms "Enumerator#reverse_each&")
    (hW : ∀ j, W j → h.length ≤ j ∧ j < L) (hL : h.length ≤ L) (hwr : WiRecv h a b o)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" p)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_slice") (harg : Env.lookup fs enumrArg = .int n)
    (ha : arrGet h p = some ys) (hn : 0 < n)
    (hfuel : ys.length < c.fuel) (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807)
    (hfit : ∀ j : Nat, j ≤ sliceLen ys.length n → Fits c.mode (o + j)) :
    ChunkStopsE W (fun y s => table ms (k + 7) (blockName "Enumerator#reverse_each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => s.heap.length = L) h (sliceLen ys.length n)
      (revR (sliceLen ys.length n) (wiR (eachSliceRF ys n (L + 1)) o (L + 1))) := by
  have hpl := arrGet_lt ha
  have hbl := fieldsGet_lt hf
  have hSL : sliceLen ys.length n ≤ ys.length := sliceLen_le hn
  have hlt : ∀ {q}, q < h.length → ¬ (W q ∨ q = L) :=
    fun hq hw => hw.elim (fun hw => by have := (hW _ hw).1; omega) (fun h => by omega)
  refine wi_reverse_each_stopsELR (k := k + 2) (Pb := fun _ => True) hms hwi hrev hW hL hwr
    (fun H hu hH => ⟨trivial, ?_⟩) ?_ ?_ (by omega) (hmode.imp id (fun h => by omega)) hfit
  · have hin := arr_slice_enumr_chunkStopsE (W := fun j => W j ∨ j = L) (k := k + 2) (c := c) (hms _ (by decide)) (hlt hbl) (hlt hpl)
      (hu.fieldsGet (hlt hbl) hf) hrecv hmeth harg (hu.arrGet (hlt hpl) ha) hn (by omega)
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
