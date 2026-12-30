import SpinelSem.EnumrCallLemmas
import SpinelSem.WithIndexLemmas

/-!
# ブロックなしの `each_with_index` の Enumerator の `next`・`peek`

docs/decisions/2026-12-03-each-with-index-enumerator.md。組み込みの配列・Range の `xs.each_with_index`（ブロックなし）は、
Enumerable の本体（`enumrWrapM`）が `Enumerator.new(xs, :each_with_index, nil)` を作る。その Enumerator の `%each_pack` は
`xs.each_with_index { |x, i| yield [[x, i]] }` を呼ぶので、値を1つ渡すたびに組の配列 `[x, i]` を**新しく**ヒープの末尾に置き、
その番地を渡す。`with_index` と同じく、ヒープが伸びてよい形の `PackSeqR` で表す。

- `blockLoop_idx_stops`: 組み込みの `each_with_index` の繰り返し（`eachIdxO`）の途中で止まりうる不変条件（値の列を不変条件のもとで読む一般の形）
- `ewiR ys lo`: `i` 番目に渡す値は、番地 `lo` 以上の新しい配列 `[ys[i], i]`
- `arr_ewi_packSeqR`・`range_ewi_packSeqR`: 配列・Range の `each_with_index` の Enumerator は `PackSeqR`（深さ 0、値 `ewiR`）を満たす
- `arr_ewi_nextOkNil`: 配列の `each_with_index` の Enumerator の `%next_ok` は nil（`each_slice`・`each_cons` ではない）
- `arr_ewi_enum_src`・`range_ewi_enum_src`: Enumerator の状態から `next`・`peek` の一般の仕様（`enum_next_r` など）の前提が出る
- `arr_each_with_index_enumr`・`range_each_with_index_enumr`: ブロックなしの `xs.each_with_index` が Enumerator を作る
-/

namespace SpinelSem


/-! ## 組み込みの `each_with_index` の途中で止まりうる繰り返し -/

/-- 組み込みの `each_with_index` の繰り返し（`idxNext`・`idxPairPre`）で、`i` 回目の値が不変条件のもとで値の列 `ys` の `i` 番目なら、
ブロック（要素と添字の2つを受ける）が不変条件を進めるか、失敗 `e` で `Q e` を満たして終わる形の繰り返しの性質が出る。 -/
theorem blockLoop_idx_stops {blk : List Value → St → Outcome Value} {nxt : Nat → St → Option Value} {ys : List Value}
    (I : Nat → St → Prop) (Q : Error → St → Prop) (hnx : ∀ i s, I i s → nxt i s = ys[i]?)
    (hstep : ∀ i (hi : i < ys.length) s, I i s →
      (∃ v s', blk [ys[i], .int i] s = (.ok v, s') ∧ I (i + 1) s') ∨ (∃ e s', blk [ys[i], .int i] s = (.error e, s') ∧ Q e s')) :
    ∀ n i s, ys.length - i < n → i ≤ ys.length → I i s →
      (∃ ws s', blockLoop (postBlk blk (idxPairPre nxt) valPost) (idxNext nxt) i n s = (.ok ws, s') ∧ I ys.length s') ∨
      (∃ e s', blockLoop (postBlk blk (idxPairPre nxt) valPost) (idxNext nxt) i n s = (.error e, s') ∧ Q e s') := by
  intro n
  induction n with
  | zero => intro i s h; omega
  | succ n ih =>
    intro i s hn hi hI
    have hx := hnx i s hI
    by_cases hlt : i < ys.length
    · have hx' : nxt i s = some ys[i] := by rw [hx]; simp [hlt]
      rcases hstep i hlt s hI with ⟨v, s1, h1, hI1⟩ | ⟨e, s1, h1, hQ⟩
      · rcases ih (i + 1) s1 (by omega) (by omega) hI1 with ⟨ws, s2, h2, hI2⟩ | ⟨e, s2, h2, hQ⟩
        · exact .inl ⟨v :: ws, s2, by simp [blockLoop, idxNext, idxPairPre, postBlk, valPost, hx', h1, h2], hI2⟩
        · exact .inr ⟨e, s2, by simp [blockLoop, idxNext, idxPairPre, postBlk, valPost, hx', h1, h2], hQ⟩
      · exact .inr ⟨e, s1, by simp [blockLoop, idxNext, idxPairPre, postBlk, valPost, hx', h1], hQ⟩
    · have hi' : i = ys.length := by omega
      subst hi'
      have hx' : nxt ys.length s = none := by rw [hx]; simp
      exact .inl ⟨[], s, by simp [blockLoop, idxNext, hx'], hI⟩

/-! ## `each_with_index` の Enumerator の `%each_pack` -/

/-- `each_with_index` の Enumerator が `i` 番目に渡す値: ヒープの番地 `p`（`lo` 以上。回し直すたびに新しく置く）の配列 `[ys[i], i]`。 -/
def ewiR (ys : List Value) (lo : Nat) : Nat → Heap → Value → Prop :=
  fun i H v => ∃ p, v = .ref "Array" p ∧ lo ≤ p ∧ ∃ hi : i < ys.length, arrGet H p = some [ys[i], .int i]

theorem ewiR_mono (ys : List Value) (lo : Nat) : RMono (ewiR ys lo) := by
  intro i H t v ⟨p, hv, hp, hi, hg⟩
  exact ⟨p, hv, hp, hi, arrGet_append_list hg t⟩

/-- `%each_pack` が `each_with_index` に渡すブロック（組の配列 `[x, i]` を作って `yield` する）。 -/
def ewiBlk (ms : Methods) (k : Nat) (c : Ctx) (y : Blk) : List Value → St → Outcome Value := fun ws s =>
  (blockM [enumX, enumY] [enumX, enumY]
    (do let l ← denoteArgs (table ms (k + 1)) [Expr.arr [Expr.var enumX, Expr.var enumY]]; yieldM l)).run ws
    { mode := c.mode, fuel := c.fuel, blk := some y } s

theorem ewiBlk_pre {ms : Methods} {k : Nat} {c : Ctx} {y : Blk} {x : Value} {i : Nat} {s : St} {P : Env}
    (hes : s.env = P) (hmk : List.lookup blockMarker P = some (.bool true)) :
    ewiBlk ms k c y [x, .int i] s =
      excO (fun s1 => { s1 with env := restoreVars P [enumX, enumY] s1.env })
        (handleO (y [.ref "Array" s.heap.length]
            { s with env := (P.set enumX x).set enumY (.int i), heap := s.heap ++ [.arr [x, .int i]] })
          (fun v s1 => (.ok v, { s1 with env := restoreVars P [enumX, enumY] s1.env }))
          (fun v s1 => (.error (.brk v), { s1 with env := restoreVars P [enumX, enumY] s1.env }))) := by
  have hb1 : List.lookup blockMarker ((P.set enumX x).set enumY (Value.int i)) = some (.bool true) := by
    simp [lookup_set_ite, blockMarker, enumX, enumY]; simpa [blockMarker] using hmk
  have hx1 : ((P.set enumX x).set enumY (Value.int i)).lookup enumX = x := by
    rw [Env.lookup_set_of_ne _ _ (by decide), Env.lookup_set_self]
  simp [ewiBlk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var, arrLit,
    allocO, yieldM, yieldO, hb1, hx1, Env.lookup_set_self]

/-- `ewiBlk` の1回（ブロックが正常に戻る形）: 新しい配列 `[x, i]` をヒープの末尾に置いて、その番地をブロック `y` に渡す。 -/
theorem ewiBlk_ok {ms : Methods} {k : Nat} {c : Ctx} {y : Blk} {x v : Value} {i : Nat} {s s1 : St} {P : Env}
    (hes : s.env = P) (hmk : List.lookup blockMarker P = some (.bool true))
    (hy : y [.ref "Array" s.heap.length]
      { s with env := (P.set enumX x).set enumY (.int i), heap := s.heap ++ [.arr [x, .int i]] } = (.ok v, s1)) :
    ewiBlk ms k c y [x, .int i] s = (.ok v, { s1 with env := restoreVars P [enumX, enumY] s1.env }) := by
  rw [ewiBlk_pre hes hmk, hy]; rfl

/-- `ewiBlk` の1回（ブロックが `break` で外へ抜ける形）。 -/
theorem ewiBlk_brkOut {ms : Methods} {k : Nat} {c : Ctx} {y : Blk} {x : Value} {i d : Nat} {w : Value} {s s1 : St} {P : Env}
    (hes : s.env = P) (hmk : List.lookup blockMarker P = some (.bool true))
    (hy : y [.ref "Array" s.heap.length]
      { s with env := (P.set enumX x).set enumY (.int i), heap := s.heap ++ [.arr [x, .int i]] } = (.error (.brkOut d w), s1)) :
    ewiBlk ms k c y [x, .int i] s = (.error (.brkOut d w), { s1 with env := restoreVars P [enumX, enumY] s1.env }) := by
  rw [ewiBlk_pre hes hmk, hy]; rfl

/-- **配列の `each_with_index` の Enumerator の `%each_pack`**: 配列 `ys`（番地 `b`）の `i` 番目の要素と添字の組を、そのたびに
ヒープの末尾に置いた新しい配列 `[ys[i], i]` にして順に渡す（ヒープが伸びてよい形の `PackSeqR`、深さ 0）。 -/
theorem arr_ewi_packSeqR {ms : Methods} {a b : Nat} {fs : List (String × Value)} {ys : List Value} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_with_index") (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel) :
    PackSeqR ms c h a 0 ys.length (ewiR ys h.length) := by
  intro k y st J Q hh hJ hJh h0 hy
  subst hh
  simp only [Nat.add_zero]
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#%each_pack&" (by decide)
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
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf, hmeth]
  have hcs : caseSelect c.mode (Value.sym "each_with_index") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 9 := by
    cases c.mode <;> rfl
  simp only [hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE true)) _ 9 (by decide)]
  rw [show (enumrKinds.map (enumrCallE true))[9]'_ = enumrCallE true ("each_with_index", false, true) from rfl,
    denote_enumrCallE_each_with_index _ rfl hf hrecv rfl]
  simp [denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, denoteArgs_nil, List.lookup]
  rw [sendBlock_array]
  let P0 : Env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  have hblk : (fun ws s =>
      (blockM [enumX, enumY] [enumX, enumY] (do
        let l ← denoteArgs (table ms (k + 1)) [Expr.arr [Expr.var enumX, Expr.var enumY]]; yieldM l)).run ws
        { mode := c.mode, fuel := c.fuel, blk := some y } s) = ewiBlk ms k c y := rfl
  simp only [hblk]
  let I : Nat → St → Prop := fun i s => J i s ∧ (∃ t, s.heap = st.heap ++ t) ∧ s.env = P0
  let Q' : Error → St → Prop := fun e s => ∃ d w, e = .brkOut d w ∧ Q e s
  have hmk : List.lookup blockMarker P0 = some (.bool true) := rfl
  have hnx : ∀ i s, I i s → arrNext b i s = ys[i]? := by
    intro i s ⟨_, ⟨t, ht⟩, _⟩
    simp [arrNext, ht, arrGet_append_list ha t]
  have hstep : ∀ i (hi : i < ys.length) s, I i s →
      (∃ v s', ewiBlk ms k c y [ys[i], .int i] s = (.ok v, s') ∧ I (i + 1) s') ∨
      (∃ e s', ewiBlk ms k c y [ys[i], .int i] s = (.error e, s') ∧ Q' e s') := by
    intro i hi s ⟨hJs, ⟨t, ht⟩, hes⟩
    let Sy : St := { s with env := (P0.set enumX ys[i]).set enumY (.int i), heap := s.heap ++ [.arr [ys[i], .int i]] }
    have hJy : J i Sy := hJ i _ _ (hJh i s _ hJs)
    have hRy : ewiR ys st.heap.length i Sy.heap (.ref "Array" s.heap.length) :=
      ⟨s.heap.length, rfl, by simp [ht], hi, by simp [Sy, arrGet]⟩
    rcases hy i hi Sy _ hJy ⟨t ++ [.arr [ys[i], .int i]], by simp [Sy, ht]⟩ hRy with
      ⟨v, s1, hy1, he1, ⟨t2, hh1⟩, hJ1⟩ | ⟨d, w, s1, hy1, -, hQ⟩
    · left
      refine ⟨v, _, ewiBlk_ok hes hmk hy1, hJ _ _ _ hJ1, ⟨t ++ [.arr [ys[i], .int i]] ++ t2, by simp [hh1, Sy, ht]⟩, ?_⟩
      show restoreVars P0 [enumX, enumY] s1.env = P0
      rw [he1]; simp [P0, Sy, restoreVars, Env.set, List.lookup, enumX, enumY]
    · right
      exact ⟨_, _, ewiBlk_brkOut hes hmk hy1, d, w, rfl, hQ _⟩
  rcases blockLoop_idx_stops I Q' hnx hstep c.fuel 0 { env := P0, out := st.out, heap := st.heap, frames := st.frames }
      (by omega) (by omega) (show I 0 _ from ⟨hJ 0 st P0 h0, ⟨[], by simp⟩, rfl⟩) with
    ⟨ws, s', h, hJ', hh', -⟩ | ⟨e, s', h, d, w, rfl, hQ⟩
  · refine ⟨.ok (.ref "Array" b), { s' with env := st.env }, ?_, .inl ⟨⟨_, rfl⟩, rfl, hh', ?_⟩⟩
    · simp only [P0] at h; simp only [blockSendO, eachIdxO, h]; rfl
    · exact hJ _ _ _ hJ'
  · refine ⟨_, _, ?_, .inr ⟨_, rfl, hQ⟩⟩
    simp only [P0] at h; simp only [blockSendO, eachIdxO, h]; rfl

/-- **Range の `each_with_index` の Enumerator の `%each_pack`**: Range の要素 `lo + i` と添字の組を、新しい配列にして順に渡す。 -/
theorem range_ewi_packSeqR {ms : Methods} {a : Nat} {lo up : Int} {x : Bool} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .range lo up x)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_with_index") (hfuel : rangeLen lo up x < c.fuel) :
    PackSeqR ms c h a 0 (rangeVals lo up x).length (ewiR (rangeVals lo up x) h.length) := by
  generalize hys : rangeVals lo up x = ys
  have hfuel' : ys.length < c.fuel := by rw [← hys]; simpa using hfuel
  intro k y st J Q hh hJ hJh h0 hy
  subst hh
  simp only [Nat.add_zero]
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#%each_pack&" (by decide)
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
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf, hmeth]
  have hcs : caseSelect c.mode (Value.sym "each_with_index") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 9 := by
    cases c.mode <;> rfl
  simp only [hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE true)) _ 9 (by decide)]
  rw [show (enumrKinds.map (enumrCallE true))[9]'_ = enumrCallE true ("each_with_index", false, true) from rfl,
    denote_enumrCallE_each_with_index _ rfl hf hrecv rfl]
  simp [denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, denoteArgs_nil, List.lookup]
  rw [sendBlock_range]
  let P0 : Env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  have hblk : (fun ws s =>
      (blockM [enumX, enumY] [enumX, enumY] (do
        let l ← denoteArgs (table ms (k + 1)) [Expr.arr [Expr.var enumX, Expr.var enumY]]; yieldM l)).run ws
        { mode := c.mode, fuel := c.fuel, blk := some y } s) = ewiBlk ms k c y := rfl
  simp only [hblk]
  let I : Nat → St → Prop := fun i s => J i s ∧ (∃ t, s.heap = st.heap ++ t) ∧ s.env = P0
  let Q' : Error → St → Prop := fun e s => ∃ d w, e = .brkOut d w ∧ Q e s
  have hmk : List.lookup blockMarker P0 = some (.bool true) := rfl
  have hnx : ∀ i s, I i s → rangeNext lo up x i s = ys[i]? := fun i s _ => by rw [← hys]; exact rangeNext_eq lo up x i s
  have hstep : ∀ i (hi : i < ys.length) s, I i s →
      (∃ v s', ewiBlk ms k c y [ys[i], .int i] s = (.ok v, s') ∧ I (i + 1) s') ∨
      (∃ e s', ewiBlk ms k c y [ys[i], .int i] s = (.error e, s') ∧ Q' e s') := by
    intro i hi s ⟨hJs, ⟨t, ht⟩, hes⟩
    let Sy : St := { s with env := (P0.set enumX ys[i]).set enumY (.int i), heap := s.heap ++ [.arr [ys[i], .int i]] }
    have hJy : J i Sy := hJ i _ _ (hJh i s _ hJs)
    have hRy : ewiR ys st.heap.length i Sy.heap (.ref "Array" s.heap.length) :=
      ⟨s.heap.length, rfl, by simp [ht], hi, by simp [Sy, arrGet]⟩
    rcases hy i hi Sy _ hJy ⟨t ++ [.arr [ys[i], .int i]], by simp [Sy, ht]⟩ hRy with
      ⟨v, s1, hy1, he1, ⟨t2, hh1⟩, hJ1⟩ | ⟨d, w, s1, hy1, -, hQ⟩
    · left
      refine ⟨v, _, ewiBlk_ok hes hmk hy1, hJ _ _ _ hJ1, ⟨t ++ [.arr [ys[i], .int i]] ++ t2, by simp [hh1, Sy, ht]⟩, ?_⟩
      show restoreVars P0 [enumX, enumY] s1.env = P0
      rw [he1]; simp [P0, Sy, restoreVars, Env.set, List.lookup, enumX, enumY]
    · right
      exact ⟨_, _, ewiBlk_brkOut hes hmk hy1, d, w, rfl, hQ _⟩
  rcases blockLoop_idx_stops I Q' hnx hstep c.fuel 0 { env := P0, out := st.out, heap := st.heap, frames := st.frames }
      (by omega) (by omega) (show I 0 _ from ⟨hJ 0 st P0 h0, ⟨[], by simp⟩, rfl⟩) with
    ⟨ws, s', h, hJ', hh', -⟩ | ⟨e, s', h, d, w, rfl, hQ⟩
  · refine ⟨.ok (.range lo up x), { s' with env := st.env }, ?_, .inl ⟨⟨_, rfl⟩, rfl, hh', ?_⟩⟩
    · simp only [P0] at h; simp only [blockSendO, eachIdxO, h]; rfl
    · exact hJ _ _ _ hJ'
  · refine ⟨_, _, ?_, .inr ⟨_, rfl, hQ⟩⟩
    simp only [P0] at h; simp only [blockSendO, eachIdxO, h]; rfl

/-! ## `%next_ok` と、`next`・`peek` の前提 -/

/-- 配列の `each_with_index` の Enumerator の `%next_ok` は nil を返し、状態を変えない（`each_slice`・`each_cons` ではない）。 -/
theorem arr_ewi_nextOk {ms : Methods} {k a b : Nat} {fs : List (String × Value)} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hf : fieldsGet st.heap a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_with_index") :
    table ms (k + 1) "Enumerator#%next_ok" [.ref "Enumerator" a] c st = (.ok .nil, st) := by
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#%next_ok" (by decide)
  rw [table_succ]
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_nextOk, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : enumrNextOkE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [enumrNextOkE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, hmeth, List.lookup, isAM, isAVH,
    caseM, caseO, caseSelect, denoteList, pickM]
  have r1 : ("Enumerator" ∈ reservedClassNames) = True := by simp; decide
  have r2 : ("Hash" ∈ reservedClassNames) = True := by simp; decide
  have r3 : ("Array" ∈ reservedClassNames) = True := by simp; decide
  have i1 : isAV (Value.ref "Array" b) "Enumerator" = false := by rfl
  have i2 : isAV (Value.ref "Array" b) "Hash" = false := by rfl
  have i3 : isAV (Value.ref "Array" b) "Array" = true := by rfl
  have pm : patsMatch c.mode (Value.sym "each_with_index") [CasePat.sym "each_slice", CasePat.sym "each_cons"] = .ok false := by
    cases c.mode <;> rfl
  have pm2 : patsMatch c.mode (Value.sym "each_with_index") (enumrChangeNames.map CasePat.sym) = .ok false := by
    cases c.mode <;> rfl
  simp [r1, r2, r3, i1, i2, i3, pm2, Except.map, pickM, catchRetO, rubym]

theorem arr_ewi_nextOkNil {ms : Methods} {a b : Nat} {fs : List (String × Value)} {h : Heap}
    (hms : EnumrFree ms) (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_with_index") : NextOkNil ms h a := by
  refine ⟨PlainRoot.base hf hrecv (by simp) (fun c b hc => ⟨by simp_all, _, hmeth, by decide, by decide⟩), ?_⟩
  intro k c st hh
  subst hh
  exact arr_ewi_nextOk hms hf hrecv hmeth

/-- **配列の `each_with_index` の Enumerator の状態から、`next`・`peek` の一般の仕様（`enum_next_r` など）の前提が出る。** -/
theorem arr_ewi_enum_src {ms : Methods} {a b : Nat} {g : Value} {ys : List Value} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hO : EnumObj h a (.ref "Array" b) (.sym "each_with_index") g) (ha : arrGet h b = some ys)
    (hfuel : ys.length < c.fuel) : PackSeqR ms c h a 0 ys.length (ewiR ys h.length) ∧ NextOkNilD ms h a 0 := by
  obtain ⟨fs, hf, hrecv, hmeth, -⟩ := hO
  exact ⟨arr_ewi_packSeqR hms hf hrecv hmeth ha hfuel, nextOkNilD_of (arr_ewi_nextOkNil hms hf hrecv hmeth)⟩

/-- **Range の `each_with_index` の Enumerator の状態から、`next`・`peek` の一般の仕様の前提が出る。** -/
theorem range_ewi_enum_src {ms : Methods} {a : Nat} {lo up : Int} {x : Bool} {g : Value} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hO : EnumObj h a (.range lo up x) (.sym "each_with_index") g) (hfuel : rangeLen lo up x < c.fuel) :
    PackSeqR ms c h a 0 (rangeVals lo up x).length (ewiR (rangeVals lo up x) h.length) ∧ NextOkNilD ms h a 0 := by
  obtain ⟨fs, hf, hrecv, hmeth, -⟩ := hO
  exact ⟨range_ewi_packSeqR hms hf hrecv hmeth hfuel, nextOkNilD_of (range_nextOkNil hms hf hrecv)⟩

/-! ## ブロックなしの `each_with_index` が Enumerator を作る -/

theorem builtinEnumTarget_arrEwi :
    builtinEnumTarget? "Array#each_with_index" = some (enumMethod "Array" "each_with_index" [] []
      (.ite .blockGiven (.seq (.assign enumI (.int 0)) (.seq (enumEachE (.seq (.yield [.var enumX, .var enumI])
        (.assign enumI (.binop .add (.var enumI) (.int 1))))) .self)) (enumrNewE "each_with_index" .nil)), false) := by
  kernel_rfl

/-- **`xs.each_with_index`（ブロックなし）は、ヒープの末尾に、配列の `each_with_index` を覚えた Enumerator を作る（位置 0）。** -/
theorem arr_each_with_index_enumr {ms : Methods} {k b : Nat} {c : Ctx} {st : St} (hms : EnumrFree ms)
    (hr : NoDef ms "Array#each_with_index") :
    ∃ fs, dispatch (table ms (k + 2)) (.ref "Array" b) "each_with_index" [] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      EnumSt (st.heap ++ [.fields fs]) st.heap.length (.ref "Array" b) (.sym "each_with_index") .nil 0 none := by
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h4, h5, h6⟩ := hms "Enumerator#initialize" (by decide)
  simp [dispatch, dispatchO]
  rw [table_succ]
  simp [invokeO, methodKey, h1, h2, h3, procCallName, builtinEnumTarget_arrEwi, invokeBuiltinO, invokeDefO,
    enumMethod, enumrNewE]
  have hpr : (Expr.blockGiven.ite
                ((Expr.assign enumI (Expr.int 0)).seq
                  ((enumEachE
                        ((Expr.yield [Expr.var enumX, Expr.var enumI]).seq
                          (Expr.assign enumI (Expr.binop BinOp.add (Expr.var enumI) (Expr.int 1))))).seq
                    Expr.self))
                (Expr.new "Enumerator" [Expr.self, Expr.sym "each_with_index", Expr.nil])).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [denote, rubym, blockGivenM, blockMarker, selfVal, evalSelf, liftE, List.lookup, selfKey, denoteArgs_cons,
    denoteArgs_nil, newObj, ctorName, methodKey, symLit]
  simp only [table_succ]
  simp [invokeO, h4, h5, h6, procCallName, builtinEnumTarget_enumrInit, invokeBuiltinO, invokeDefO, enumrInitM]
  have hpr2 : ((Expr.assign ctorKey ((Expr.var ctorKey).send "%alloc" [])).seq
                    ((Expr.ivarSet enumrRecv (Expr.var cmpA)).seq
                      ((Expr.ivarSet enumrMeth (Expr.var cmpB)).seq
                        ((Expr.ivarSet enumrArg (Expr.var enumE3)).seq (Expr.var ctorKey))))).hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [denote, rubym, dispatch, dispatchO, allocName, allocO, ivarSet, ivarSetO, curRef, List.lookup, ctorKey, cmpA, cmpB,
    enumE3, Env.set, List.filter, fieldsGet, St.setHeap, denoteArgs_nil, enumrArg, enumrMeth, enumrRecv, Env.lookup]
  refine ⟨_, fieldsGet_append_self _ _, ?_, ?_, ?_, .inr ⟨rfl, ?_⟩, ?_, ?_⟩ <;>
    simp [Env.lookup, List.lookup, enumrRecv, enumrMeth, enumrArg, enumrPos, enumrDone, enumrHasPeek, Value.truthy]

theorem builtinEnumTarget_rangeEwi :
    builtinEnumTarget? "Range#each_with_index" = some (enumMethod "Range" "each_with_index" [] []
      (.ite .blockGiven (.seq (.assign enumI (.int 0)) (.seq (enumEachE (.seq (.yield [.var enumX, .var enumI])
        (.assign enumI (.binop .add (.var enumI) (.int 1))))) .self)) (enumrNewE "each_with_index" .nil)), false) := by
  kernel_rfl

/-- **`(lo..up).each_with_index`（ブロックなし）は、ヒープの末尾に、Range の `each_with_index` を覚えた Enumerator を作る（位置 0）。** -/
theorem range_each_with_index_enumr {ms : Methods} {k : Nat} {lo up : Int} {x : Bool} {c : Ctx} {st : St} (hms : EnumrFree ms)
    (hr : NoDef ms "Range#each_with_index") :
    ∃ fs, dispatch (table ms (k + 2)) (.range lo up x) "each_with_index" [] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      EnumSt (st.heap ++ [.fields fs]) st.heap.length (.range lo up x) (.sym "each_with_index") .nil 0 none := by
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h4, h5, h6⟩ := hms "Enumerator#initialize" (by decide)
  have hfb : enumFallback "Range" "each_with_index" false = true := by decide
  simp [dispatch, dispatchO, hfb]
  rw [table_succ]
  simp [invokeO, methodKey, h1, h2, h3, procCallName, builtinEnumTarget_rangeEwi, invokeBuiltinO, invokeDefO,
    enumMethod, enumrNewE]
  have hpr : (Expr.blockGiven.ite
                ((Expr.assign enumI (Expr.int 0)).seq
                  ((enumEachE
                        ((Expr.yield [Expr.var enumX, Expr.var enumI]).seq
                          (Expr.assign enumI (Expr.binop BinOp.add (Expr.var enumI) (Expr.int 1))))).seq
                    Expr.self))
                (Expr.new "Enumerator" [Expr.self, Expr.sym "each_with_index", Expr.nil])).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [denote, rubym, blockGivenM, blockMarker, selfVal, evalSelf, liftE, List.lookup, selfKey, denoteArgs_cons,
    denoteArgs_nil, newObj, ctorName, methodKey, symLit]
  simp only [table_succ]
  simp [invokeO, h4, h5, h6, procCallName, builtinEnumTarget_enumrInit, invokeBuiltinO, invokeDefO, enumrInitM]
  have hpr2 : ((Expr.assign ctorKey ((Expr.var ctorKey).send "%alloc" [])).seq
                    ((Expr.ivarSet enumrRecv (Expr.var cmpA)).seq
                      ((Expr.ivarSet enumrMeth (Expr.var cmpB)).seq
                        ((Expr.ivarSet enumrArg (Expr.var enumE3)).seq (Expr.var ctorKey))))).hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [denote, rubym, dispatch, dispatchO, allocName, allocO, ivarSet, ivarSetO, curRef, List.lookup, ctorKey, cmpA, cmpB,
    enumE3, Env.set, List.filter, fieldsGet, St.setHeap, denoteArgs_nil, enumrArg, enumrMeth, enumrRecv, Env.lookup]
  refine ⟨_, fieldsGet_append_self _ _, ?_, ?_, ?_, .inr ⟨rfl, ?_⟩, ?_, ?_⟩ <;>
    simp [Env.lookup, List.lookup, enumrRecv, enumrMeth, enumrArg, enumrPos, enumrDone, enumrHasPeek, Value.truthy]

end SpinelSem
