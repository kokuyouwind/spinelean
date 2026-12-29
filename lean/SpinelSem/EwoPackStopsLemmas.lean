import SpinelSem.EnumrCallLemmas
import SpinelSem.EwiEnumLemmas
import SpinelSem.YieldProtocol

/-!
# 配列・Range の `each_with_object` の Enumerator の `%each_pack`（例外で抜けてよい形）

docs/decisions/2026-12-08-ewo-pack-stops.md。ブロックなしの `xs.each_with_object(memo)` が作る Enumerator の `%each_pack` は、
受け手の `each_with_object(memo)` に、要素と memo を組の配列 `[x, memo]` にまとめて `yield` するブロックを渡す。
`each_with_index` の Enumerator（`ewi_pack_stopsE`）の写しで、添字の代わりにいつも同じ memo を渡す。
`map`・`count`・`any?`・`uniq` などの値を2つ渡す Enumerator の一般の仕様（`enumr_map_stopsE_two`・`enumr_count_two`・
`enumr_pred_two`・`enumr_uniq_two`）にそのまま渡せる。

- `ewoR`: `i` 番目に渡す値は、番地 `lo` 以上の新しい組の配列 `[ys[i], g]`
- `blockLoop_seq_stopsI`: 値の列を読む繰り返しで、`i` 回目の値が不変条件のもとで `ys[i]` なら途中で止まりうる繰り返しの性質が出る
  （`blockLoop_seq_stops` の、読む値が不変条件に頼ってよい形）
- `ewo_pack_stopsE`: **`each_with_object` の Enumerator の `%each_pack` の一般の仕様**（書き換えてよい番地と例外を許した形）
- `arr_ewo_pack_stopsE`・`range_ewo_pack_stopsE`: 受け手が配列・Range の場合
-/

namespace SpinelSem

/-- `each_with_object(g)` の Enumerator の `%each_pack` が `i` 番目に渡す値: 番地 `lo` 以上の組の配列 `[ys[i], g]`。 -/
def ewoR (ys : List Value) (g : Value) (lo : Nat) : Nat → Heap → Value → Prop :=
  fun i H v => ∃ p, v = .ref "Array" p ∧ lo ≤ p ∧ ∃ hi : i < ys.length, arrGet H p = some [ys[i], g]

theorem ewoR_mono (ys : List Value) (g : Value) (lo : Nat) : RMono (ewoR ys g lo) := by
  intro i H t v ⟨p, hv, hp, hi, hg⟩
  exact ⟨p, hv, hp, hi, arrGet_append_list hg t⟩

/-- 繰り返しの `i` 回目の値が、不変条件のもとで値の列 `ys` の `i` 番目なら、途中で止まりうる繰り返しの不変条件が使える
（`blockLoop_seq_stops` の、`nxt` がヒープを読んでよい形）。 -/
theorem blockLoop_seq_stopsI {blk : List Value → St → Outcome Value} {nxt : Nat → St → Option Value} {ys : List Value}
    (I : Nat → St → Prop) (Q : Error → St → Prop) (hnx : ∀ i s, I i s → nxt i s = ys[i]?)
    (hstep : ∀ i (hi : i < ys.length) s, I i s →
      (∃ v s', blk [ys[i]] s = (.ok v, s') ∧ I (i + 1) s') ∨ (∃ e s', blk [ys[i]] s = (.error e, s') ∧ Q e s')) :
    ∀ n i s, ys.length - i < n → i ≤ ys.length → I i s →
      (∃ ws s', blockLoop blk nxt i n s = (.ok ws, s') ∧ I ys.length s') ∨
      (∃ e s', blockLoop blk nxt i n s = (.error e, s') ∧ Q e s') := by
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
        · exact .inl ⟨v :: ws, s2, by simp [blockLoop, hx', h1, h2], hI2⟩
        · exact .inr ⟨e, s2, by simp [blockLoop, hx', h1, h2], hQ⟩
      · exact .inr ⟨e, s1, by simp [blockLoop, hx', h1], hQ⟩
    · have hi' : i = ys.length := by omega
      subst hi'
      have hx' : nxt ys.length s = none := by rw [hx]; simp
      exact .inl ⟨[], s, by simp [blockLoop, hx'], hI⟩

/-- `ewiBlk`（値を2つ受けて組の配列にまとめて `yield` するブロック）の1回。2つ目の値は何でもよい。 -/
theorem ewiBlk_pre2 {ms : Methods} {k : Nat} {c : Ctx} {y : Blk} {x w : Value} {s : St} {P : Env}
    (hes : s.env = P) (hmk : List.lookup blockMarker P = some (.bool true)) :
    ewiBlk ms k c y [x, w] s =
      excO (fun s1 => { s1 with env := restoreVars P [enumX, enumY] s1.env })
        (handleO (y [.ref "Array" s.heap.length]
            { s with env := (P.set enumX x).set enumY w, heap := s.heap ++ [.arr [x, w]] })
          (fun v s1 => (.ok v, { s1 with env := restoreVars P [enumX, enumY] s1.env }))
          (fun v s1 => (.error (.brk v), { s1 with env := restoreVars P [enumX, enumY] s1.env }))) := by
  have hb1 : List.lookup blockMarker ((P.set enumX x).set enumY w) = some (.bool true) := by
    simp [lookup_set_ite, blockMarker, enumX, enumY]; simpa [blockMarker] using hmk
  have hx1 : ((P.set enumX x).set enumY w).lookup enumX = x := by
    rw [Env.lookup_set_of_ne _ _ (by decide), Env.lookup_set_self]
  simp [ewiBlk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var, arrLit,
    allocO, yieldM, yieldO, hb1, hx1, Env.lookup_set_self]

/-- **`each_with_object` の Enumerator の `%each_pack` の一般の仕様（書き換えてよい番地と例外を許した形）**: 番地 `a` の
Enumerator が受け手 `rv` の `each_with_object(g)` を覚えていて（ブロックは `a` を書き換えない）、`rv` のブロックつきの
`each_with_object(g)` が繰り返しの `i` 回目に（`W` の外のヒープから）値の列 `ys` の `i` 番目を読むなら、ヒープの長さが `lo` 以上の
状態から呼んだ `%each_pack` は、`i` 番目に新しい組の配列 `[ys[i], g]`（番地 `lo` 以上）を渡す。ブロックは成功して進むか、`break` か
例外で抜けてよい。memo `g` が番地なら、その中身はブロックが書き換えてよい（`W` に入れてよい）。 -/
theorem ewo_pack_stopsE {W : Nat → Prop} {ms : Methods} {k a lo : Nat} {rv g : Value} {ys : List Value} {c : Ctx} {h : Heap}
    {nxt : Nat → St → Option Value}
    (hms : EnumrFree ms) (haW : ¬ W a) (hO : EnumObj h a rv (.sym "each_with_object") g)
    (hsb : ∀ (call : Callee) (blk : Block) (c' : Ctx) (s : St), sendBlock call rv "each_with_object" [g] blk c' s =
      blockSendO c'.mode (fun ws s => blk.run ws c' s) c'.fuel rv "each_with_object" [g] s)
    (hloop : ∀ (blk : List Value → St → Outcome Value) (s : St),
      blockSendO c.mode blk c.fuel rv "each_with_object" [g] s =
        catchBrkO (blockLoop (memoBlk blk g) nxt 0 c.fuel s) (fun _ st' => (.ok g, st')))
    (hnx : ∀ i s, HeapUpd W h s.heap → nxt i s = ys[i]?) (hfuel : ys.length < c.fuel) :
    ChunkStopsE W (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => lo ≤ s.heap.length) h ys.length (ewoR ys g lo) := by
  intro y st J Q hlo hst hJ hJh h0 hy
  obtain ⟨fs, hf, hrecv, hmeth, harg⟩ := hO
  have hf' := hst.fieldsGet haW hf
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#%each_pack&" (by decide)
  show ∃ r s', table ms ((k + 1) + 1) _ _ _ st = (r, s') ∧ _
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
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf', hmeth]
  have hcs : caseSelect c.mode (Value.sym "each_with_object") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 12 := by
    cases c.mode <;> rfl
  simp only [hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE true)) _ 12 (by decide)]
  rw [show (enumrKinds.map (enumrCallE true))[12]'_ = enumrCallE true ("each_with_object", true, true) from rfl,
    denote_enumrCallE_each_with_object _ rfl hf' hrecv (builtinRecv_of_sendBlock (by simp) hsb)]
  simp [denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf', hrecv, harg, denoteArgs_cons,
    denoteArgs_nil, List.lookup]
  rw [hsb]
  let P0 : Env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  have hblk : (fun ws s =>
      (blockM [enumX, enumY] [enumX, enumY] (do
        let l ← denoteArgs (table ms (k + 1)) [Expr.arr [Expr.var enumX, Expr.var enumY]]; yieldM l)).run ws
        { mode := c.mode, fuel := c.fuel, blk := some y } s) = ewiBlk ms k c y := rfl
  simp only [hblk, hloop]
  let I : Nat → St → Prop := fun i s => J i s ∧ HeapUpd W h s.heap ∧ lo ≤ s.heap.length ∧ s.env = P0
  let Q' : Error → St → Prop := fun e s =>
    (∃ d w, e = .brkOut d w ∧ ∀ E : Env, Q e { s with env := E }) ∨
    (∃ cl m rv, e = .exc cl m rv ∧ ∀ E : Env, Q e { s with env := E })
  have hmk : List.lookup blockMarker P0 = some (.bool true) := rfl
  have hnx' : ∀ i s, I i s → nxt i s = ys[i]? := fun i s ⟨_, hu, _⟩ => hnx i s hu
  have hstep : ∀ i (hi : i < ys.length) s, I i s →
      (∃ v s', memoBlk (ewiBlk ms k c y) g [ys[i]] s = (.ok v, s') ∧ I (i + 1) s') ∨
      (∃ e s', memoBlk (ewiBlk ms k c y) g [ys[i]] s = (.error e, s') ∧ Q' e s') := by
    intro i hi s ⟨hJs, hu, hl, hes⟩
    show (∃ v s', ewiBlk ms k c y [ys[i], g] s = (.ok v, s') ∧ _) ∨ (∃ e s', ewiBlk ms k c y [ys[i], g] s = (.error e, s') ∧ _)
    rw [ewiBlk_pre2 hes hmk]
    let Sy : St := { s with env := (P0.set enumX ys[i]).set enumY g, heap := s.heap ++ [.arr [ys[i], g]] }
    have hJy : J i Sy := hJ i _ _ (hJh i s _ hJs)
    have huy : HeapUpd W h Sy.heap := hu.trans (HeapUpd.append _ _ _)
    have hRy : ewoR ys g lo i Sy.heap (.ref "Array" s.heap.length) :=
      ⟨s.heap.length, rfl, hl, hi, by simp [Sy, arrGet]⟩
    rcases hy i hi Sy _ hJy huy hRy with
      ⟨v, s1, hy1, he1, hu1, hJ1⟩ | ⟨d, w, s1, hy1, -, hQ⟩ | ⟨cl, m, rv, s1, hy1, hQ⟩
    · left
      refine ⟨v, { s1 with env := restoreVars P0 [enumX, enumY] s1.env }, by rw [hy1]; rfl, hJ _ _ _ hJ1, huy.trans hu1,
        Nat.le_trans hl (Nat.le_trans (by simp [Sy]) hu1.1), ?_⟩
      show restoreVars P0 [enumX, enumY] s1.env = P0
      rw [he1]; simp [P0, Sy, restoreVars, Env.set, List.lookup, enumX, enumY]
    · right
      exact ⟨_, { s1 with env := restoreVars P0 [enumX, enumY] s1.env }, by rw [hy1]; rfl, .inl ⟨d, w, rfl, fun E => by simpa using hQ E⟩⟩
    · right
      exact ⟨_, { s1 with env := restoreVars P0 [enumX, enumY] s1.env }, by rw [hy1]; rfl, .inr ⟨cl, m, rv, rfl, fun E => by simpa using hQ E⟩⟩
  rcases blockLoop_seq_stopsI I Q' hnx' hstep c.fuel 0 { env := P0, out := st.out, heap := st.heap, frames := st.frames }
      (by omega) (by omega) (show I 0 _ from ⟨hJ 0 st P0 h0, hst, hlo, rfl⟩) with
    ⟨ws, s', hl, hJ', hu', -⟩ | ⟨e, s', hl, hQ'⟩
  · refine ⟨.ok g, { s' with env := st.env }, ?_, .inl ⟨⟨_, rfl⟩, rfl, hu', hJ _ _ _ hJ'⟩⟩
    simp only [P0] at hl; simp only [hl]; rfl
  · rcases hQ' with ⟨d, w, rfl, hQ⟩ | ⟨cl, m, rv, rfl, hQ⟩
    · refine ⟨_, s', ?_, .inr ⟨_, rfl, by simpa using hQ s'.env⟩⟩
      simp only [P0] at hl; simp only [hl]; rfl
    · refine ⟨_, s', ?_, .inr ⟨_, rfl, by simpa using hQ s'.env⟩⟩
      simp only [P0] at hl; simp only [hl]; rfl

/-- **配列の `each_with_object` の Enumerator の `%each_pack`（例外で抜けてよい形）**: 番地 `a` の Enumerator が番地 `b` の配列 `ys`
の `each_with_object(g)` を覚えていれば、ヒープの長さが `lo` 以上の状態から呼んだ `%each_pack` は、`i` 番目に新しい組の配列
`[ys[i], g]`（番地 `lo` 以上）を渡す。ブロックは成功して進むか、`break` か例外で抜けてよい。書き換えてよい番地 `W` に `a` と `b` は
入らない。 -/
theorem arr_ewo_pack_stopsE {W : Nat → Prop} {ms : Methods} {k a b lo : Nat} {g : Value} {ys : List Value} {c : Ctx}
    {h : Heap} (hms : EnumrFree ms) (haW : ¬ W a) (hbW : ¬ W b)
    (hO : EnumObj h a (.ref "Array" b) (.sym "each_with_object") g) (hb : arrGet h b = some ys)
    (hfuel : ys.length < c.fuel) :
    ChunkStopsE W (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => lo ≤ s.heap.length) h ys.length (ewoR ys g lo) :=
  ewo_pack_stopsE (nxt := arrNext b) hms haW hO
    (fun call blk c' s => sendBlock_array call b _ [g] blk c' s) (fun _ _ => rfl)
    (fun i s hu => by simp [arrNext, hu.arrGet hbW hb]) hfuel

/-- **Range の `each_with_object` の Enumerator の `%each_pack`（例外で抜けてよい形）**: 番地 `a` の Enumerator が Range `lo..up`
（`x` なら `lo...up`）の `each_with_object(g)` を覚えていれば、ヒープの長さが `p` 以上の状態から呼んだ `%each_pack` は、`i` 番目に
新しい組の配列 `[lo + i, g]`（番地 `p` 以上）を渡す。ブロックは成功して進むか、`break` か例外で抜けてよい。 -/
theorem range_ewo_pack_stopsE {W : Nat → Prop} {ms : Methods} {k a p : Nat} {g : Value} {lo up : Int} {x : Bool} {c : Ctx}
    {h : Heap} (hms : EnumrFree ms) (haW : ¬ W a)
    (hO : EnumObj h a (.range lo up x) (.sym "each_with_object") g) (hfuel : rangeLen lo up x < c.fuel) :
    ChunkStopsE W (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => p ≤ s.heap.length) h (rangeVals lo up x).length
      (ewoR (rangeVals lo up x) g p) :=
  ewo_pack_stopsE (nxt := rangeNext lo up x) hms haW hO
    (fun call blk c' s => sendBlock_range call lo up x _ [g] blk) (fun _ _ => rfl) (fun i s _ => rangeNext_eq lo up x i s)
    (by simpa using hfuel)


theorem builtinEnumTarget_arrEwo :
    builtinEnumTarget? "Array#each_with_object" = some (enumMethod "Array" "each_with_object" [cmpA] []
      (.ite .blockGiven (.seq (enumEachE (.yield [.var enumX, .var cmpA])) (.var cmpA))
        (enumrNewE "each_with_object" (.var cmpA))), false) := by
  kernel_rfl

/-- **`xs.each_with_object(g)`（ブロックなし）は、ヒープの末尾に、配列の `each_with_object(g)` を覚えた Enumerator を作る（位置 0）。** -/
theorem arr_each_with_object_enumr {ms : Methods} {k b : Nat} {g : Value} {c : Ctx} {st : St} (hms : EnumrFree ms)
    (hr : NoDef ms "Array#each_with_object") :
    ∃ fs, dispatch (table ms (k + 2)) (.ref "Array" b) "each_with_object" [g] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      EnumSt (st.heap ++ [.fields fs]) st.heap.length (.ref "Array" b) (.sym "each_with_object") g 0 none := by
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h4, h5, h6⟩ := hms "Enumerator#initialize" (by decide)
  simp [dispatch, dispatchO]
  rw [table_succ]
  simp [invokeO, methodKey, h1, h2, h3, procCallName, builtinEnumTarget_arrEwo, invokeBuiltinO, invokeDefO,
    enumMethod, enumrNewE]
  have hpr : (Expr.blockGiven.ite ((enumEachE (Expr.yield [Expr.var enumX, Expr.var cmpA])).seq (Expr.var cmpA))
                (Expr.new "Enumerator" [Expr.self, Expr.sym "each_with_object", Expr.var cmpA])).hasProcRet = false := by
    decide
  simp only [hpr, withHomeO_false]
  simp [denote, rubym, blockGivenM, blockMarker, selfVal, evalSelf, liftE, List.lookup, selfKey, denoteArgs_cons,
    denoteArgs_nil, newObj, ctorName, methodKey, symLit, var, cmpA]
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

theorem builtinEnumTarget_rangeEwo :
    builtinEnumTarget? "Range#each_with_object" = some (enumMethod "Range" "each_with_object" [cmpA] []
      (.ite .blockGiven (.seq (enumEachE (.yield [.var enumX, .var cmpA])) (.var cmpA))
        (enumrNewE "each_with_object" (.var cmpA))), false) := by
  kernel_rfl

/-- **`(lo..up).each_with_object(g)`（ブロックなし）は、ヒープの末尾に、Range の `each_with_object(g)` を覚えた Enumerator を作る（位置 0）。** -/
theorem range_each_with_object_enumr {ms : Methods} {k : Nat} {lo up : Int} {x : Bool} {g : Value} {c : Ctx} {st : St} (hms : EnumrFree ms)
    (hr : NoDef ms "Range#each_with_object") :
    ∃ fs, dispatch (table ms (k + 2)) (.range lo up x) "each_with_object" [g] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      EnumSt (st.heap ++ [.fields fs]) st.heap.length (.range lo up x) (.sym "each_with_object") g 0 none := by
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h4, h5, h6⟩ := hms "Enumerator#initialize" (by decide)
  have hfb : enumFallback "Range" "each_with_object" false = true := by decide
  simp [dispatch, dispatchO, hfb]
  rw [table_succ]
  simp [invokeO, methodKey, h1, h2, h3, procCallName, builtinEnumTarget_rangeEwo, invokeBuiltinO, invokeDefO,
    enumMethod, enumrNewE]
  have hpr : (Expr.blockGiven.ite ((enumEachE (Expr.yield [Expr.var enumX, Expr.var cmpA])).seq (Expr.var cmpA))
                (Expr.new "Enumerator" [Expr.self, Expr.sym "each_with_object", Expr.var cmpA])).hasProcRet = false := by
    decide
  simp only [hpr, withHomeO_false]
  simp [denote, rubym, blockGivenM, blockMarker, selfVal, evalSelf, liftE, List.lookup, selfKey, denoteArgs_cons,
    denoteArgs_nil, newObj, ctorName, methodKey, symLit, var, cmpA]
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
