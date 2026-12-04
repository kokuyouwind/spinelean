import SpinelSem.DropWhileLemmas
import SpinelSem.FindIndexValLemmas

/-!
# 段階71: 組み込みの Range・Hash の `take_while`・`drop_while` と、Range の `find_index(obj)`

docs/decisions/2026-12-03-range-hash-while.md。段階57・58 の `range_find_call`・`hash_find_index_call` と同じく、組み込みの Range・Hash の
`take_while`・`drop_while`・`find_index(obj)` は Enumerable の本体（`builtinEnumTable` の `Range#take_while` など）が動かす。
本体の `self.each { ... }` は、Range なら組み込みの `Range#each`（途中で止まる `each_range_stops'`）、Hash なら `%each_assoc`
（`each_assoc_stops`。組ごとに新しい配列 `[k, v]` をヒープの末尾に作る）になる。

- `range_take_while_call`・`range_drop_while_call`: ブロックがヒープの末尾が伸びても同じ値を返し、状態を変えずに要素 `v` について
  `q v` を返すなら、結果は `rangeVals lo up x` の `takeWhile`・`dropWhile`（`p v = (q v).truthy`）の新しい配列（番地はいまのヒープの長さ）
- `hash_take_while_call`・`hash_drop_while_call`: ブロックが組の配列 `[k, v]` について状態を変えずに `q k v` を返すなら、結果は
  新しい配列で、その要素は `es.takeWhile`・`es.dropWhile` の組を順に表す配列（`HashPairs`: 要素は番地で、その番地の配列の中身が
  `[k, v]`）。状態はヒープの末尾が伸びるだけ
- `range_find_index_val_call`・`range_find_index_int_call`: 値を渡す `find_index(obj)`（段階59 の Array 版の Range 版）
-/

namespace SpinelSem

set_option linter.unusedSimpArgs false

/-! ## リストの補題 -/

theorem take_takeWhile_of_all {α : Type} {p : α → Bool} {xs : List α} {i : Nat} (hi : i ≤ xs.length)
    (ha : (xs.take i).all p = true) (hn : ∀ h : i < xs.length, p xs[i] = false) : xs.takeWhile p = xs.take i := by
  have hL := takeWhile_length_of_take hi ha hn
  rw [← hL, take_takeWhile_length]

theorem take_succ_snoc {α : Type} {xs : List α} {i : Nat} (hi : i < xs.length) : xs.take (i + 1) = xs.take i ++ [xs[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]

theorem heap_set_last {h : Heap} {o o' : HeapObj} : (h ++ [o]).set h.length o' = h ++ [o'] := by
  simp

/-! ## Enumerable の `take_while` の本体 -/

/-- Enumerable の `take_while` の本体（`enumerableMethods` の `take_while`）。 -/
def enumTakeWhileBody : Expr :=
  enumNeedBlockE "take_while"
    (enumFoldE (.arr []) (.ite (.yield [.var enumX]) (enumPushE enumR (.var enumX)) (.brk .nil)))

/-! ## Range -/

theorem builtinEnumTarget_rangeTakeWhile :
    builtinEnumTarget? "Range#take_while&" = some (enumMethod "Range" "take_while" [] [] enumTakeWhileBody, true) := by
  with_unfolding_all rfl

theorem builtinEnumTarget_rangeDropWhile :
    builtinEnumTarget? "Range#drop_while&" = some (enumMethod "Range" "drop_while" [] [] enumDropWhileBody, true) := by
  with_unfolding_all rfl

/-- **組み込みの Range の `take_while`**: ブロックが（ヒープの末尾が伸びていても）状態を変えずに要素 `v` について `q v` を返すなら、
`take_while` は `q v` が truthy なあいだの先頭の要素（`(rangeVals lo up x).takeWhile`）の新しい配列を返す。 -/
theorem range_take_while_call {ms : Methods} {k : Nat} {lo up : Int} {x : Bool} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value}
    (hms : NoDef ms "Range#take_while&") (hc : c.blk = some ub) (hfuel : rangeLen lo up x < c.fuel)
    (hq : ∀ v ∈ rangeVals lo up x, ∀ s, s.frames = st.frames → (∃ t, s.heap = st.heap ++ t) → ub [v] s = (.ok (q v), s)) :
    table ms (k + 2) (blockName (methodKey "Range" "take_while")) [.range lo up x] c st =
      (.ok (.ref "Array" st.heap.length),
        { st with heap := st.heap ++ [.arr ((rangeVals lo up x).takeWhile (fun v => (q v).truthy))] }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, invokeDefO, h1, h2, h3, procCallName, builtinEnumTarget_rangeTakeWhile, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumTakeWhileBody, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumNeedBlockE, enumPushE]
  generalize hB : Expr.ite Expr.blockGiven _ _ = B
  generalize hxs : rangeVals lo up x = xs at hq ⊢
  have hlen : xs.length < c.fuel := by rw [← hxs]; simpa using hfuel
  let p : Value → Bool := fun v => (q v).truthy
  let a := st.heap.length
  have key : ∃ S, denote (table ms (k+1)) B c { env := [(blockMarker, Value.bool true), (selfKey, Value.range lo up x)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (.ref "Array" a), S) ∧ S.out = st.out ∧ S.heap = st.heap ++ [.arr (xs.takeWhile p)] ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, enumR, denoteArgs_nil,
      blockGivenM_run, blockMarker, arrLit, allocO]
    rw [sendBlock_range]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let I : Nat → St → Prop := fun i s => s.heap = st.heap ++ [.arr (xs.take i)] ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some (.ref "Array" a) ∧ List.lookup blockMarker s.env = some (.bool true) ∧
      List.lookup "%x" s.env = none ∧ List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none ∧ (xs.take i).all p = true
    let Q : Error → St → Prop := fun e s => e = .brk .nil ∧ s.heap = st.heap ++ [.arr (xs.takeWhile p)] ∧ s.out = st.out ∧
      s.frames = st.frames ∧ List.lookup "%r" s.env = some (.ref "Array" a)
    have hstep : ∀ i (hi : i < xs.length) s, I i s →
        (∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s') ∨
        (∃ e s', BK.run [xs[i]] c s = (.error e, s') ∧ Q e s') := by
      intro i hi s ⟨hsh, hso, hsf, hr, hm, hx, hy, hc', hall⟩
      subst hBK
      have hm1 : List.lookup blockMarker (s.env.set "%x" xs[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hr1 : (s.env.set "%x" xs[i]).lookup "%r" = .ref "Array" a := by
        rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hr)]
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hq' : ∀ e, ub [xs[i]] { s with env := e } = (.ok (q xs[i]), { s with env := e }) :=
        fun e => hq _ hxi _ hsf ⟨_, hsh⟩
      have hag : arrGet s.heap a = some (xs.take i) := by rw [hsh]; exact arrGet_append_self _ _
      have hpush : ∀ e, arraySendO c.mode a "<<" [xs[i]] { s with env := e } =
          (.ok (.ref "Array" a), { s with env := e, heap := st.heap ++ [.arr (xs.take (i + 1))] }) := by
        intro e
        have hag1 : arrGet ({ s with env := e } : St).heap a = some (xs.take i) := hag
        have e1 : arraySendO c.mode a "<<" [xs[i]] { s with env := e } = (.ok (.ref "Array" a), { s with env := e, heap := s.heap.set a (.arr (xs.take i ++ [xs[i]])) }) := by
          simp [arraySendO, hag1, St.setHeap]
        rw [e1, hsh, take_succ_snoc hi, heap_set_last]
      simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, enumR, denoteArgs_cons, denoteArgs_nil, denote,
        Env.lookup_set_self, yieldM, yieldO, hm1, hc, hq', var, hr1, dispatch_array]
      by_cases hp : (q xs[i]).truthy = true
      · left
        simp only [hp, ite_true]
        simp [hpush, handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, hso, hsf, ?_, ?_, ?_, ?_, ?_, take_all_succ hi hall hp⟩ <;>
          simp only [restoreVars, hx, hy, hc'] <;>
          simp only [lookup_filter_ite, lookup_set_ite] <;> simp [hr, hm, blockMarker] <;> simp [blockMarker] at hm <;> exact hm
      · right
        have hp' : (q xs[i]).truthy = false := by simpa using hp
        simp only [hp', Bool.false_eq_true, ite_false, breakM, RubyM.throw]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, ?_, hso, hsf, ?_⟩
        · rw [hsh, take_takeWhile_of_all (Nat.le_of_lt hi) hall (fun _ => hp')]
        · simp only [restoreVars, hx, hy, hc']
          simp only [lookup_filter_ite, lookup_set_ite]; simp [hr]
    let E0 : Env := [("%r", Value.ref "Array" a), ("%block", Value.bool true), ("self", Value.range lo up x)]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.arr []], frames := st.frames } :=
      ⟨by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
    rcases each_range_stops' (mode := c.mode) hxs I Q hstep hlen h0 with
      ⟨s', h, hsh, hso, hsf, hr, -, -, -, -, hall⟩ | ⟨e, s', h, rfl, hsh, hso, hsf, hr⟩
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h]
      have htw : xs.takeWhile p = xs := by
        rw [take_takeWhile_of_all (Nat.le_refl _) hall (fun h => absurd h (Nat.lt_irrefl _)), List.take_length]
      simp [bindO, hr, hsh, hso, hsf, htw, List.take_length]
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h]
      simp [bindO, brkResult, hr, hsh, hso, hsf]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [h1]; cases st; cases S; simp_all [p, a]

/-- **組み込みの Range の `drop_while`**: ブロックが（ヒープの末尾が伸びていても）状態を変えずに要素 `v` について `q v` を返すなら、
`drop_while` は `q v` が truthy なあいだの先頭の要素を捨てた残り（`(rangeVals lo up x).dropWhile`）の新しい配列を返す。
印 `%f` が立ったあとはブロックを呼ばない（CRuby の `drop_while_i`）。 -/
theorem range_drop_while_call {ms : Methods} {k : Nat} {lo up : Int} {x : Bool} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value}
    (hms : NoDef ms "Range#drop_while&") (hc : c.blk = some ub) (hfuel : rangeLen lo up x < c.fuel)
    (hq : ∀ v ∈ rangeVals lo up x, ∀ s, s.frames = st.frames → (∃ t, s.heap = st.heap ++ t) → ub [v] s = (.ok (q v), s)) :
    table ms (k + 2) (blockName (methodKey "Range" "drop_while")) [.range lo up x] c st =
      (.ok (.ref "Array" st.heap.length),
        { st with heap := st.heap ++ [.arr ((rangeVals lo up x).dropWhile (fun v => (q v).truthy))] }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, invokeDefO, h1, h2, h3, procCallName, builtinEnumTarget_rangeDropWhile, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumDropWhileBody, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumNeedBlockE, enumPushE]
  generalize hB : Expr.ite Expr.blockGiven _ _ = B
  generalize hxs : rangeVals lo up x = xs at hq ⊢
  have hlen : xs.length < c.fuel := by rw [← hxs]; simpa using hfuel
  let p : Value → Bool := fun v => (q v).truthy
  let a := st.heap.length
  have key : ∃ S, denote (table ms (k+1)) B c { env := [(blockMarker, Value.bool true), (selfKey, Value.range lo up x)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (.ref "Array" a), S) ∧ S.out = st.out ∧ S.heap = st.heap ++ [.arr (xs.dropWhile p)] ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, enumR, enumF, denoteArgs_nil,
      blockGivenM_run, blockMarker, arrLit, allocO]
    rw [sendBlock_range]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let I : Nat → St → Prop := fun i s => s.heap = st.heap ++ [.arr ((xs.take i).dropWhile p)] ∧ s.out = st.out ∧
      s.frames = st.frames ∧ List.lookup "%r" s.env = some (.ref "Array" a) ∧ List.lookup blockMarker s.env = some (.bool true) ∧
      List.lookup "%f" s.env = some (.bool (!(xs.take i).all p)) ∧
      List.lookup "%x" s.env = none ∧ List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none
    let Q : Error → St → Prop := fun _ _ => False
    have hstep : ∀ i (hi : i < xs.length) s, I i s →
        (∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s') ∨
        (∃ e s', BK.run [xs[i]] c s = (.error e, s') ∧ Q e s') := by
      intro i hi s ⟨hsh, hso, hsf, hr, hm, hf, hx, hy, hc'⟩
      subst hBK
      left
      have hm1 : List.lookup blockMarker (s.env.set "%x" xs[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hr1 : (s.env.set "%x" xs[i]).lookup "%r" = .ref "Array" a := by
        rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hr)]
      have hf1 : (s.env.set "%x" xs[i]).lookup "%f" = .bool (!(xs.take i).all p) := by
        rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hf)]
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hq' : ∀ e, ub [xs[i]] { s with env := e } = (.ok (q xs[i]), { s with env := e }) :=
        fun e => hq _ hxi _ hsf ⟨_, hsh⟩
      have hag : arrGet s.heap a = some ((xs.take i).dropWhile p) := by rw [hsh]; exact arrGet_append_self _ _
      have hpush : ∀ e, arraySendO c.mode a "<<" [xs[i]] { s with env := e } =
          (.ok (.ref "Array" a), { s with env := e, heap := st.heap ++ [.arr ((xs.take i).dropWhile p ++ [xs[i]])] }) := by
        intro e
        have hag1 : arrGet ({ s with env := e } : St).heap a = some ((xs.take i).dropWhile p) := hag
        have e1 : arraySendO c.mode a "<<" [xs[i]] { s with env := e } = (.ok (.ref "Array" a), { s with env := e, heap := s.heap.set a (.arr ((xs.take i).dropWhile p ++ [xs[i]])) }) := by
          simp [arraySendO, hag1, St.setHeap]
        rw [e1, hsh, heap_set_last]
      have htk := take_succ_snoc hi
      cases hall : (xs.take i).all p
      · -- 印が立っている: そのまま集める
        simp only [hall, Bool.not_false] at hf1
        simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, enumR, enumF, denoteArgs_cons, denoteArgs_nil,
          denote, Env.lookup_set_self, var, hr1, hf1, dispatch_array, hpush, handleO, excO, Value.truthy]
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_, hso, hsf, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [htk, dropWhile_snoc_of_not_all hall]
        all_goals simp only [restoreVars, hx, hy, hc']
        all_goals simp only [lookup_filter_ite, lookup_set_ite]
        · simp [hr]
        · simp [blockMarker] at hm ⊢; exact hm
        · rw [htk, List.all_append, hall]; simp [hf, hall]
        · simp
        · simp
        · simp
      · simp only [hall, Bool.not_true] at hf1
        simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, enumR, enumF, denoteArgs_cons, denoteArgs_nil,
          denote, Env.lookup_set_self, var, hr1, hf1, yieldM, yieldO, hm1, hc, hq']
        by_cases hp : (q xs[i]).truthy = true
        · simp only [hp, ite_true]
          simp [handleO, excO]
          refine ⟨_, _, ⟨rfl, rfl⟩, ?_, hso, hsf, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hsh, htk, dropWhile_snoc_of_all hall, dropWhile_nil_of_all hall]; simp [p, hp]
          all_goals simp only [restoreVars, hx, hy, hc']
          all_goals simp only [lookup_filter_ite, lookup_set_ite]
          · simp [hr]
          · simp [blockMarker] at hm ⊢; exact hm
          · rw [htk, List.all_append, hall]; simp [hf, hall, p, hp]
          · simp
          · simp
          · simp
        · have hp' : (q xs[i]).truthy = false := by simpa using hp
          simp only [hp', Bool.false_eq_true, ite_false]
          simp [Env.lookup_set_self, lookup_set_ne, hr1, dispatch_array, enumR, hpush, handleO, excO]
          refine ⟨_, _, ⟨rfl, rfl⟩, ?_, hso, hsf, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [htk, dropWhile_snoc_of_all hall, dropWhile_nil_of_all hall]; simp [p, hp']
          all_goals simp only [restoreVars, hx, hy, hc']
          all_goals simp only [lookup_filter_ite, lookup_set_ite]
          · simp [hr]
          · simp [blockMarker] at hm ⊢; exact hm
          · rw [htk, List.all_append, hall]; simp [p, hp']
          · simp
          · simp
          · simp
    let E0 : Env := [("%r", Value.ref "Array" a), ("%f", Value.bool false), ("%block", Value.bool true), ("self", Value.range lo up x)]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.arr []], frames := st.frames } :=
      ⟨by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases each_range_stops' (mode := c.mode) hxs I Q hstep hlen h0 with
      ⟨s', h, hsh, hso, hsf, hr, -⟩ | ⟨e, s', h, hQ⟩
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h]
      simp [bindO, hr, hsh, hso, hsf, List.take_length]
    · exact hQ.elim
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [h1]; cases st; cases S; simp_all [p, a]

/-! ## Range の `find_index(obj)` -/

theorem builtinEnumTarget_rangeFindIndexNB :
    builtinEnumTarget? "Range#find_index" = some (enumFindIndexM "Range", false) := by
  with_unfolding_all rfl

/-- **組み込みの Range の `find_index(obj)`（値を渡す形、ブロックなし）**: 各要素 `x` について、`x == obj` の比べ方（`binopM`）が
状態を変えずに `q x` を返すなら、`find_index(obj)` は `q x` が真になる最初の要素の添字（なければ nil）を返し、状態を変えない。
添字 `%i` を1ずつ足すので、Spinel のモードでは要素の数が `2^63 - 1` より小さいことを前提にする。 -/
theorem range_find_index_val_call {ms : Methods} {k : Nat} {lo up : Int} {x : Bool} {v : Value} {c : Ctx} {st : St}
    {q : Value → Value}
    (hms : NoDef ms "Range#find_index") (hfuel : rangeLen lo up x < c.fuel)
    (hmode : c.mode = .cruby ∨ rangeLen lo up x < 9223372036854775807)
    (hq : ∀ w ∈ rangeVals lo up x, ∀ (call : Callee) (c' : Ctx) s, c'.mode = c.mode → binopM call .eq w v c' s = (.ok (q w), s)) :
    table ms (k + 2) (methodKey "Range" "find_index") [.range lo up x, v] c st =
      (.ok (idxVal ((rangeVals lo up x).findIdx? (fun w => (q w).truthy))), st) := by
  generalize hxs : rangeVals lo up x = xs at hq ⊢
  have hlen : xs.length < c.fuel := by rw [← hxs]; simpa using hfuel
  replace hmode : c.mode = .cruby ∨ xs.length < 9223372036854775807 := by rw [← hxs]; simpa using hmode
  obtain ⟨h1, h2, h3⟩ := hms
  have hfits := fits_of_n hmode
  have hf0 : Fits c.mode 0 := by have := hfits 0 (by omega); simpa using this
  have hf1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
  rw [table_succ]
  simp only [methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_rangeFindIndexNB, invokeBuiltinO, invokeDefO, Methods.find?]
  simp [enumFindIndexM, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumOptU, enumNeedBlockE]
  generalize hB : Expr.seq _ _ = B
  have key : ∃ S, denote (table ms (k+1)) B c { env := [(selfKey, Value.range lo up x), (cmpA, v)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (idxVal (xs.findIdx? (fun x => (q x).truthy))), S) ∧ S.out = st.out ∧ S.heap = st.heap ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, enumU, enumI, denoteArgs_nil,
      blockGivenM_run, blockMarker, lit_run hf0]
    rw [sendBlock_range]
    generalize hBK : (fun ws s => (blockM [enumX] [enumX, enumY, cmpVar] _).run ws c s) = BK
    let p : Value → Bool := fun x => (q x).truthy
    let I : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some .nil ∧ List.lookup "%i" s.env = some (.int i) ∧ List.lookup "%a" s.env = some v ∧
      List.lookup "%x" s.env = none ∧ List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none ∧ (xs.take i).find? p = none
    let Q : Error → St → Prop := fun e s => e = .brk .nil ∧ s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some (idxVal (xs.findIdx? p))
    have hstep : ∀ i (hi : i < xs.length) s, I i s →
        (∃ w s', BK [xs[i]] s = (.ok w, s') ∧ I (i + 1) s') ∨
        (∃ e s', BK [xs[i]] s = (.error e, s') ∧ Q e s') := by
      intro i hi s ⟨hsh, hso, hsf, hr, hI, hA, hx, hy, hc', hnf⟩
      subst hBK
      have hI1 : List.lookup "%i" (s.env.set "%x" xs[i]) = some (.int i) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hI
      have hA1 : List.lookup "%a" (s.env.set "%x" xs[i]) = some v := by
        rw [lookup_set_ne _ _ (by decide)]; exact hA
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hfi : Fits c.mode ((i : Int) + 1) := by have := hfits (i + 1) (by omega); simpa using this
      have hq' := fun s => hq _ hxi (table ms (k + 1)) c s rfl
      simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, enumR, enumI, denoteArgs_cons, denoteArgs_nil, denote,
        Env.lookup_set_self, var, env_lookup_eq, lookup_set_self, hI1, hA1, hq', binop, binopO, lit_run hf1, evalBinOp_add hfi]
      by_cases hp : (q xs[i]).truthy = true
      · right
        simp only [hp, ite_true, breakM, RubyM.throw]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, hsh, hso, hsf, ?_⟩
        simp only [findIdx?_of_take_none hi hnf hp, idxVal, Option.map_some, Option.getD_some, restoreVars, hx, hy, hc']
        simp only [lookup_filter_ite, lookup_set_ite]; simp
      · left
        have hp' : (q xs[i]).truthy = false := by simpa using hp
        simp only [hp', Bool.false_eq_true, ite_false]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, hsh, hso, hsf, ?_, ?_, ?_, ?_, ?_, ?_, find?_take_succ_none hi hnf hp'⟩ <;>
          simp only [restoreVars, hx, hy, hc'] <;>
          simp only [lookup_filter_ite, lookup_set_ite] <;> simp [hr, hA]
    let E0 : Env := [("%r", Value.nil), ("%i", Value.int 0), ("self", Value.range lo up x), ("%a", v)]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
    rcases each_range_stops' (mode := c.mode) hxs I Q hstep hlen h0 with
      ⟨s', h, hsh, hso, hsf, hr, -, -, -, -, -, hnf⟩ | ⟨e, s', h, rfl, hsh, hso, hsf, hr⟩
    · simp only [E0] at h
      rw [h]
      have hnone : xs.find? p = none := by simpa [List.take_of_length_le] using hnf
      have hidx : xs.findIdx? p = none := findIdx?_none_of_find_none hnone
      simp only [p] at hidx
      simp [bindO, hr, hidx, idxVal, hsh, hso, hsf]
    · simp only [E0] at h
      rw [h]
      simp [bindO, brkResult, hr, hsh, hso, hsf, p]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [h1]; cases st; simp_all

/-- **Integer の範囲の `find_index(n)`**: Integer `n` なら、`(lo..up).find_index(n)`（`x` が true なら `lo...up`）は、`n` が範囲の
中にあれば `n - lo`、なければ nil を返し、状態を変えない。 -/
theorem range_find_index_int_call {ms : Methods} {k : Nat} {lo up : Int} {x : Bool} {n : Int} {c : Ctx} {st : St}
    (hms : NoDef ms "Range#find_index") (hfuel : rangeLen lo up x < c.fuel)
    (hmode : c.mode = .cruby ∨ rangeLen lo up x < 9223372036854775807) :
    table ms (k + 2) (methodKey "Range" "find_index") [.range lo up x, .int n] c st =
      (.ok (if lo ≤ n ∧ n < lo + (rangeLen lo up x : Int) then .int (n - lo) else .nil), st) := by
  let q : Value → Value := fun w => match w with
    | .int a => .bool (decide (a = n))
    | _ => .nil
  have h := range_find_index_val_call (k := k) (st := st) (c := c) (v := .int n) (q := q) hms hfuel hmode (by
    intro w hw call c' s hc
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hw
    rw [binopM_int _ _ _ _ (by intro d y h; cases h)]
    simp [binop, binopO, hc, evalBinOp_eq, liftE, q])
  rw [h]
  simp only [rangeVals, List.findIdx?_map]
  have hf : ((fun w => (q w).truthy) ∘ fun i : Nat => Value.int (lo + (i : Int))) = (fun i : Nat => decide (lo + (i : Int) = n)) := by
    funext i; by_cases hx : lo + (i : Int) = n <;> simp [q, Value.truthy, hx]
  rw [hf]
  by_cases hin : lo ≤ n ∧ n < lo + (rangeLen lo up x : Int)
  · have : (List.range (rangeLen lo up x)).findIdx? (fun i : Nat => decide (lo + (i : Int) = n)) = some (n - lo).toNat := by
      rw [List.findIdx?_eq_some_iff_getElem]
      refine ⟨by simp; omega, by simp; omega, ?_⟩
      intro j hj; simp; omega
    rw [this, ite_eq_left_of_eq_true _ _ (eq_true hin)]; simp [idxVal]; omega
  · have : (List.range (rangeLen lo up x)).findIdx? (fun i : Nat => decide (lo + (i : Int) = n)) = none := by
      rw [List.findIdx?_eq_none_iff]; intro i hi; simp at hi ⊢; omega
    rw [this, ite_eq_right_of_eq_false _ _ (eq_false hin)]; rfl

/-! ## Hash -/

/-- Hash の `take_while`・`drop_while` の結果の配列の中身 `vs` が、組の列 `kvs` を順に表すこと: 要素はどれも番地 `b`（`lo` より後ろ）で、
ヒープ `h` のその番地の配列の中身が組 `[k, v]`。 -/
def HashPairs (lo : Nat) (h : Heap) : List Value → List (Value × Value) → Prop
  | [], [] => True
  | v :: vs, kv :: kvs => (∃ b, lo < b ∧ v = .ref "Array" b ∧ arrGet h b = some [kv.1, kv.2]) ∧ HashPairs lo h vs kvs
  | _, _ => False

theorem HashPairs.mono {lo : Nat} {h h' : Heap} (hh : ∀ b ys, lo < b → arrGet h b = some ys → arrGet h' b = some ys) :
    ∀ {vs : List Value} {kvs : List (Value × Value)}, HashPairs lo h vs kvs → HashPairs lo h' vs kvs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨⟨b, hb, he, hg⟩, hr⟩ => ⟨⟨b, hb, he, hh _ _ hb hg⟩, HashPairs.mono hh hr⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem HashPairs.snoc {lo : Nat} {h : Heap} {b : Nat} {kv : Value × Value} (hb : lo < b) (hg : arrGet h b = some [kv.1, kv.2]) :
    ∀ {vs : List Value} {kvs : List (Value × Value)}, HashPairs lo h vs kvs →
      HashPairs lo h (vs ++ [.ref "Array" b]) (kvs ++ [kv])
  | [], [], _ => ⟨⟨b, hb, rfl, hg⟩, trivial⟩
  | _ :: _, _ :: _, ⟨hx, hr⟩ => ⟨hx, HashPairs.snoc hb hg hr⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem HashPairs.append {lo : Nat} {h : Heap} {vs : List Value} {kvs : List (Value × Value)} (t : Heap)
    (hp : HashPairs lo h vs kvs) : HashPairs lo (h ++ t) vs kvs :=
  HashPairs.mono (fun _ _ _ hg => arrGet_append_list hg t) hp

theorem HashPairs.set {lo : Nat} {h : Heap} {vs : List Value} {kvs : List (Value × Value)} (o : HeapObj)
    (hp : HashPairs lo h vs kvs) : HashPairs lo (h.set lo o) vs kvs :=
  HashPairs.mono (fun _ _ hb hg => by rw [arrGet_set_ne (Nat.ne_of_lt hb)]; exact hg) hp

theorem arrGet_mid (H ys : Heap) (vs : List Value) : arrGet (H ++ [.arr vs] ++ ys) H.length = some vs :=
  arrGet_append_list (arrGet_append_self H vs) ys

theorem heap_set_mid (H ys : Heap) (o o' : HeapObj) : (H ++ [o] ++ ys).set H.length o' = H ++ [o'] ++ ys := by
  simp

theorem builtinEnumTarget_hashTakeWhile :
    builtinEnumTarget? "Hash#take_while&" =
      some ({ enumMethod "Hash" "take_while" [] [] enumTakeWhileBody with body := enumTakeWhileBody.assocEach }, true) := by
  with_unfolding_all rfl

/-- **組み込みの Hash の `take_while`**: ブロックが組 `[k, v]` の配列について状態を変えずに `q k v` を返すなら、`take_while` は
新しい配列（番地はいまのヒープの長さ）を返し、その中身は `q k v` が truthy なあいだの先頭の組（`es.takeWhile`）を順に表す
（`HashPairs`: 要素は組ごとに作った配列 `[k, v]` の番地）。状態はヒープの末尾が伸びるだけ。 -/
theorem hash_take_while_call {ms : Methods} {k a : Nat} {es : List (Value × Value)} {d : Value} {n : Nat} {c : Ctx} {st : St}
    {ub : Blk} {q : Value → Value → Value}
    (hms : NoDef ms "Hash#take_while&") (hc : c.blk = some ub) (ha : hashGet st.heap a = some (es, d, n)) (hfuel : es.length < c.fuel)
    (hq : ∀ kv ∈ es, ∀ b s, s.frames = st.frames → arrGet s.heap b = some [kv.1, kv.2] →
      ub [.ref "Array" b] s = (.ok (q kv.1 kv.2), s)) :
    ∃ vs ys, table ms (k + 2) (blockName (methodKey "Hash" "take_while")) [.ref "Hash" a] c st =
        (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr vs] ++ ys }) ∧
      HashPairs st.heap.length (st.heap ++ [.arr vs] ++ ys) vs (es.takeWhile (fun kv => (q kv.1 kv.2).truthy)) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hA := heap_of_hashGet ha
  have hlt : a < st.heap.length := (List.getElem?_eq_some_iff.1 hA).1
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, invokeDefO, h1, h2, h3, procCallName, builtinEnumTarget_hashTakeWhile, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumTakeWhileBody, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumNeedBlockE, enumPushE, Expr.assocEach]
  generalize hB : Expr.ite Expr.blockGiven _ _ = B
  let p : Value × Value → Bool := fun kv => (q kv.1 kv.2).truthy
  let r := st.heap.length
  let H1 : Heap := st.heap.set a (.hash es d (n + 1))
  have hH1l : H1.length = r := by simp [H1, r]
  have hH1 : hashGet H1 a = some (es, d, n + 1) := by simp [H1, hashGet, hlt]
  have key : ∃ vs ys S, denote (table ms (k+1)) B c { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Hash" a)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (.ref "Array" r), S) ∧ S.out = st.out ∧ S.heap = st.heap ++ [.arr vs] ++ ys ∧ S.frames = st.frames ∧
      HashPairs r (st.heap ++ [.arr vs] ++ ys) vs (es.takeWhile p) := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, enumR, denoteArgs_nil,
      blockGivenM_run, blockMarker, arrLit, allocO]
    rw [sendBlock_hash]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let E0 : Env := [("%r", Value.ref "Array" r), ("%block", Value.bool true), ("self", Value.ref "Hash" a)]
    let I : Nat → St → Prop := fun i s => (∃ vs ys, s.heap = H1 ++ [.arr vs] ++ ys ∧ HashPairs r s.heap vs (es.take i)) ∧
      s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some (.ref "Array" r) ∧ List.lookup blockMarker s.env = some (.bool true) ∧
      List.lookup "%x" s.env = none ∧ List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none ∧ (es.take i).all p = true
    let Q : Error → St → Prop := fun e s => e = .brk .nil ∧
      (∃ vs ys, s.heap = H1 ++ [.arr vs] ++ ys ∧ HashPairs r s.heap vs (es.takeWhile p)) ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some (.ref "Array" r)
    have hstep : ∀ i (hi : i < es.length) s, I i s →
        (∃ v s', BK.run [.ref "Array" s.heap.length] c { s with heap := s.heap ++ [HeapObj.arr [es[i].1, es[i].2]] } = (.ok v, s') ∧
          I (i + 1) s') ∨
        (∃ e s', BK.run [.ref "Array" s.heap.length] c { s with heap := s.heap ++ [HeapObj.arr [es[i].1, es[i].2]] } = (.error e, s') ∧
          Q e s') := by
      intro i hi s ⟨⟨vs, ys, hsh, hpr⟩, hso, hsf, hr, hm, hx, hy, hc', hall⟩
      subst hBK
      have hb0 : r < s.heap.length := by simp only [hsh, List.length_append, hH1l]; simp; omega
      have hm1 : List.lookup blockMarker (s.env.set "%x" (.ref "Array" s.heap.length)) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hr1 : (s.env.set "%x" (.ref "Array" s.heap.length)).lookup "%r" = .ref "Array" r := by
        rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hr)]
      have hxi : es[i] ∈ es := List.getElem_mem hi
      have hq' : ∀ e, ub [Value.ref "Array" s.heap.length] { s with heap := s.heap ++ [HeapObj.arr [es[i].1, es[i].2]], env := e } =
          (.ok (q es[i].1 es[i].2), { s with heap := s.heap ++ [HeapObj.arr [es[i].1, es[i].2]], env := e }) :=
        fun e => hq _ hxi _ _ hsf (arrGet_append_self _ _)
      have hag : arrGet (s.heap ++ [HeapObj.arr [es[i].1, es[i].2]]) r = some vs := by
        rw [hsh, ← hH1l]; exact arrGet_append_list (arrGet_mid _ _ _) _
      have hpush : ∀ e, arraySendO c.mode r "<<" [Value.ref "Array" s.heap.length] { s with heap := s.heap ++ [HeapObj.arr [es[i].1, es[i].2]], env := e } =
          (.ok (.ref "Array" r), { s with heap := (s.heap ++ [HeapObj.arr [es[i].1, es[i].2]]).set r (.arr (vs ++ [Value.ref "Array" s.heap.length])), env := e }) := by
        intro e
        have hag1 : arrGet ({ s with heap := s.heap ++ [HeapObj.arr [es[i].1, es[i].2]], env := e } : St).heap r = some vs := hag
        simp [arraySendO, hag1, St.setHeap]
      simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, enumR, denoteArgs_cons, denoteArgs_nil, denote,
        Env.lookup_set_self, yieldM, yieldO, hm1, hc, hq', var, hr1, dispatch_array]
      by_cases hp : (q es[i].1 es[i].2).truthy = true
      · left
        simp only [hp, ite_true]
        simp [hpush, handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, ⟨vs ++ [Value.ref "Array" s.heap.length], ys ++ [HeapObj.arr [es[i].1, es[i].2]], ?_, ?_⟩, hso, hsf, ?_, ?_, ?_, ?_, ?_,
          take_all_succ hi hall hp⟩
        · rw [hsh, ← hH1l]; simp
        · rw [take_succ_snoc hi]
          refine HashPairs.snoc hb0 ?_ (HashPairs.set _ (HashPairs.append _ hpr))
          rw [arrGet_set_ne (Nat.ne_of_lt hb0)]; exact arrGet_append_self _ _
        all_goals simp only [restoreVars, hx, hy, hc']
        all_goals simp only [lookup_filter_ite, lookup_set_ite]
        · simp [hr]
        · simp [blockMarker] at hm ⊢; exact hm
        · simp
        · simp
        · simp
      · right
        have hp' : (q es[i].1 es[i].2).truthy = false := by simpa using hp
        simp only [hp', Bool.false_eq_true, ite_false, breakM, RubyM.throw]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, ⟨vs, ys ++ [HeapObj.arr [es[i].1, es[i].2]], by rw [hsh]; simp, ?_⟩, hso, hsf, ?_⟩
        · rw [take_takeWhile_of_all (Nat.le_of_lt hi) hall (fun _ => hp')]
          exact HashPairs.append _ hpr
        · simp only [restoreVars, hx, hy, hc']
          simp only [lookup_filter_ite, lookup_set_ite]; simp [hr]
    have hA1 : (st.heap ++ [HeapObj.arr []])[a]? = some (.hash es d n) := by
      rw [List.getElem?_append_left hlt]; exact hA
    have hS0 : hashIterSet (· + 1) a { env := E0, out := st.out, heap := st.heap ++ [.arr []], frames := st.frames } =
        { env := E0, out := st.out, heap := H1 ++ [.arr []], frames := st.frames } := by
      rw [hashIterSet_heap hA1]; simp [H1, List.set_append_left _ _ hlt]
    have h0 : I 0 (hashIterSet (· + 1) a { env := E0, out := st.out, heap := st.heap ++ [.arr []], frames := st.frames }) := by
      rw [hS0]; exact ⟨⟨[], [], by simp, trivial⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
    have hback : ∀ (s' : St) vs ys, s'.heap = H1 ++ [.arr vs] ++ ys →
        hashIterSet (· - 1) a s' = { s' with heap := st.heap ++ [.arr vs] ++ ys } := fun s' vs ys h => by
      have := hashIterSet_back_append (st := { env := E0, out := st.out, heap := st.heap, frames := st.frames }) (ys := [.arr vs] ++ ys) hA
        (by rw [hashIterSet_heap (st := { env := E0, out := st.out, heap := st.heap, frames := st.frames }) hA]; simpa [H1] using h)
      simpa using this
    have hpairs : ∀ (s' : St) vs ys kvs, s'.heap = H1 ++ [.arr vs] ++ ys → HashPairs r s'.heap vs kvs →
        HashPairs r (st.heap ++ [.arr vs] ++ ys) vs kvs := fun s' vs ys kvs h hp => by
      have := HashPairs.mono (h' := (hashIterSet (· - 1) a s').heap) (fun b ys' _ hg => arrGet_hashIterSet hg) hp
      rwa [hback s' vs ys h] at this
    rcases each_assoc_stops (mode := c.mode) (st := { env := E0, out := st.out, heap := st.heap ++ [.arr []], frames := st.frames }) I Q
      (hashGet_append_left ha)
      (fun i s hI => by obtain ⟨vs, ys, hys, -⟩ := hI.1; rw [hys]; exact hashGet_append_left (hashGet_append_left hH1)) hstep hfuel h0 with
      ⟨s', h, ⟨vs, ys, hsh, hpr⟩, hso, hsf, hr, -, -, -, -, hall⟩ | ⟨e, s', h, rfl, ⟨vs, ys, hsh, hpr⟩, hso, hsf, hr⟩
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h, hback s' vs ys hsh]
      have htw : es.takeWhile p = es := by
        rw [take_takeWhile_of_all (Nat.le_refl _) hall (fun h => absurd h (Nat.lt_irrefl _)), List.take_length]
      refine ⟨vs, ys, { s' with heap := st.heap ++ [.arr vs] ++ ys }, ?_, hso, by simp, hsf, ?_⟩
      · simp [bindO, hr]
      · rw [htw]; rw [List.take_length] at hpr; simpa using hpairs s' vs ys es hsh hpr
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h, hback s' vs ys hsh]
      refine ⟨vs, ys, { s' with heap := st.heap ++ [.arr vs] ++ ys }, ?_, hso, by simp, hsf, by simpa using hpairs s' vs ys _ hsh hpr⟩
      simp [bindO, brkResult, hr]
  obtain ⟨vs, ys, S, h1, h2, h3, h4, h5⟩ := key
  refine ⟨vs, ys, ?_, by simpa using h5⟩
  rw [h1]; cases st; cases S; simp_all [p, r]

theorem builtinEnumTarget_hashDropWhile :
    builtinEnumTarget? "Hash#drop_while&" =
      some ({ enumMethod "Hash" "drop_while" [] [] enumDropWhileBody with body := enumDropWhileBody.assocEach }, true) := by
  with_unfolding_all rfl

/-- **組み込みの Hash の `drop_while`**: ブロックが組 `[k, v]` の配列について状態を変えずに `q k v` を返すなら、`drop_while` は
新しい配列（番地はいまのヒープの長さ）を返し、その中身は `q k v` が truthy なあいだの先頭の組を捨てた残り（`es.dropWhile`）を
順に表す（`HashPairs`）。状態はヒープの末尾が伸びるだけ。 -/
theorem hash_drop_while_call {ms : Methods} {k a : Nat} {es : List (Value × Value)} {d : Value} {n : Nat} {c : Ctx} {st : St}
    {ub : Blk} {q : Value → Value → Value}
    (hms : NoDef ms "Hash#drop_while&") (hc : c.blk = some ub) (ha : hashGet st.heap a = some (es, d, n)) (hfuel : es.length < c.fuel)
    (hq : ∀ kv ∈ es, ∀ b s, s.frames = st.frames → arrGet s.heap b = some [kv.1, kv.2] →
      ub [.ref "Array" b] s = (.ok (q kv.1 kv.2), s)) :
    ∃ vs ys, table ms (k + 2) (blockName (methodKey "Hash" "drop_while")) [.ref "Hash" a] c st =
        (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr vs] ++ ys }) ∧
      HashPairs st.heap.length (st.heap ++ [.arr vs] ++ ys) vs (es.dropWhile (fun kv => (q kv.1 kv.2).truthy)) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hA := heap_of_hashGet ha
  have hlt : a < st.heap.length := (List.getElem?_eq_some_iff.1 hA).1
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, invokeDefO, h1, h2, h3, procCallName, builtinEnumTarget_hashDropWhile, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumDropWhileBody, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumNeedBlockE, enumPushE, Expr.assocEach]
  generalize hB : Expr.ite Expr.blockGiven _ _ = B
  let p : Value × Value → Bool := fun kv => (q kv.1 kv.2).truthy
  let r := st.heap.length
  let H1 : Heap := st.heap.set a (.hash es d (n + 1))
  have hH1l : H1.length = r := by simp [H1, r]
  have hH1 : hashGet H1 a = some (es, d, n + 1) := by simp [H1, hashGet, hlt]
  have key : ∃ vs ys S, denote (table ms (k+1)) B c { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Hash" a)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (.ref "Array" r), S) ∧ S.out = st.out ∧ S.heap = st.heap ++ [.arr vs] ++ ys ∧ S.frames = st.frames ∧
      HashPairs r (st.heap ++ [.arr vs] ++ ys) vs (es.dropWhile p) := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, enumR, enumF, denoteArgs_nil,
      blockGivenM_run, blockMarker, arrLit, allocO]
    rw [sendBlock_hash]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let E0 : Env := [("%r", Value.ref "Array" r), ("%f", Value.bool false), ("%block", Value.bool true), ("self", Value.ref "Hash" a)]
    let I : Nat → St → Prop := fun i s =>
      (∃ vs ys, s.heap = H1 ++ [.arr vs] ++ ys ∧ HashPairs r s.heap vs ((es.take i).dropWhile p)) ∧
      s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some (.ref "Array" r) ∧ List.lookup blockMarker s.env = some (.bool true) ∧
      List.lookup "%f" s.env = some (.bool (!(es.take i).all p)) ∧
      List.lookup "%x" s.env = none ∧ List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none
    let Q : Error → St → Prop := fun _ _ => False
    have hstep : ∀ i (hi : i < es.length) s, I i s →
        (∃ v s', BK.run [.ref "Array" s.heap.length] c { s with heap := s.heap ++ [HeapObj.arr [es[i].1, es[i].2]] } = (.ok v, s') ∧
          I (i + 1) s') ∨
        (∃ e s', BK.run [.ref "Array" s.heap.length] c { s with heap := s.heap ++ [HeapObj.arr [es[i].1, es[i].2]] } = (.error e, s') ∧
          Q e s') := by
      intro i hi s ⟨⟨vs, ys, hsh, hpr⟩, hso, hsf, hr, hm, hf, hx, hy, hc'⟩
      subst hBK
      left
      have hb0 : r < s.heap.length := by simp only [hsh, List.length_append, hH1l]; simp; omega
      have hm1 : List.lookup blockMarker (s.env.set "%x" (.ref "Array" s.heap.length)) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hr1 : (s.env.set "%x" (.ref "Array" s.heap.length)).lookup "%r" = .ref "Array" r := by
        rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hr)]
      have hf1 : (s.env.set "%x" (.ref "Array" s.heap.length)).lookup "%f" = .bool (!(es.take i).all p) := by
        rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hf)]
      have hxi : es[i] ∈ es := List.getElem_mem hi
      have hq' : ∀ e, ub [Value.ref "Array" s.heap.length] { s with heap := s.heap ++ [HeapObj.arr [es[i].1, es[i].2]], env := e } =
          (.ok (q es[i].1 es[i].2), { s with heap := s.heap ++ [HeapObj.arr [es[i].1, es[i].2]], env := e }) :=
        fun e => hq _ hxi _ _ hsf (arrGet_append_self _ _)
      have hag : arrGet (s.heap ++ [HeapObj.arr [es[i].1, es[i].2]]) r = some vs := by
        rw [hsh, ← hH1l]; exact arrGet_append_list (arrGet_mid _ _ _) _
      have hpush : ∀ e, arraySendO c.mode r "<<" [Value.ref "Array" s.heap.length] { s with heap := s.heap ++ [HeapObj.arr [es[i].1, es[i].2]], env := e } =
          (.ok (.ref "Array" r), { s with heap := (s.heap ++ [HeapObj.arr [es[i].1, es[i].2]]).set r (.arr (vs ++ [Value.ref "Array" s.heap.length])), env := e }) := by
        intro e
        have hag1 : arrGet ({ s with heap := s.heap ++ [HeapObj.arr [es[i].1, es[i].2]], env := e } : St).heap r = some vs := hag
        simp [arraySendO, hag1, St.setHeap]
      have hpush_heap : ∃ ys', (s.heap ++ [HeapObj.arr [es[i].1, es[i].2]]).set r (.arr (vs ++ [Value.ref "Array" s.heap.length])) =
          H1 ++ [.arr (vs ++ [Value.ref "Array" s.heap.length])] ++ ys' :=
        ⟨ys ++ [HeapObj.arr [es[i].1, es[i].2]], by rw [hsh, ← hH1l]; simp⟩
      have hpush_pairs : ∀ kvs, HashPairs r s.heap vs kvs →
          HashPairs r ((s.heap ++ [HeapObj.arr [es[i].1, es[i].2]]).set r (.arr (vs ++ [Value.ref "Array" s.heap.length])))
            (vs ++ [Value.ref "Array" s.heap.length]) (kvs ++ [es[i]]) := fun kvs h => by
        refine HashPairs.snoc hb0 ?_ (HashPairs.set _ (HashPairs.append _ h))
        rw [arrGet_set_ne (Nat.ne_of_lt hb0)]; exact arrGet_append_self _ _
      have htk := take_succ_snoc hi
      cases hall : (es.take i).all p
      · -- 印が立っている: そのまま集める
        simp only [hall, Bool.not_false] at hf1
        simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, enumR, enumF, denoteArgs_cons, denoteArgs_nil,
          denote, Env.lookup_set_self, var, hr1, hf1, dispatch_array, hpush, handleO, excO, Value.truthy]
        obtain ⟨ys', hys'⟩ := hpush_heap
        refine ⟨_, _, ⟨rfl, rfl⟩, ⟨_, ys', hys', ?_⟩, hso, hsf, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [htk, dropWhile_snoc_of_not_all hall]; exact hpush_pairs _ hpr
        all_goals simp only [restoreVars, hx, hy, hc']
        all_goals simp only [lookup_filter_ite, lookup_set_ite]
        · simp [hr]
        · simp [blockMarker] at hm ⊢; exact hm
        · rw [htk, List.all_append, hall]; simp [hf, hall]
        · simp
        · simp
        · simp
      · simp only [hall, Bool.not_true] at hf1
        simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, enumR, enumF, denoteArgs_cons, denoteArgs_nil,
          denote, Env.lookup_set_self, var, hr1, hf1, yieldM, yieldO, hm1, hc, hq']
        have hdw0 : (es.take i).dropWhile p = [] := dropWhile_nil_of_all hall
        by_cases hp : (q es[i].1 es[i].2).truthy = true
        · simp only [hp, ite_true]
          simp [handleO, excO]
          refine ⟨_, _, ⟨rfl, rfl⟩, ⟨vs, ys ++ [HeapObj.arr [es[i].1, es[i].2]], by rw [hsh]; simp, ?_⟩, hso, hsf, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [htk, dropWhile_snoc_of_all hall]
            simp only [p, hp, ite_true]
            rw [hdw0] at hpr
            exact HashPairs.append _ hpr
          all_goals simp only [restoreVars, hx, hy, hc']
          all_goals simp only [lookup_filter_ite, lookup_set_ite]
          · simp [hr]
          · simp [blockMarker] at hm ⊢; exact hm
          · rw [htk, List.all_append, hall]; simp [hf, hall, p, hp]
          · simp
          · simp
          · simp
        · have hp' : (q es[i].1 es[i].2).truthy = false := by simpa using hp
          simp only [hp', Bool.false_eq_true, ite_false]
          simp [Env.lookup_set_self, lookup_set_ne, hr1, dispatch_array, enumR, hpush, handleO, excO]
          obtain ⟨ys', hys'⟩ := hpush_heap
          refine ⟨_, _, ⟨rfl, rfl⟩, ⟨_, ys', hys', ?_⟩, hso, hsf, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [htk, dropWhile_snoc_of_all hall]
            simp only [p, hp', Bool.false_eq_true, ite_false]
            rw [hdw0] at hpr
            exact hpush_pairs [] hpr
          all_goals simp only [restoreVars, hx, hy, hc']
          all_goals simp only [lookup_filter_ite, lookup_set_ite]
          · simp [hr]
          · simp [blockMarker] at hm ⊢; exact hm
          · rw [htk, List.all_append, hall]; simp [p, hp']
          · simp
          · simp
          · simp
    have hA1 : (st.heap ++ [HeapObj.arr []])[a]? = some (.hash es d n) := by
      rw [List.getElem?_append_left hlt]; exact hA
    have hS0 : hashIterSet (· + 1) a { env := E0, out := st.out, heap := st.heap ++ [.arr []], frames := st.frames } =
        { env := E0, out := st.out, heap := H1 ++ [.arr []], frames := st.frames } := by
      rw [hashIterSet_heap hA1]; simp [H1, List.set_append_left _ _ hlt]
    have h0 : I 0 (hashIterSet (· + 1) a { env := E0, out := st.out, heap := st.heap ++ [.arr []], frames := st.frames }) := by
      rw [hS0]; exact ⟨⟨[], [], by simp, trivial⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hback : ∀ (s' : St) vs ys, s'.heap = H1 ++ [.arr vs] ++ ys →
        hashIterSet (· - 1) a s' = { s' with heap := st.heap ++ [.arr vs] ++ ys } := fun s' vs ys h => by
      have := hashIterSet_back_append (st := { env := E0, out := st.out, heap := st.heap, frames := st.frames }) (ys := [.arr vs] ++ ys) hA
        (by rw [hashIterSet_heap (st := { env := E0, out := st.out, heap := st.heap, frames := st.frames }) hA]; simpa [H1] using h)
      simpa using this
    have hpairs : ∀ (s' : St) vs ys kvs, s'.heap = H1 ++ [.arr vs] ++ ys → HashPairs r s'.heap vs kvs →
        HashPairs r (st.heap ++ [.arr vs] ++ ys) vs kvs := fun s' vs ys kvs h hp => by
      have := HashPairs.mono (h' := (hashIterSet (· - 1) a s').heap) (fun b ys' _ hg => arrGet_hashIterSet hg) hp
      rwa [hback s' vs ys h] at this
    rcases each_assoc_stops (mode := c.mode) (st := { env := E0, out := st.out, heap := st.heap ++ [.arr []], frames := st.frames }) I Q
      (hashGet_append_left ha)
      (fun i s hI => by obtain ⟨vs, ys, hys, -⟩ := hI.1; rw [hys]; exact hashGet_append_left (hashGet_append_left hH1)) hstep hfuel h0 with
      ⟨s', h, ⟨vs, ys, hsh, hpr⟩, hso, hsf, hr, -⟩ | ⟨e, s', h, hQ⟩
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h, hback s' vs ys hsh]
      refine ⟨vs, ys, { s' with heap := st.heap ++ [.arr vs] ++ ys }, ?_, hso, by simp, hsf, ?_⟩
      · simp [bindO, hr]
      · rw [List.take_length] at hpr; simpa using hpairs s' vs ys _ hsh hpr
    · exact hQ.elim
  obtain ⟨vs, ys, S, h1, h2, h3, h4, h5⟩ := key
  refine ⟨vs, ys, ?_, by simpa using h5⟩
  rw [h1]; cases st; cases S; simp_all [p, r]

end SpinelSem
