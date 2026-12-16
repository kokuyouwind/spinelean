import SpinelSem.ArrFindLemmas
import SpinelSem.HashLemmas

/-!
# 組み込みの Range と Hash の `find`・`any?`（ブロックつき）の一般の仕様

docs/decisions/2026-12-03-range-hash-find.md。`arr_find_call`・`arr_any_call`（ArrFindLemmas.lean）の Range 版と Hash 版。
組み込みの Range・Hash の `find`・`any?` も Enumerable の本体（`builtinEnumTable` の `Range#find` など）が動かす。

- Range: 本体の `self.each { ... }` は組み込みの `Range#each`（`blockSendO`）になるので、途中で止まる `each_range_stops`
  （EnumPeekLemmas.lean）を使う。要素の列は `rangeVals lo up x`。ヒープは使わないので、状態はまったく変わらない
- Hash: 本体の `self.each` は `%each_assoc`（`Expr.assocEach`）に読み替えられ、組ごとに新しい配列 `[k, v]` をヒープの末尾に
  作ってブロックに渡す。そのため状態は「出力と積んだ変数は変わらず、ヒープは末尾に伸びるだけ」になる
-/

namespace SpinelSem


/-- `each_range_stops` を、要素の列 `xs = rangeVals a b x` の添字で書いたもの（Array の `each_arr_stops` と同じ形）。 -/
theorem each_range_stops' {blk : List Value → St → Outcome Value} {a b : Int} {x : Bool} {xs : List Value} {bound : Nat} {st : St}
    (hxs : rangeVals a b x = xs) (I : Nat → St → Prop) (Q : Error → St → Prop)
    (hstep : ∀ i (hi : i < xs.length) s, I i s →
      (∃ v s', blk [xs[i]] s = (.ok v, s') ∧ I (i + 1) s') ∨ (∃ e s', blk [xs[i]] s = (.error e, s') ∧ Q e s'))
    (hbound : xs.length < bound) (h0 : I 0 st) :
    (∃ s', blockSendO mode blk bound (.range a b x) "each" [] st = (.ok (.range a b x), s') ∧ I xs.length s') ∨
    (∃ e s', blockSendO mode blk bound (.range a b x) "each" [] st = (brkResult e, s') ∧ Q e s') := by
  subst hxs
  have := each_range_stops (mode := mode) (blk := blk) (a := a) (b := b) (x := x) (bound := bound) (st := st) I Q
    (fun i hi s hI => by
      have h := hstep i (by simpa using hi) s hI
      simpa using h)
    (by simpa using hbound) h0
  simpa using this

theorem builtinEnumTarget_rangeFind :
    builtinEnumTarget? "Range#find&" = some (enumFindM "Range" "find", true) := by
  with_unfolding_all rfl

theorem range_find_call {ms : Methods} {k : Nat} {lo up : Int} {x : Bool} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value}
    (hms : NoDef ms "Range#find&") (hc : c.blk = some ub) (hfuel : rangeLen lo up x < c.fuel)
    (hq : ∀ v ∈ rangeVals lo up x, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [v] s = (.ok (q v), s)) :
    table ms (k + 2) (blockName (methodKey "Range" "find")) [.range lo up x] c st =
      (.ok (((rangeVals lo up x).find? (fun v => (q v).truthy)).getD .nil), st) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_rangeFind, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumFindM, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumOptU, enumNeedBlockE]
  generalize hB : Expr.seq _ _ = B
  generalize hxs : rangeVals lo up x = xs at hq ⊢
  have hlen : xs.length < c.fuel := by rw [← hxs]; simpa using hfuel
  have key : ∃ S, denote (table ms (k+1)) B c { env := [(blockMarker, Value.bool true), (selfKey, Value.range lo up x)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (((rangeVals lo up x).find? (fun v => (q v).truthy)).getD .nil), S) ∧ S.out = st.out ∧ S.heap = st.heap ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, enumU, denoteArgs_nil,
      blockGivenM_run, blockMarker]
    rw [sendBlock_range]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let p : Value → Bool := fun x => (q x).truthy
    let ans : Value := (xs.find? p).getD .nil
    let E0 : Env := [("%r", Value.nil), ("%a", Value.nil), ("%u", Value.bool true), ("%block", Value.bool true),
      ("self", Value.range lo up x)]
    let I : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some .nil ∧ List.lookup blockMarker s.env = some (.bool true) ∧
      List.lookup "%x" s.env = none ∧ List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none ∧ (xs.take i).find? p = none
    let Q : Error → St → Prop := fun e s => e = .brk .nil ∧ s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some ans
    have hstep : ∀ i (hi : i < xs.length) s, I i s →
        (∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s') ∨
        (∃ e s', BK.run [xs[i]] c s = (.error e, s') ∧ Q e s') := by
      intro i hi s ⟨hsh, hso, hsf, hr, hm, hx, hy, hc', hnf⟩
      subst hBK
      have hm1 : List.lookup blockMarker (s.env.set "%x" xs[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hq' : ∀ e, ub [xs[i]] { s with env := e } = (.ok (q xs[i]), { s with env := e }) := fun e => hq _ hxi _ hsf hsh
      simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
        Env.lookup_set_self, yieldM, yieldO, hm1, hc, hq', var]
      by_cases hp : (q xs[i]).truthy = true
      · right
        simp only [hp, ite_true, breakM, RubyM.throw]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, hsh, hso, hsf, ?_⟩
        simp only [ans, p, find?_of_take_none hi hnf hp, restoreVars, hx, hy, hc', Option.getD_some]
        rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_set_self]
      · left
        have hp' : (q xs[i]).truthy = false := by simpa using hp
        simp only [hp', Bool.false_eq_true, ite_false]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, hsh, hso, hsf, ?_, ?_, ?_, ?_, ?_, find?_take_succ_none hi hnf hp'⟩ <;>
          simp only [restoreVars, hx, hy, hc']
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide),
            lookup_set_ne _ _ (by decide), hr]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide),
            lookup_set_ne _ _ (by decide), hm]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_self]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_self]
        · rw [lookup_filter_self]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
    rcases each_range_stops' (mode := c.mode) hxs I Q hstep hlen h0 with
      ⟨s', h, hsh, hso, hsf, hr, -, -, -, -, hnf⟩ | ⟨e, s', h, rfl, hsh, hso, hsf, hr⟩
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h]
      have hnone : xs.find? p = none := by simpa [List.take_of_length_le] using hnf
      simp only [p] at hnone
      simp [bindO, hr, hnone, hsh, hso, hsf, hxs]
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h]
      simp [bindO, brkResult, hr, hsh, hso, hsf, ans, p, hxs]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [h1]; cases st; simp_all

theorem builtinEnumTarget_rangeAny :
    builtinEnumTarget? "Range#any?&" = some (enumAnyM "Range", true) := by
  with_unfolding_all rfl

theorem range_any_call {ms : Methods} {k : Nat} {lo up : Int} {x : Bool} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value}
    (hms : NoDef ms "Range#any?&") (hc : c.blk = some ub) (hfuel : rangeLen lo up x < c.fuel)
    (hq : ∀ v ∈ rangeVals lo up x, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [v] s = (.ok (q v), s)) :
    table ms (k + 2) (blockName (methodKey "Range" "any?")) [.range lo up x] c st =
      (.ok (.bool ((rangeVals lo up x).any (fun v => (q v).truthy))), st) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_rangeAny, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumAnyM, enumPredM, enumPatCallE, enumCondE, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumOptU]
  generalize hB : Expr.seq _ _ = B
  generalize hxs : rangeVals lo up x = xs at hq ⊢
  have hlen : xs.length < c.fuel := by rw [← hxs]; simpa using hfuel
  have key : ∃ S, denote (table ms (k+1)) B c { env := [(blockMarker, Value.bool true), (selfKey, Value.range lo up x)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (.bool ((rangeVals lo up x).any (fun v => (q v).truthy))), S) ∧ S.out = st.out ∧ S.heap = st.heap ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, enumU, denoteArgs_nil,
      blockMarker]
    rw [sendBlock_range]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let p : Value → Bool := fun x => (q x).truthy
    let ans : Value := .bool (xs.any p)
    let E0 : Env := [("%r", Value.bool false), ("%a", Value.nil), ("%u", Value.bool true), ("%block", Value.bool true),
      ("self", Value.range lo up x)]
    let I : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some (.bool false) ∧ List.lookup blockMarker s.env = some (.bool true) ∧
      List.lookup "%x" s.env = none ∧ List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none ∧ (xs.take i).find? p = none
    let Q : Error → St → Prop := fun e s => e = .brk .nil ∧ s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some ans
    have hstep : ∀ i (hi : i < xs.length) s, I i s →
        (∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s') ∨
        (∃ e s', BK.run [xs[i]] c s = (.error e, s') ∧ Q e s') := by
      intro i hi s ⟨hsh, hso, hsf, hr, hm, hx, hy, hc', hnf⟩
      subst hBK
      have hm1 : List.lookup blockMarker (s.env.set "%x" xs[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hq' : ∀ e, ub [xs[i]] { s with env := e } = (.ok (q xs[i]), { s with env := e }) := fun e => hq _ hxi _ hsf hsh
      simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
        Env.lookup_set_self, yieldM, yieldO, hm1, hc, hq', var, blockGivenM_run]
      by_cases hp : (q xs[i]).truthy = true
      · right
        simp only [hp, ite_true, breakM, RubyM.throw]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, hsh, hso, hsf, ?_⟩
        have hany : xs.any p = true := List.any_eq_true.2 ⟨xs[i], hxi, hp⟩
        simp only [ans, hany, restoreVars, hx, hy, hc']
        rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_set_self]
      · left
        have hp' : (q xs[i]).truthy = false := by simpa using hp
        simp only [hp', Bool.false_eq_true, ite_false]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, hsh, hso, hsf, ?_, ?_, ?_, ?_, ?_, find?_take_succ_none hi hnf hp'⟩ <;>
          simp only [restoreVars, hx, hy, hc']
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide),
            lookup_set_ne _ _ (by decide), hr]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide),
            lookup_set_ne _ _ (by decide), hm]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_self]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_self]
        · rw [lookup_filter_self]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
    rcases each_range_stops' (mode := c.mode) hxs I Q hstep hlen h0 with
      ⟨s', h, hsh, hso, hsf, hr, -, -, -, -, hnf⟩ | ⟨e, s', h, rfl, hsh, hso, hsf, hr⟩
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h]
      have hnone : xs.find? p = none := by simpa [List.take_of_length_le] using hnf
      have hany : xs.any p = false := by
        rw [List.any_eq_false]; intro x hx; have := List.find?_eq_none.1 hnone x hx; simpa using this
      simp only [p] at hany
      simp [bindO, hr, hany, hsh, hso, hsf, hxs]
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h]
      simp [bindO, brkResult, hr, hsh, hso, hsf, ans, p, hxs]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [h1]; cases st; simp_all

/-! ## Hash: 組の配列を1つずつ渡す `%each_assoc` -/

instance : EnumBuiltin "Hash" enumAssocEach true := ⟨by decide, by decide⟩

theorem hashGet_append_left {h ys : Heap} {a : Nat} {es : List (Value × Value)} {d : Value} {n : Nat}
    (ha : hashGet h a = some (es, d, n)) : hashGet (h ++ ys) a = some (es, d, n) := by
  have hlt : a < h.length := by
    refine Nat.lt_of_not_le (fun hc => ?_); simp [hashGet, List.getElem?_eq_none hc] at ha
  simpa [hashGet, List.getElem?_append_left hlt] using ha

theorem arrGet_append_left {h ys : Heap} {b : Nat} {xs : List Value} (hb : arrGet h b = some xs) :
    arrGet (h ++ ys) b = some xs := by
  have hlt : b < h.length := by
    refine Nat.lt_of_not_le (fun hc => ?_); simp [arrGet, List.getElem?_eq_none hc] at hb
  simpa [arrGet, List.getElem?_append_left hlt] using hb

theorem hashIterSet_heap {st : St} {a : Nat} {es : List (Value × Value)} {d : Value} {n : Nat} {f : Nat → Nat}
    (ha : st.heap[a]? = some (.hash es d n)) : hashIterSet f a st = { st with heap := st.heap.set a (.hash es d (f n)) } := by
  simp [hashIterSet, ha, St.setHeap]

/-- `each` の数を1つ増やしたヒープの末尾に `ys` が伸びた状態から、数を1つ減らすと、元のヒープの末尾に `ys` が伸びたものになる。 -/
theorem hashIterSet_back_append {st s : St} {a : Nat} {es : List (Value × Value)} {d : Value} {n : Nat} {ys : Heap}
    (ha : st.heap[a]? = some (.hash es d n)) (hs : s.heap = (hashIterSet (· + 1) a st).heap ++ ys) :
    hashIterSet (· - 1) a s = { s with heap := st.heap ++ ys } := by
  have hlt : a < st.heap.length := (List.getElem?_eq_some_iff.1 ha).1
  rw [hashIterSet_heap ha] at hs
  have hsa : s.heap[a]? = some (.hash es d (n + 1)) := by
    rw [hs, List.getElem?_append_left (by simpa using hlt)]; simp [hlt]
  rw [hashIterSet_heap hsa]
  congr 1
  rw [hs, List.set_append_left _ _ (by simpa using hlt), List.set_set]
  simp only [Nat.add_sub_cancel]
  congr 1
  apply List.ext_getElem?
  intro i
  by_cases hi : i = a
  · subst hi; rw [List.getElem?_set_self hlt, ha]
  · simp [Ne.symm hi]

/-- `each` の数を変えても、配列の中身は変わらない（番地 `a` は Hash なので配列ではない）。 -/
theorem arrGet_hashIterSet {st : St} {a b : Nat} {f : Nat → Nat} {xs : List Value} (hb : arrGet st.heap b = some xs) :
    arrGet (hashIterSet f a st).heap b = some xs := by
  unfold hashIterSet
  split
  · rename_i es d n hh
    have hne : a ≠ b := by
      rintro rfl; simp [arrGet, hh] at hb
    simp [St.setHeap, arrGet, List.getElem?_set_ne hne] at hb ⊢; exact hb
  · exact hb

/-- **組の値が書き換わりうる Hash の `%each_assoc` の繰り返し**: 回数ははじめの組の数 `es.length` で決まり、`i` 回目は
そのときの Hash の `i` 番目の組を読む。不変条件 `I i` のもとで Hash の `i` 番目の組が `es[i]` なら（ブロックが前の回でまだ読んでいない
組の値を書き換えたときは、書き換えた値を `es` に入れておく）、各回は `es[i]` の新しい配列を渡す。 -/
theorem blockLoop_assoc_mut {blk : List Value → St → Outcome Value} {a : Nat} {es es0 : List (Value × Value)} {b : Bool}
    (I : Nat → St → Prop) (Q : Error → St → Prop) (hl0 : es0.length = es.length)
    (hh : ∀ i (hi : i < es.length) s, I i s →
      ∃ es' d m, hashGet s.heap a = some (es', d, m) ∧ es'.length = es.length ∧ es'[i]? = some es[i])
    (hstep : ∀ i (hi : i < es.length) s, I i s →
      (∃ v s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } = (.ok v, s') ∧
        I (i + 1) s') ∨
      (∃ e s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } = (.error e, s') ∧
        Q e s')) :
    ∀ n i s, es.length - i < n → i ≤ es.length → I i s →
      (∃ ws s', blockLoop (hashSkipW es0 a b (hashAssocBlk blk a)) (timesNext es.length) i n s = (.ok ws, s') ∧
        I es.length s') ∨
      (∃ e s', blockLoop (hashSkipW es0 a b (hashAssocBlk blk a)) (timesNext es.length) i n s = (.error e, s') ∧
        Q e s') := by
  intro n
  induction n with
  | zero => intro i s h; omega
  | succ n ih =>
    intro i s hn hi hI
    by_cases hlt : i < es.length
    · obtain ⟨es', d, m, hb, hel, hei⟩ := hh i hlt s hI
      have he : hashEntry? a [.int i] s = some es[i] := by
        simp [hashEntry?, hb, hei]
      have hx : hashSkipW es0 a b (hashAssocBlk blk a) [.int i] s =
          blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } := by
        simp only [hashSkipW, hashSkipArg, hb, hel, hl0, if_true]
        simp only [hashAssocBlk, he, allocO, bindO]
      rcases hstep i hlt s hI with ⟨v, s1, h1, hI1⟩ | ⟨e, s1, h1, hQ⟩
      · rcases ih (i + 1) s1 (by omega) (by omega) hI1 with ⟨ws, s2, h2, hI2⟩ | ⟨e, s2, h2, hQ⟩
        · exact .inl ⟨v :: ws, s2, by simp [blockLoop, timesNext, hlt, hx, h1, h2], hI2⟩
        · exact .inr ⟨e, s2, by simp [blockLoop, timesNext, hlt, hx, h1, h2], hQ⟩
      · exact .inr ⟨e, s1, by simp [blockLoop, timesNext, hlt, hx, h1], hQ⟩
    · have hi' : i = es.length := by omega
      subst hi'
      exact .inl ⟨[], s, by simp [blockLoop, timesNext], hI⟩

theorem blockLoop_assoc_stops {blk : List Value → St → Outcome Value} {a : Nat} {es : List (Value × Value)} {d : Value} {m : Nat}
    {b : Bool}
    (I : Nat → St → Prop) (Q : Error → St → Prop) (hh : ∀ i s, I i s → hashGet s.heap a = some (es, d, m))
    (hstep : ∀ i (hi : i < es.length) s, I i s →
      (∃ v s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } = (.ok v, s') ∧
        I (i + 1) s') ∨
      (∃ e s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } = (.error e, s') ∧
        Q e s')) :
    ∀ n i s, es.length - i < n → i ≤ es.length → I i s →
      (∃ ws s', blockLoop (hashSkipW es a b (hashAssocBlk blk a)) (timesNext es.length) i n s = (.ok ws, s') ∧
        I es.length s') ∨
      (∃ e s', blockLoop (hashSkipW es a b (hashAssocBlk blk a)) (timesNext es.length) i n s = (.error e, s') ∧ Q e s') :=
  blockLoop_assoc_mut I Q rfl (fun i hi s hI => ⟨es, d, m, hh i s hI, rfl, List.getElem?_eq_getElem hi⟩) hstep

/-- **組の値が書き換わりうる Hash の `%each_assoc`**: はじめの Hash の組 `es0` と同じ数の組の列 `es` について、
`blockLoop_assoc_mut` の条件のもとで、`each_assoc_stops` と同じ形で終わる。 -/
theorem each_assoc_mut {blk : List Value → St → Outcome Value} {a : Nat} {es0 es : List (Value × Value)} {d : Value} {m : Nat}
    {bound : Nat} {st : St} (I : Nat → St → Prop) (Q : Error → St → Prop) (h0 : hashGet st.heap a = some (es0, d, m))
    (hlen : es0.length = es.length)
    (hh : ∀ i (hi : i < es.length) s, I i s →
      ∃ es' d m, hashGet s.heap a = some (es', d, m) ∧ es'.length = es.length ∧ es'[i]? = some es[i])
    (hstep : ∀ i (hi : i < es.length) s, I i s →
      (∃ v s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } = (.ok v, s') ∧
        I (i + 1) s') ∨
      (∃ e s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } = (.error e, s') ∧
        Q e s'))
    (hbound : es.length < bound) (hI0 : I 0 (hashIterSet (· + 1) a st)) :
    (∃ s', blockSendO mode blk bound (.ref "Hash" a) enumAssocEach [] st = (.ok (.ref "Hash" a), hashIterSet (· - 1) a s') ∧
      I es.length s') ∨
    (∃ e s', blockSendO mode blk bound (.ref "Hash" a) enumAssocEach [] st = (brkResult e, hashIterSet (· - 1) a s') ∧
      Q e s') := by
  rcases blockLoop_assoc_mut (es0 := es0) (b := false) I Q hlen hh hstep bound 0 _ (by omega) (by omega) hI0 with ⟨ws, s', h, hI⟩ | ⟨e, s', h, hQ⟩
  · exact .inl ⟨s', by simp [blockSendO, enumAssocEach, hashIterO, h0, hlen, h], hI⟩
  · refine .inr ⟨e, s', ?_, hQ⟩
    simp only [blockSendO, enumAssocEach, hashIterO, h0, hlen, h]
    cases e <;> rfl

/-- **途中で止まりうる Hash の `%each_assoc`**（Hash の Enumerable の本体の `each`）: 始める前に `each` の数を1つ増やし、
組ごとに新しい配列 `[k, v]` をヒープの末尾に作ってブロックに渡す。終わったら（`break` で抜けても）数を1つ減らす。 -/
theorem each_assoc_stops {blk : List Value → St → Outcome Value} {a : Nat} {es : List (Value × Value)} {d : Value} {m : Nat}
    {bound : Nat} {st : St} (I : Nat → St → Prop) (Q : Error → St → Prop) (h0 : hashGet st.heap a = some (es, d, m))
    (hh : ∀ i s, I i s → hashGet s.heap a = some (es, d, m + 1))
    (hstep : ∀ i (hi : i < es.length) s, I i s →
      (∃ v s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } = (.ok v, s') ∧
        I (i + 1) s') ∨
      (∃ e s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } = (.error e, s') ∧
        Q e s'))
    (hbound : es.length < bound) (hI0 : I 0 (hashIterSet (· + 1) a st)) :
    (∃ s', blockSendO mode blk bound (.ref "Hash" a) enumAssocEach [] st = (.ok (.ref "Hash" a), hashIterSet (· - 1) a s') ∧
      I es.length s') ∨
    (∃ e s', blockSendO mode blk bound (.ref "Hash" a) enumAssocEach [] st = (brkResult e, hashIterSet (· - 1) a s') ∧
      Q e s') :=
  each_assoc_mut I Q h0 rfl (fun i hi s hI => ⟨es, d, m + 1, hh i s hI, rfl, List.getElem?_eq_getElem hi⟩) hstep hbound hI0

/-- Hash の `find` の値: 見つけた組 `(k, v)` があれば、ヒープ `h` の配列 `[k, v]` を指す。なければ nil。 -/
def HashFound : Option (Value × Value) → Value → Heap → Prop
  | some (k, v), r, h => ∃ b, r = .ref "Array" b ∧ arrGet h b = some [k, v]
  | none, r, _ => r = .nil

theorem heap_of_hashGet {h : Heap} {a : Nat} {es : List (Value × Value)} {d : Value} {n : Nat}
    (ha : hashGet h a = some (es, d, n)) : h[a]? = some (.hash es d n) := by
  unfold hashGet at ha
  split at ha
  · rename_i es' d' n' h'; simp only [Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨rfl, rfl, rfl⟩ := ha; exact h'
  · simp at ha

theorem builtinEnumTarget_hashFind :
    builtinEnumTarget? "Hash#find&" = some ({ enumFindM "Hash" "find" with body := (enumFindM "Hash" "find").body.assocEach }, true) := by
  with_unfolding_all rfl

theorem hash_find_call {ms : Methods} {k a : Nat} {es : List (Value × Value)} {d : Value} {n : Nat} {c : Ctx} {st : St} {ub : Blk}
    {q : Value → Value → Value}
    (hms : NoDef ms "Hash#find&") (hc : c.blk = some ub) (ha : hashGet st.heap a = some (es, d, n)) (hfuel : es.length < c.fuel)
    (hq : ∀ kv ∈ es, ∀ b s, s.frames = st.frames → arrGet s.heap b = some [kv.1, kv.2] →
      ub [.ref "Array" b] s = (.ok (q kv.1 kv.2), s)) :
    ∃ r ys, table ms (k + 2) (blockName (methodKey "Hash" "find")) [.ref "Hash" a] c st = (.ok r, { st with heap := st.heap ++ ys }) ∧
      HashFound (es.find? (fun kv => (q kv.1 kv.2).truthy)) r (st.heap ++ ys) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hA := heap_of_hashGet ha
  have hlt : a < st.heap.length := (List.getElem?_eq_some_iff.1 hA).1
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_hashFind, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumFindM, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumOptU, enumNeedBlockE, Expr.assocEach]
  generalize hB : Expr.seq _ _ = B
  let p : Value × Value → Bool := fun kv => (q kv.1 kv.2).truthy
  let H1 : Heap := st.heap.set a (.hash es d (n + 1))
  have hH1 : hashGet H1 a = some (es, d, n + 1) := by simp [H1, hashGet, hlt]
  have key : ∃ r ys S, denote (table ms (k+1)) B c { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Hash" a)], out := st.out, heap := st.heap, frames := st.frames } = (.ok r, S) ∧ S.out = st.out ∧ S.heap = st.heap ++ ys ∧ S.frames = st.frames ∧
      HashFound (es.find? p) r (st.heap ++ ys) := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, enumU, denoteArgs_nil,
      blockGivenM_run, blockMarker]
    rw [sendBlock_hash]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let E0 : Env := [("%r", Value.nil), ("%a", Value.nil), ("%u", Value.bool true), ("%block", Value.bool true),
      ("self", Value.ref "Hash" a)]
    let I : Nat → St → Prop := fun i s => (∃ ys, s.heap = H1 ++ ys) ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some .nil ∧ List.lookup blockMarker s.env = some (.bool true) ∧
      List.lookup "%x" s.env = none ∧ List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none ∧ (es.take i).find? p = none
    let Q : Error → St → Prop := fun e s => e = .brk .nil ∧ (∃ ys, s.heap = H1 ++ ys) ∧ s.out = st.out ∧ s.frames = st.frames ∧
      ∃ kv b, es.find? p = some kv ∧ List.lookup "%r" s.env = some (.ref "Array" b) ∧ arrGet s.heap b = some [kv.1, kv.2]
    have hstep : ∀ i (hi : i < es.length) s, I i s →
        (∃ v s', BK.run [.ref "Array" s.heap.length] c { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } = (.ok v, s') ∧
          I (i + 1) s') ∨
        (∃ e s', BK.run [.ref "Array" s.heap.length] c { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } = (.error e, s') ∧
          Q e s') := by
      intro i hi s ⟨⟨ys, hsh⟩, hso, hsf, hr, hm, hx, hy, hc', hnf⟩
      subst hBK
      have hm1 : List.lookup blockMarker (s.env.set "%x" (.ref "Array" s.heap.length)) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hxi : es[i] ∈ es := List.getElem_mem hi
      have hq' : ∀ e, ub [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]], env := e } =
          (.ok (q es[i].1 es[i].2), { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]], env := e }) :=
        fun e => hq _ hxi _ _ hsf (arrGet_append_self _ _)
      simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
        Env.lookup_set_self, yieldM, yieldO, hm1, hc, hq', var]
      by_cases hp : (q es[i].1 es[i].2).truthy = true
      · right
        simp only [hp, ite_true, breakM, RubyM.throw]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, ⟨ys ++ [.arr [es[i].1, es[i].2]], by simp [hsh]⟩, hso, hsf, es[i], s.heap.length,
          find?_of_take_none (p := p) hi hnf hp, ?_, by simp⟩
        simp only [restoreVars, hx, hy, hc']
        rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_set_self]
      · left
        have hp' : (q es[i].1 es[i].2).truthy = false := by simpa using hp
        simp only [hp', Bool.false_eq_true, ite_false]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, ⟨ys ++ [.arr [es[i].1, es[i].2]], by simp [hsh]⟩, hso, hsf, ?_, ?_, ?_, ?_, ?_,
          find?_take_succ_none (p := p) hi hnf hp'⟩ <;>
          simp only [restoreVars, hx, hy, hc']
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide),
            lookup_set_ne _ _ (by decide), hr]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide),
            lookup_set_ne _ _ (by decide), hm]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_self]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_self]
        · rw [lookup_filter_self]
    have hS0 : hashIterSet (· + 1) a { env := E0, out := st.out, heap := st.heap, frames := st.frames } =
        { env := E0, out := st.out, heap := H1, frames := st.frames } := by
      rw [hashIterSet_heap (st := { env := E0, out := st.out, heap := st.heap, frames := st.frames }) hA]
    have h0 : I 0 (hashIterSet (· + 1) a { env := E0, out := st.out, heap := st.heap, frames := st.frames }) := by
      rw [hS0]; exact ⟨⟨[], by simp⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
    have hback : ∀ s' ys, s'.heap = H1 ++ ys → hashIterSet (· - 1) a s' = { s' with heap := st.heap ++ ys } := fun s' ys h =>
      hashIterSet_back_append (st := { env := E0, out := st.out, heap := st.heap, frames := st.frames }) hA
        (by rw [hS0]; exact h)
    rcases each_assoc_stops (mode := c.mode) (st := { env := E0, out := st.out, heap := st.heap, frames := st.frames }) I Q ha
      (fun i s hI => by obtain ⟨ys, hys⟩ := hI.1; rw [hys]; exact hashGet_append_left hH1) hstep hfuel h0 with
      ⟨s', h, ⟨ys, hsh⟩, hso, hsf, hr, -, -, -, -, hnf⟩ | ⟨e, s', h, rfl, ⟨ys, hsh⟩, hso, hsf, kv, b, hkv, hr, hb⟩
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h, hback s' ys hsh]
      have hnone : es.find? p = none := by simpa [List.take_of_length_le] using hnf
      refine ⟨.nil, ys, { s' with heap := st.heap ++ ys }, ?_, hso, rfl, hsf, by simp only [hnone, HashFound]⟩
      simp [bindO, hr]
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h, hback s' ys hsh]
      refine ⟨.ref "Array" b, ys, { s' with heap := st.heap ++ ys }, ?_, hso, rfl, hsf, ?_⟩
      · simp [bindO, brkResult, hr]
      · obtain ⟨k', v'⟩ := kv
        simp only [hkv, HashFound]
        refine ⟨b, rfl, ?_⟩
        have := arrGet_hashIterSet (f := (· - 1)) (a := a) hb
        rw [hback s' ys hsh] at this
        exact this
  obtain ⟨r, ys, S, h1, h2, h3, h4, h5⟩ := key
  refine ⟨r, ys, ?_, h5⟩
  rw [h1]; cases st; cases S; simp_all

theorem builtinEnumTarget_hashAny :
    builtinEnumTarget? "Hash#any?&" = some ({ enumAnyM "Hash" with body := (enumAnyM "Hash").body.assocEach }, true) := by
  with_unfolding_all rfl

/-- **組み込みの Hash の `any?`（ブロックつき）**: ブロックが組 `[k, v]` の配列について状態を変えずに `q k v` を返すなら、
`any?` は `q k v` が真になる組があるかを返す。状態はヒープの末尾が伸びる（組の配列）だけ。 -/
theorem hash_any_call {ms : Methods} {k a : Nat} {es : List (Value × Value)} {d : Value} {n : Nat} {c : Ctx} {st : St} {ub : Blk}
    {q : Value → Value → Value}
    (hms : NoDef ms "Hash#any?&") (hc : c.blk = some ub) (ha : hashGet st.heap a = some (es, d, n)) (hfuel : es.length < c.fuel)
    (hq : ∀ kv ∈ es, ∀ b s, s.frames = st.frames → arrGet s.heap b = some [kv.1, kv.2] →
      ub [.ref "Array" b] s = (.ok (q kv.1 kv.2), s)) :
    ∃ ys, table ms (k + 2) (blockName (methodKey "Hash" "any?")) [.ref "Hash" a] c st =
      (.ok (.bool (es.any (fun kv => (q kv.1 kv.2).truthy))), { st with heap := st.heap ++ ys }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hA := heap_of_hashGet ha
  have hlt : a < st.heap.length := (List.getElem?_eq_some_iff.1 hA).1
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_hashAny, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumAnyM, enumPredM, enumPatCallE, enumCondE, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE,
    enumEachE, defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumOptU, Expr.assocEach]
  generalize hB : Expr.seq _ _ = B
  let p : Value × Value → Bool := fun kv => (q kv.1 kv.2).truthy
  let H1 : Heap := st.heap.set a (.hash es d (n + 1))
  have hH1 : hashGet H1 a = some (es, d, n + 1) := by simp [H1, hashGet, hlt]
  have key : ∃ ys S, denote (table ms (k+1)) B c { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Hash" a)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (.bool (es.any p)), S) ∧ S.out = st.out ∧ S.heap = st.heap ++ ys ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, enumU, denoteArgs_nil,
      blockMarker]
    rw [sendBlock_hash]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let E0 : Env := [("%r", Value.bool false), ("%a", Value.nil), ("%u", Value.bool true), ("%block", Value.bool true),
      ("self", Value.ref "Hash" a)]
    let I : Nat → St → Prop := fun i s => (∃ ys, s.heap = H1 ++ ys) ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some (.bool false) ∧ List.lookup blockMarker s.env = some (.bool true) ∧
      List.lookup "%x" s.env = none ∧ List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none ∧ (es.take i).find? p = none
    let Q : Error → St → Prop := fun e s => e = .brk .nil ∧ (∃ ys, s.heap = H1 ++ ys) ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some (.bool (es.any p))
    have hstep : ∀ i (hi : i < es.length) s, I i s →
        (∃ v s', BK.run [.ref "Array" s.heap.length] c { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } = (.ok v, s') ∧
          I (i + 1) s') ∨
        (∃ e s', BK.run [.ref "Array" s.heap.length] c { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } = (.error e, s') ∧
          Q e s') := by
      intro i hi s ⟨⟨ys, hsh⟩, hso, hsf, hr, hm, hx, hy, hc', hnf⟩
      subst hBK
      have hm1 : List.lookup blockMarker (s.env.set "%x" (.ref "Array" s.heap.length)) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hxi : es[i] ∈ es := List.getElem_mem hi
      have hq' : ∀ e, ub [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]], env := e } =
          (.ok (q es[i].1 es[i].2), { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]], env := e }) :=
        fun e => hq _ hxi _ _ hsf (arrGet_append_self _ _)
      simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
        Env.lookup_set_self, yieldM, yieldO, hm1, hc, hq', var, blockGivenM_run]
      by_cases hp : (q es[i].1 es[i].2).truthy = true
      · right
        simp only [hp, ite_true, breakM, RubyM.throw]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, ⟨ys ++ [.arr [es[i].1, es[i].2]], by simp [hsh]⟩, hso, hsf, ?_⟩
        have hany : es.any p = true := List.any_eq_true.2 ⟨es[i], hxi, hp⟩
        simp only [hany, restoreVars, hx, hy, hc']
        rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_set_self]
      · left
        have hp' : (q es[i].1 es[i].2).truthy = false := by simpa using hp
        simp only [hp', Bool.false_eq_true, ite_false]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, ⟨ys ++ [.arr [es[i].1, es[i].2]], by simp [hsh]⟩, hso, hsf, ?_, ?_, ?_, ?_, ?_,
          find?_take_succ_none (p := p) hi hnf hp'⟩ <;>
          simp only [restoreVars, hx, hy, hc']
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide),
            lookup_set_ne _ _ (by decide), hr]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide),
            lookup_set_ne _ _ (by decide), hm]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_self]
        · rw [lookup_filter_ne _ (by decide), lookup_filter_self]
        · rw [lookup_filter_self]
    have hS0 : hashIterSet (· + 1) a { env := E0, out := st.out, heap := st.heap, frames := st.frames } =
        { env := E0, out := st.out, heap := H1, frames := st.frames } := by
      rw [hashIterSet_heap (st := { env := E0, out := st.out, heap := st.heap, frames := st.frames }) hA]
    have h0 : I 0 (hashIterSet (· + 1) a { env := E0, out := st.out, heap := st.heap, frames := st.frames }) := by
      rw [hS0]; exact ⟨⟨[], by simp⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
    have hback : ∀ s' ys, s'.heap = H1 ++ ys → hashIterSet (· - 1) a s' = { s' with heap := st.heap ++ ys } := fun s' ys h =>
      hashIterSet_back_append (st := { env := E0, out := st.out, heap := st.heap, frames := st.frames }) hA
        (by rw [hS0]; exact h)
    rcases each_assoc_stops (mode := c.mode) (st := { env := E0, out := st.out, heap := st.heap, frames := st.frames }) I Q ha
      (fun i s hI => by obtain ⟨ys, hys⟩ := hI.1; rw [hys]; exact hashGet_append_left hH1) hstep hfuel h0 with
      ⟨s', h, ⟨ys, hsh⟩, hso, hsf, hr, -, -, -, -, hnf⟩ | ⟨e, s', h, rfl, ⟨ys, hsh⟩, hso, hsf, hr⟩
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h, hback s' ys hsh]
      have hnone : es.find? p = none := by simpa [List.take_of_length_le] using hnf
      have hany : es.any p = false := by
        rw [List.any_eq_false]; intro x hx; have := List.find?_eq_none.1 hnone x hx; simpa using this
      refine ⟨ys, { s' with heap := st.heap ++ ys }, ?_, hso, rfl, hsf⟩
      simp [bindO, hr, hany]
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h, hback s' ys hsh]
      refine ⟨ys, { s' with heap := st.heap ++ ys }, ?_, hso, rfl, hsf⟩
      simp [bindO, brkResult, hr]
  obtain ⟨ys, S, h1, h2, h3, h4⟩ := key
  refine ⟨ys, ?_⟩
  rw [h1]; cases st; cases S; simp_all [p]

end SpinelSem
