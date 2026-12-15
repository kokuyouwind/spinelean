import SpinelSem.ArrFindLemmas
import SpinelSem.EnumMoreLemmas
import SpinelSem.NumMixLemmas
import SpinelSem.RangeHashWhileLemmas

/-!
# 組み込みの Array の `filter_map`・`one?`・`grep`・`grep_v`（状態を変えないブロックとパターン）の一般の仕様

docs/decisions/2026-12-15-enumerable-defs-more.md。Spinel の builtins/enumerable.rb の定義と比べるために、組み込みの
Enumerable の本体（`builtinEnumTable` の `Array#filter_map` など）が動かすメソッドの結果を具体的に書く。

- `arr_filter_map_call`: ブロックの値 `q x` のうち真のものを集めた新しい配列
- `arr_one_call`: `q x` が真の要素がちょうど1つか（2つ目で `break`）
- `arr_grep_call`・`arr_grep_v_call`（とブロックつきの `_blk_`）: `pat === x` の値 `g x` が真（`grep_v` は偽）の要素
  （ブロックつきはその `q x`）を集めた新しい配列。`===` は状態を変えずにどの呼び出し先でも同じ値を返すことを前提にする
-/

namespace SpinelSem

theorem filter_take_succ' (p : Value → Bool) (ys : List Value) {i : Nat} (hi : i < ys.length) :
    (ys.take (i + 1)).filter p = (ys.take i).filter p ++ (if p ys[i] then [ys[i]] else []) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.filter_append]
  by_cases h : p ys[i] <;> simp [h]

theorem countP_take_succ (p : Value → Bool) (ys : List Value) {i : Nat} (hi : i < ys.length) :
    (ys.take (i + 1)).countP p = (ys.take i).countP p + (if p ys[i] then 1 else 0) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.countP_append]
  by_cases h : p ys[i] <;> simp [h]

theorem arrGet_last (h : Heap) (L : List Value) : arrGet (h ++ [.arr L]) h.length = some L := by simp [arrGet]

theorem builtinEnumTarget_arrFilterMap :
    builtinEnumTarget? "Array#filter_map&" = some (enumrWrapM "Array" (enumMethod "Array" "filter_map" [] [] (enumNeedBlockE "filter_map"
     (enumFoldE (.arr []) (.seq (.assign enumY (.yield [.var enumX])) (.ite (.var enumY) (enumPushE enumR (.var enumY)) .nil))))), true) := by
  with_unfolding_all rfl

/-- **組み込みの Array の `filter_map`**: ブロックが状態を変えずに `q x` を返すなら、`q x` のうち真のものを集めた新しい配列を
ヒープの末尾に置いて返す。 -/
theorem arr_filter_map_call {ms : Methods} {k b : Nat} {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value}
    (hms : NoDef ms "Array#filter_map&") (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → ub [x] s = (.ok (q x), s)) :
    table ms (k + 2) (blockName (methodKey "Array" "filter_map")) [.ref "Array" b] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr ((xs.map q).filter Value.truthy)] }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrFilterMap, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumrWrapM, enumrWrapNames, Expr.withEnumr, methodKey, List.find?, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE, enumNeedBlockE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumPushE]
  let H := st.heap.length
  have hbl := arrGet_lt ha
  generalize hB : Expr.seq _ _ = B
  have key : ∃ S, denote (table ms (k+1)) B c { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Array" b)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (.ref "Array" H), S) ∧ S.out = st.out ∧ S.heap = st.heap ++ [.arr ((xs.map q).filter Value.truthy)] ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, denoteArgs_nil,
      blockMarker, blockGivenM_run, arrLit, allocO]
    rw [sendBlock_array]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let E0 : Env := [("%r", Value.ref "Array" H), ("%block", Value.bool true), ("self", Value.ref "Array" b)]
    let I : Nat → St → Prop := fun i s =>
      s.heap = st.heap ++ [.arr (((xs.map q).take i).filter Value.truthy)] ∧ s.out = st.out ∧
      s.frames = st.frames ∧ List.lookup "%r" s.env = some (.ref "Array" H) ∧
      List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "%x" s.env = none ∧
      List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none
    have hstep : ∀ i (hi : i < xs.length) s, I i s → ∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s' := by
      intro i hi s ⟨hsh, hso, hsf, hr, hm, hx, hy, hcv⟩
      subst hBK
      obtain ⟨se, so, sh, sf⟩ := s
      dsimp only at hsh hso hsf hr hm hx hy hcv
      subst hsh hso hsf
      have hm1 : List.lookup blockMarker (se.set "%x" xs[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hr1 : List.lookup "%r" ((se.set "%x" xs[i]).set "%y" (q xs[i])) = some (.ref "Array" H) := by
        rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hr
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hq' : ∀ e, ub [xs[i]] ⟨e, st.out, st.heap ++ [.arr (((xs.map q).take i).filter Value.truthy)], st.frames⟩ =
          (.ok (q xs[i]), ⟨e, st.out, st.heap ++ [.arr (((xs.map q).take i).filter Value.truthy)], st.frames⟩) :=
        fun e => hq _ hxi _ rfl
      have hpR : ∀ E, dispatch (table ms (k + 1)) (.ref "Array" H) "<<" [q xs[i]] c
          ⟨E, st.out, st.heap ++ [.arr (((xs.map q).take i).filter Value.truthy)], st.frames⟩ =
          (.ok (.ref "Array" H), ⟨E, st.out, st.heap ++ [.arr (((xs.map q).take i).filter Value.truthy ++ [q xs[i]])], st.frames⟩) := by
        intro E; rw [dispatch_array, arr_shovel_run rfl (arrGet_last _ _)]; simp only [St.setHeap, H, heap_set_last]
      have hfp : ((xs.map q).take (i + 1)).filter Value.truthy =
          ((xs.map q).take i).filter Value.truthy ++ (if (q xs[i]).truthy then [q xs[i]] else []) := by
        rw [take_succ_snoc (by simpa using hi), List.filter_append]
        by_cases h : (q xs[i]).truthy <;> simp [h]
      cases hp : (q xs[i]).truthy <;>
        simp [Block.run, blockM, blockO, bindParams, rubym, yieldM, yieldO, hm1, hc, hq', var, env_lookup_eq, lookup_set_self,
          hr1, hp, hpR, handleO, excO, enumX, enumY, cmpVar, denote, denoteArgs_cons, denoteArgs_nil] <;>
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first
        | (dsimp only; rw [hfp]; simp [hp]; done)
        | (dsimp only; simp only [restoreVars, hx, hy, hcv, lookup_filter_ite, lookup_set_ite]; simp [hr]; done)
        | (dsimp only; simp only [restoreVars, hx, hy, hcv, lookup_filter_ite, lookup_set_ite]; simp; done)
        | (dsimp only; simp only [restoreVars, hx, hy, hcv, lookup_filter_ite, lookup_set_ite]; simp [blockMarker] at hm ⊢; exact hm)
        | trace_state
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.arr []], frames := st.frames } :=
      ⟨by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s', h, hsh, hso, hsf, hr, -⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by show arrGet _ b = _; rw [hI.1]; simpa [arrGet, List.getElem?_append_left hbl] using ha) hstep hfuel h0
    simp only [Block.run] at h ⊢
    simp only [E0] at h
    rw [h]
    simp [bindO, hr, hsh, hso, hsf, List.take_of_length_le, H, denoteArgs_cons, denoteArgs_nil, denote, rubym, var, env_lookup_eq]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  simp [denote, rubym, blockGivenM_run, Env.lookup, List.lookup, blockMarker, selfKey] at h1 ⊢
  have hpr : (enumrNewE "filter_map" Expr.nil).hasProcRet = false := by decide
  rw [h1]; cases st; simp_all [H]

theorem countP_take_le_one {p : Value → Bool} {xs : List Value} {i : Nat} (h2 : 2 ≤ (xs.take i).countP p) :
    (xs.countP p == 1) = false := by
  have : (xs.take i).countP p ≤ xs.countP p := (List.take_sublist i xs).countP_le
  simp; omega

theorem builtinEnumTarget_arrOne :
    builtinEnumTarget? "Array#one?&" = some (enumOneM "Array" (enumPatCallE "one?"), true) := by
  with_unfolding_all rfl

/-- **組み込みの Array の `one?`（ブロックつき）**: ブロックが状態を変えずに `q x` を返すなら、`q x` が真の要素がちょうど1つかを返し、
状態を変えない（2つ目が見つかったところで `break` する）。 -/
theorem arr_one_call {ms : Methods} {k b : Nat} {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value}
    (hms : NoDef ms "Array#one?&") (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [x] s = (.ok (q x), s)) :
    table ms (k + 2) (blockName (methodKey "Array" "one?")) [.ref "Array" b] c st =
      (.ok (.bool (xs.countP (fun x => (q x).truthy) == 1)), st) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrOne, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumOneM, enumPatCallE, enumCondE, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumOptU]
  let p : Value → Bool := fun x => (q x).truthy
  generalize hB : Expr.seq _ _ = B
  have key : ∃ S, denote (table ms (k+1)) B c { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Array" b)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (.bool (xs.countP p == 1)), S) ∧ S.out = st.out ∧ S.heap = st.heap ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, enumU, denoteArgs_nil,
      blockMarker]
    rw [sendBlock_array]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let E0 : Env := [("%r", Value.bool false), ("%a", Value.nil), ("%u", Value.bool true), ("%block", Value.bool true),
      ("self", Value.ref "Array" b)]
    let I : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some (.bool ((xs.take i).countP p == 1)) ∧ (xs.take i).countP p ≤ 1 ∧
      List.lookup blockMarker s.env = some (.bool true) ∧
      List.lookup "%x" s.env = none ∧ List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none
    let Q : Error → St → Prop := fun e s => e = .brk .nil ∧ s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some (.bool false) ∧ (xs.countP p == 1) = false
    have hstep : ∀ i (hi : i < xs.length) s, I i s →
        (∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s') ∨
        (∃ e s', BK.run [xs[i]] c s = (.error e, s') ∧ Q e s') := by
      intro i hi s ⟨hsh, hso, hsf, hr, hle, hm, hx, hy, hc'⟩
      subst hBK
      have hm1 : List.lookup blockMarker (s.env.set "%x" xs[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hr1 : List.lookup "%r" (s.env.set "%x" xs[i]) = some (.bool ((xs.take i).countP p == 1)) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hr
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hq' : ∀ e, ub [xs[i]] { s with env := e } = (.ok (q xs[i]), { s with env := e }) := fun e => hq _ hxi _ hsf hsh
      have hc1 := countP_take_succ p xs hi
      have hrE : s.env.lookup "%r" = .bool ((xs.take i).countP p == 1) := by simp [Env.lookup, hr]
      cases hp : (q xs[i]).truthy <;> have hpi : p xs[i] = (q xs[i]).truthy := rfl <;> rw [hp] at hpi
      · left
        simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
          Env.lookup_set_self, yieldM, yieldO, hm1, hc, hq', var, blockGivenM_run, hp, handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, hsh, hso, hsf, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          try simp only [restoreVars, hx, hy, hc', lookup_filter_ite, lookup_set_ite]
        · simp [hr, hc1, hpi]
        · rw [hc1, hpi]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
        · simp [blockMarker] at hm ⊢; exact hm
        all_goals simp
      · rcases Nat.lt_or_ge ((xs.take i).countP p) 1 with h0 | h1
        · left
          have hz : (xs.take i).countP p = 0 := by omega
          simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
            Env.lookup_set_self, yieldM, yieldO, hm1, hc, hq', var, blockGivenM_run, hp, handleO, excO, hrE, hz]
          refine ⟨_, _, ⟨rfl, rfl⟩, hsh, hso, hsf, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            try simp only [restoreVars, hx, hy, hc', lookup_filter_ite, lookup_set_ite]
          · simp [hc1, hpi, hz]
          · rw [hc1, hpi, hz]; simp
          · simp [blockMarker] at hm ⊢; exact hm
          all_goals simp
        · right
          have hz : (xs.take i).countP p = 1 := by omega
          simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
            Env.lookup_set_self, yieldM, yieldO, hm1, hc, hq', var, blockGivenM_run, hp, handleO, excO, hrE, hz, breakM, RubyM.throw]
          refine ⟨_, _, ⟨rfl, rfl⟩, rfl, hsh, hso, hsf, ?_, countP_take_le_one (i := i + 1) (by rw [hc1, hpi, hz]; simp)⟩
          simp only [restoreVars, hx, hy, hc', lookup_filter_ite, lookup_set_ite]; simp
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, by simp [E0], by simp, rfl, rfl, rfl, rfl⟩
    rcases each_arr_stops (mode := c.mode) I Q (fun i s hI => by rw [hI.1]; exact ha) hstep hfuel h0 with
      ⟨s', h, hsh, hso, hsf, hr, -⟩ | ⟨e, s', h, rfl, hsh, hso, hsf, hr, hne⟩
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h]
      simp [bindO, hr, hsh, hso, hsf, List.take_of_length_le]
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h]
      simp [bindO, brkResult, hr, hsh, hso, hsf, hne]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [h1]; cases st; simp_all [p]

theorem builtinEnumTarget_arrGrep :
    builtinEnumTarget? "Array#grep" = some (enumGrepM "Array" "grep" true (.send (.var cmpA) "===" [.var enumX]), false) := by
  with_unfolding_all rfl

/-- **組み込みの Array の `grep(pat)`（ブロックなし）**: `pat === x` が状態を変えずに `g x` を返すなら、`g x` が真の要素を集めた
新しい配列をヒープの末尾に置いて返す。 -/
theorem arr_grep_call {ms : Methods} {k b : Nat} {xs : List Value} {pat : Value} {g : Value → Value} {c : Ctx} {st : St}
    (hms : NoDef ms "Array#grep") (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hpat : ∀ x ∈ xs, ∀ (call : Callee) s, dispatch call pat "===" [x] c s = (.ok (g x), s)) :
    table ms (k + 1) (methodKey "Array" "grep") [.ref "Array" b, pat] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (xs.filter (fun x => (g x).truthy))] }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrGrep, invokeBuiltinO, invokeDefO, Methods.find?]
  simp [enumGrepM, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumPushE]
  let H := st.heap.length
  let p : Value → Bool := fun x => (g x).truthy
  have hbl := arrGet_lt ha
  generalize hB : Expr.seq _ _ = B
  have key : ∃ S, denote (table ms k) B c { env := [(selfKey, Value.ref "Array" b), (cmpA, pat)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (.ref "Array" H), S) ∧ S.out = st.out ∧ S.heap = st.heap ++ [.arr (xs.filter p)] ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, denoteArgs_nil,
      blockMarker, blockGivenM_run, arrLit, allocO]
    rw [sendBlock_array]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let E0 : Env := [("%r", Value.ref "Array" H), ("self", Value.ref "Array" b), ("%a", pat)]
    let I : Nat → St → Prop := fun i s =>
      s.heap = st.heap ++ [.arr ((xs.take i).filter p)] ∧ s.out = st.out ∧
      s.frames = st.frames ∧ List.lookup "%r" s.env = some (.ref "Array" H) ∧ List.lookup "%a" s.env = some pat ∧
      List.lookup blockMarker s.env = none ∧ List.lookup "%x" s.env = none ∧
      List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none
    have hstep : ∀ i (hi : i < xs.length) s, I i s → ∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s' := by
      intro i hi s ⟨hsh, hso, hsf, hr, hpt, hm, hx, hy, hcv⟩
      subst hBK
      obtain ⟨se, so, sh, sf⟩ := s
      dsimp only at hsh hso hsf hr hpt hm hx hy hcv
      subst hsh hso hsf
      have hm1 : List.lookup blockMarker (se.set "%x" xs[i]) = none := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hr1 : List.lookup "%r" (se.set "%x" xs[i]) = some (.ref "Array" H) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hr
      have hpt1 : List.lookup "%a" (se.set "%x" xs[i]) = some pat := by
        rw [lookup_set_ne _ _ (by decide)]; exact hpt
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hg : ∀ E, dispatch (table ms k) pat "===" [xs[i]] c
          ⟨E, st.out, st.heap ++ [.arr ((xs.take i).filter p)], st.frames⟩ =
          (.ok (g xs[i]), ⟨E, st.out, st.heap ++ [.arr ((xs.take i).filter p)], st.frames⟩) := fun E => hpat _ hxi _ _
      have hpR : ∀ E, dispatch (table ms k) (.ref "Array" H) "<<" [xs[i]] c
          ⟨E, st.out, st.heap ++ [.arr ((xs.take i).filter p)], st.frames⟩ =
          (.ok (.ref "Array" H), ⟨E, st.out, st.heap ++ [.arr ((xs.take i).filter p ++ [xs[i]])], st.frames⟩) := by
        intro E; rw [dispatch_array, arr_shovel_run rfl (arrGet_last _ _)]; simp only [St.setHeap, H, heap_set_last]
      have hfp := filter_take_succ' p xs hi
      cases hp : (g xs[i]).truthy <;>
        simp [Block.run, blockM, blockO, bindParams, rubym, var, env_lookup_eq, lookup_set_self, hm1, blockGivenM_run,
          hr1, hpt1, hg, hp, hpR, handleO, excO, enumX, enumY, cmpVar, cmpA, denote, denoteArgs_cons, denoteArgs_nil] <;>
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first
        | (dsimp only; rw [hfp]; simp [p, hp]; done)
        | (dsimp only; simp only [restoreVars, hx, hy, hcv, lookup_filter_ite, lookup_set_ite]; simp [hr]; done)
        | (dsimp only; simp only [restoreVars, hx, hy, hcv, lookup_filter_ite, lookup_set_ite]; simp [hpt]; done)
        | (dsimp only; simp only [restoreVars, hx, hy, hcv, lookup_filter_ite, lookup_set_ite]; simp; done)
        | (dsimp only; simp only [restoreVars, hx, hy, hcv, lookup_filter_ite, lookup_set_ite]; simp [blockMarker] at hm ⊢; exact hm)
        | trace_state
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.arr []], frames := st.frames } :=
      ⟨by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s', h, hsh, hso, hsf, hr, -⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by show arrGet _ b = _; rw [hI.1]; simpa [arrGet, List.getElem?_append_left hbl] using ha) hstep hfuel h0
    simp only [Block.run] at h ⊢
    simp only [E0] at h
    rw [h]
    simp [bindO, hr, hsh, hso, hsf, List.take_of_length_le, H, denote, rubym, var, env_lookup_eq]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  simp [selfKey, cmpA] at h1 ⊢
  rw [h1]; cases st; simp_all [H, p]

theorem builtinEnumTarget_arrGrepBlk :
    builtinEnumTarget? "Array#grep&" = some (enumGrepM "Array" "grep" true (.send (.var cmpA) "===" [.var enumX]), true) := by
  with_unfolding_all rfl

/-- **組み込みの Array の `grep(pat) { }`**: さらにブロックが状態を変えずに `q x` を返すなら、`g x` が真の要素の `q x` を集める。 -/
theorem arr_grep_blk_call {ms : Methods} {k b : Nat} {xs : List Value} {pat : Value} {g : Value → Value} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value}
    (hms : NoDef ms "Array#grep&") (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hpat : ∀ x ∈ xs, ∀ (call : Callee) s, dispatch call pat "===" [x] c s = (.ok (g x), s))
    (hc : c.blk = some ub) (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → ub [x] s = (.ok (q x), s)) :
    table ms (k + 2) (blockName (methodKey "Array" "grep")) [.ref "Array" b, pat] c st =
      (.ok (.ref "Array" st.heap.length),
        { st with heap := st.heap ++ [.arr ((xs.filter (fun x => (g x).truthy)).map q)] }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrGrepBlk, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumGrepM, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumPushE]
  let H := st.heap.length
  let p : Value → Bool := fun x => (g x).truthy
  have hbl := arrGet_lt ha
  generalize hB : Expr.seq _ _ = B
  have key : ∃ S, denote (table ms (k+1)) B c { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Array" b), (cmpA, pat)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (.ref "Array" H), S) ∧ S.out = st.out ∧ S.heap = st.heap ++ [.arr ((xs.filter p).map q)] ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, denoteArgs_nil,
      blockMarker, blockGivenM_run, arrLit, allocO]
    rw [sendBlock_array]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let E0 : Env := [("%r", Value.ref "Array" H), ("%block", Value.bool true), ("self", Value.ref "Array" b), ("%a", pat)]
    let I : Nat → St → Prop := fun i s =>
      s.heap = st.heap ++ [.arr (((xs.take i).filter p).map q)] ∧ s.out = st.out ∧
      s.frames = st.frames ∧ List.lookup "%r" s.env = some (.ref "Array" H) ∧ List.lookup "%a" s.env = some pat ∧
      List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "%x" s.env = none ∧
      List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none
    have hstep : ∀ i (hi : i < xs.length) s, I i s → ∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s' := by
      intro i hi s ⟨hsh, hso, hsf, hr, hpt, hm, hx, hy, hcv⟩
      subst hBK
      obtain ⟨se, so, sh, sf⟩ := s
      dsimp only at hsh hso hsf hr hpt hm hx hy hcv
      subst hsh hso hsf
      have hm1 : List.lookup blockMarker (se.set "%x" xs[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hr1 : List.lookup "%r" (se.set "%x" xs[i]) = some (.ref "Array" H) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hr
      have hpt1 : List.lookup "%a" (se.set "%x" xs[i]) = some pat := by
        rw [lookup_set_ne _ _ (by decide)]; exact hpt
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hq' : ∀ e, ub [xs[i]] ⟨e, st.out, st.heap ++ [.arr ((((xs.take i).filter p).map q))], st.frames⟩ =
          (.ok (q xs[i]), ⟨e, st.out, st.heap ++ [.arr ((((xs.take i).filter p).map q))], st.frames⟩) :=
        fun e => hq _ hxi _ rfl
      have hg : ∀ E, dispatch (table ms (k + 1)) pat "===" [xs[i]] c
          ⟨E, st.out, st.heap ++ [.arr (((xs.take i).filter p).map q)], st.frames⟩ =
          (.ok (g xs[i]), ⟨E, st.out, st.heap ++ [.arr (((xs.take i).filter p).map q)], st.frames⟩) := fun E => hpat _ hxi _ _
      have hpR : ∀ E, dispatch (table ms (k + 1)) (.ref "Array" H) "<<" [q xs[i]] c
          ⟨E, st.out, st.heap ++ [.arr (((xs.take i).filter p).map q)], st.frames⟩ =
          (.ok (.ref "Array" H), ⟨E, st.out, st.heap ++ [.arr (((xs.take i).filter p).map q ++ [q xs[i]])], st.frames⟩) := by
        intro E; rw [dispatch_array, arr_shovel_run rfl (arrGet_last _ _)]; simp only [St.setHeap, H, heap_set_last]
      have hfp : (((xs.take (i + 1)).filter p).map q) = (((xs.take i).filter p).map q) ++
          (if p xs[i] then [q xs[i]] else []) := by
        rw [filter_take_succ' p xs hi, List.map_append]; by_cases h : p xs[i] <;> simp [h]
      cases hp : (g xs[i]).truthy <;>
        simp [Block.run, blockM, blockO, bindParams, rubym, var, env_lookup_eq, lookup_set_self, hm1, blockGivenM_run,
          hr1, hpt1, hg, hp, hpR, handleO, excO, yieldM, yieldO, hc, hq', enumX, enumY, cmpVar, cmpA, denote, denoteArgs_cons, denoteArgs_nil] <;>
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first
        | (dsimp only; rw [hfp]; simp [p, hp]; done)
        | (dsimp only; simp only [restoreVars, hx, hy, hcv, lookup_filter_ite, lookup_set_ite]; simp [hr]; done)
        | (dsimp only; simp only [restoreVars, hx, hy, hcv, lookup_filter_ite, lookup_set_ite]; simp [hpt]; done)
        | (dsimp only; simp only [restoreVars, hx, hy, hcv, lookup_filter_ite, lookup_set_ite]; simp; done)
        | (dsimp only; simp only [restoreVars, hx, hy, hcv, lookup_filter_ite, lookup_set_ite]; simp [blockMarker] at hm ⊢; exact hm)
        | trace_state
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.arr []], frames := st.frames } :=
      ⟨by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s', h, hsh, hso, hsf, hr, -⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by show arrGet _ b = _; rw [hI.1]; simpa [arrGet, List.getElem?_append_left hbl] using ha) hstep hfuel h0
    simp only [Block.run] at h ⊢
    simp only [E0] at h
    rw [h]
    simp [bindO, hr, hsh, hso, hsf, List.take_of_length_le, H, denote, rubym, var, env_lookup_eq]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  simp [denote, rubym, blockGivenM_run, Env.lookup, List.lookup, blockMarker, selfKey, cmpA] at h1 ⊢
  rw [h1]; cases st; simp_all [H, p]

theorem builtinEnumTarget_arrGrepV :
    builtinEnumTarget? "Array#grep_v" = some (enumGrepM "Array" "grep_v" false (.send (.var cmpA) "===" [.var enumX]), false) := by
  with_unfolding_all rfl

/-- **組み込みの Array の `grep_v(pat)`（ブロックなし）**: `g x` が偽の要素を集める。 -/
theorem arr_grep_v_call {ms : Methods} {k b : Nat} {xs : List Value} {pat : Value} {g : Value → Value} {c : Ctx} {st : St}
    (hms : NoDef ms "Array#grep_v") (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hpat : ∀ x ∈ xs, ∀ (call : Callee) s, dispatch call pat "===" [x] c s = (.ok (g x), s)) :
    table ms (k + 1) (methodKey "Array" "grep_v") [.ref "Array" b, pat] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (xs.filter (fun x => !(g x).truthy))] }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrGrepV, invokeBuiltinO, invokeDefO, Methods.find?]
  simp [enumGrepM, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumPushE]
  let H := st.heap.length
  let p : Value → Bool := fun x => !(g x).truthy
  have hbl := arrGet_lt ha
  generalize hB : Expr.seq _ _ = B
  have key : ∃ S, denote (table ms k) B c { env := [(selfKey, Value.ref "Array" b), (cmpA, pat)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (.ref "Array" H), S) ∧ S.out = st.out ∧ S.heap = st.heap ++ [.arr (xs.filter p)] ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, denoteArgs_nil,
      blockMarker, blockGivenM_run, arrLit, allocO]
    rw [sendBlock_array]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let E0 : Env := [("%r", Value.ref "Array" H), ("self", Value.ref "Array" b), ("%a", pat)]
    let I : Nat → St → Prop := fun i s =>
      s.heap = st.heap ++ [.arr ((xs.take i).filter p)] ∧ s.out = st.out ∧
      s.frames = st.frames ∧ List.lookup "%r" s.env = some (.ref "Array" H) ∧ List.lookup "%a" s.env = some pat ∧
      List.lookup blockMarker s.env = none ∧ List.lookup "%x" s.env = none ∧
      List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none
    have hstep : ∀ i (hi : i < xs.length) s, I i s → ∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s' := by
      intro i hi s ⟨hsh, hso, hsf, hr, hpt, hm, hx, hy, hcv⟩
      subst hBK
      obtain ⟨se, so, sh, sf⟩ := s
      dsimp only at hsh hso hsf hr hpt hm hx hy hcv
      subst hsh hso hsf
      have hm1 : List.lookup blockMarker (se.set "%x" xs[i]) = none := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hr1 : List.lookup "%r" (se.set "%x" xs[i]) = some (.ref "Array" H) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hr
      have hpt1 : List.lookup "%a" (se.set "%x" xs[i]) = some pat := by
        rw [lookup_set_ne _ _ (by decide)]; exact hpt
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hg : ∀ E, dispatch (table ms k) pat "===" [xs[i]] c
          ⟨E, st.out, st.heap ++ [.arr ((xs.take i).filter p)], st.frames⟩ =
          (.ok (g xs[i]), ⟨E, st.out, st.heap ++ [.arr ((xs.take i).filter p)], st.frames⟩) := fun E => hpat _ hxi _ _
      have hpR : ∀ E, dispatch (table ms k) (.ref "Array" H) "<<" [xs[i]] c
          ⟨E, st.out, st.heap ++ [.arr ((xs.take i).filter p)], st.frames⟩ =
          (.ok (.ref "Array" H), ⟨E, st.out, st.heap ++ [.arr ((xs.take i).filter p ++ [xs[i]])], st.frames⟩) := by
        intro E; rw [dispatch_array, arr_shovel_run rfl (arrGet_last _ _)]; simp only [St.setHeap, H, heap_set_last]
      have hfp := filter_take_succ' p xs hi
      cases hp : (g xs[i]).truthy <;>
        simp [Block.run, blockM, blockO, bindParams, rubym, var, env_lookup_eq, lookup_set_self, hm1, blockGivenM_run,
          hr1, hpt1, hg, hp, hpR, handleO, excO, enumX, enumY, cmpVar, cmpA, denote, denoteArgs_cons, denoteArgs_nil] <;>
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first
        | (dsimp only; rw [hfp]; simp [p, hp]; done)
        | (dsimp only; simp only [restoreVars, hx, hy, hcv, lookup_filter_ite, lookup_set_ite]; simp [hr]; done)
        | (dsimp only; simp only [restoreVars, hx, hy, hcv, lookup_filter_ite, lookup_set_ite]; simp [hpt]; done)
        | (dsimp only; simp only [restoreVars, hx, hy, hcv, lookup_filter_ite, lookup_set_ite]; simp; done)
        | (dsimp only; simp only [restoreVars, hx, hy, hcv, lookup_filter_ite, lookup_set_ite]; simp [blockMarker] at hm ⊢; exact hm)
        | trace_state
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.arr []], frames := st.frames } :=
      ⟨by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s', h, hsh, hso, hsf, hr, -⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by show arrGet _ b = _; rw [hI.1]; simpa [arrGet, List.getElem?_append_left hbl] using ha) hstep hfuel h0
    simp only [Block.run] at h ⊢
    simp only [E0] at h
    rw [h]
    simp [bindO, hr, hsh, hso, hsf, List.take_of_length_le, H, denote, rubym, var, env_lookup_eq]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  simp [selfKey, cmpA] at h1 ⊢
  rw [h1]; cases st; simp_all [H, p]

theorem builtinEnumTarget_arrGrepVBlk :
    builtinEnumTarget? "Array#grep_v&" = some (enumGrepM "Array" "grep_v" false (.send (.var cmpA) "===" [.var enumX]), true) := by
  with_unfolding_all rfl

/-- **組み込みの Array の `grep_v(pat) { }`**: `g x` が偽の要素の `q x` を集める。 -/
theorem arr_grep_v_blk_call {ms : Methods} {k b : Nat} {xs : List Value} {pat : Value} {g : Value → Value} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value}
    (hms : NoDef ms "Array#grep_v&") (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hpat : ∀ x ∈ xs, ∀ (call : Callee) s, dispatch call pat "===" [x] c s = (.ok (g x), s))
    (hc : c.blk = some ub) (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → ub [x] s = (.ok (q x), s)) :
    table ms (k + 2) (blockName (methodKey "Array" "grep_v")) [.ref "Array" b, pat] c st =
      (.ok (.ref "Array" st.heap.length),
        { st with heap := st.heap ++ [.arr ((xs.filter (fun x => !(g x).truthy)).map q)] }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrGrepVBlk, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumGrepM, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumPushE]
  let H := st.heap.length
  let p : Value → Bool := fun x => !(g x).truthy
  have hbl := arrGet_lt ha
  generalize hB : Expr.seq _ _ = B
  have key : ∃ S, denote (table ms (k+1)) B c { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Array" b), (cmpA, pat)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (.ref "Array" H), S) ∧ S.out = st.out ∧ S.heap = st.heap ++ [.arr ((xs.filter p).map q)] ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, denoteArgs_nil,
      blockMarker, blockGivenM_run, arrLit, allocO]
    rw [sendBlock_array]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let E0 : Env := [("%r", Value.ref "Array" H), ("%block", Value.bool true), ("self", Value.ref "Array" b), ("%a", pat)]
    let I : Nat → St → Prop := fun i s =>
      s.heap = st.heap ++ [.arr (((xs.take i).filter p).map q)] ∧ s.out = st.out ∧
      s.frames = st.frames ∧ List.lookup "%r" s.env = some (.ref "Array" H) ∧ List.lookup "%a" s.env = some pat ∧
      List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "%x" s.env = none ∧
      List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none
    have hstep : ∀ i (hi : i < xs.length) s, I i s → ∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s' := by
      intro i hi s ⟨hsh, hso, hsf, hr, hpt, hm, hx, hy, hcv⟩
      subst hBK
      obtain ⟨se, so, sh, sf⟩ := s
      dsimp only at hsh hso hsf hr hpt hm hx hy hcv
      subst hsh hso hsf
      have hm1 : List.lookup blockMarker (se.set "%x" xs[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hr1 : List.lookup "%r" (se.set "%x" xs[i]) = some (.ref "Array" H) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hr
      have hpt1 : List.lookup "%a" (se.set "%x" xs[i]) = some pat := by
        rw [lookup_set_ne _ _ (by decide)]; exact hpt
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hq' : ∀ e, ub [xs[i]] ⟨e, st.out, st.heap ++ [.arr ((((xs.take i).filter p).map q))], st.frames⟩ =
          (.ok (q xs[i]), ⟨e, st.out, st.heap ++ [.arr ((((xs.take i).filter p).map q))], st.frames⟩) :=
        fun e => hq _ hxi _ rfl
      have hg : ∀ E, dispatch (table ms (k + 1)) pat "===" [xs[i]] c
          ⟨E, st.out, st.heap ++ [.arr (((xs.take i).filter p).map q)], st.frames⟩ =
          (.ok (g xs[i]), ⟨E, st.out, st.heap ++ [.arr (((xs.take i).filter p).map q)], st.frames⟩) := fun E => hpat _ hxi _ _
      have hpR : ∀ E, dispatch (table ms (k + 1)) (.ref "Array" H) "<<" [q xs[i]] c
          ⟨E, st.out, st.heap ++ [.arr (((xs.take i).filter p).map q)], st.frames⟩ =
          (.ok (.ref "Array" H), ⟨E, st.out, st.heap ++ [.arr (((xs.take i).filter p).map q ++ [q xs[i]])], st.frames⟩) := by
        intro E; rw [dispatch_array, arr_shovel_run rfl (arrGet_last _ _)]; simp only [St.setHeap, H, heap_set_last]
      have hfp : (((xs.take (i + 1)).filter p).map q) = (((xs.take i).filter p).map q) ++
          (if p xs[i] then [q xs[i]] else []) := by
        rw [filter_take_succ' p xs hi, List.map_append]; by_cases h : p xs[i] <;> simp [h]
      cases hp : (g xs[i]).truthy <;>
        simp [Block.run, blockM, blockO, bindParams, rubym, var, env_lookup_eq, lookup_set_self, hm1, blockGivenM_run,
          hr1, hpt1, hg, hp, hpR, handleO, excO, yieldM, yieldO, hc, hq', enumX, enumY, cmpVar, cmpA, denote, denoteArgs_cons, denoteArgs_nil] <;>
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first
        | (dsimp only; rw [hfp]; simp [p, hp]; done)
        | (dsimp only; simp only [restoreVars, hx, hy, hcv, lookup_filter_ite, lookup_set_ite]; simp [hr]; done)
        | (dsimp only; simp only [restoreVars, hx, hy, hcv, lookup_filter_ite, lookup_set_ite]; simp [hpt]; done)
        | (dsimp only; simp only [restoreVars, hx, hy, hcv, lookup_filter_ite, lookup_set_ite]; simp; done)
        | (dsimp only; simp only [restoreVars, hx, hy, hcv, lookup_filter_ite, lookup_set_ite]; simp [blockMarker] at hm ⊢; exact hm)
        | trace_state
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.arr []], frames := st.frames } :=
      ⟨by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s', h, hsh, hso, hsf, hr, -⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by show arrGet _ b = _; rw [hI.1]; simpa [arrGet, List.getElem?_append_left hbl] using ha) hstep hfuel h0
    simp only [Block.run] at h ⊢
    simp only [E0] at h
    rw [h]
    simp [bindO, hr, hsh, hso, hsf, List.take_of_length_le, H, denote, rubym, var, env_lookup_eq]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  simp [denote, rubym, blockGivenM_run, Env.lookup, List.lookup, blockMarker, selfKey, cmpA] at h1 ⊢
  rw [h1]; cases st; simp_all [H, p]

end SpinelSem
