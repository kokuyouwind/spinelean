import SpinelSem.PartitionLemmas
import SpinelSem.PredIndexLemmas

/-!
# `take_while`・`drop_while`

docs/decisions/2026-12-03-drop-while.md。

- 組み込みの Array の `take_while`・`drop_while`（CRuby の `rb_ary_take_while`・`rb_ary_drop_while`）: 先頭から順にブロックを呼び、
  値が truthy でない最初の添字 `%i` で止め、最後にいまの配列から切り出す（`aryWhileBody`）
  - `arr_take_while_call`・`arr_drop_while_call`: ブロックが状態を変えずに要素 `x` について `q x` を返すなら、結果は
    `xs.takeWhile p`・`xs.dropWhile p`（`p x = (q x).truthy`）の新しい配列
- Enumerable の `drop_while`（`drop_while_i`）を Enumerator にしたもの
  - `enumr_drop_while_yieldsW`: **一般の仕様**。`%each_pack` が結果の配列を書き換えてよい形で値を順に渡すなら（`ChunkYieldsW`）、
    ブロックの値が truthy でない値が来るまで捨て、そこから後ろを全部集める（印が立ったあとはブロックを呼ばない）
  - `enumr_arr_drop_while`・`enumr_range_drop_while`・`enumr_chunk_drop_while`・`enumr_slice_drop_while`: 配列・Range の `each`、
    `chunk`・`chunk_while`・`slice_when` の Enumerator の場合
-/

namespace SpinelSem


/-! ## リストの補題 -/

theorem takeWhile_length_of_take {α : Type} {p : α → Bool} : ∀ {xs : List α} {i : Nat}, i ≤ xs.length →
    (xs.take i).all p = true → (∀ h : i < xs.length, p xs[i] = false) → (xs.takeWhile p).length = i
  | [], i, hi, _, _ => by simp at hi ⊢; omega
  | x :: xs, 0, _, _, hn => by
      have := hn (by simp)
      simp at this
      simp [List.takeWhile, this]
  | x :: xs, i + 1, hi, ha, hn => by
      simp only [List.take_succ_cons, List.all_cons, Bool.and_eq_true] at ha
      simp only [List.length_cons] at hi
      simp only [List.takeWhile, ha.1, List.length_cons]
      rw [takeWhile_length_of_take (by omega) ha.2 (fun h => by have := hn (by simp; omega); rwa [List.getElem_cons_succ] at this)]

theorem take_all_succ {α : Type} {p : α → Bool} {xs : List α} {i : Nat} (hi : i < xs.length)
    (ha : (xs.take i).all p = true) (hp : p xs[i] = true) : (xs.take (i + 1)).all p = true := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.all_append]
  simp [ha, hp]

theorem take_takeWhile_length {α : Type} (p : α → Bool) : ∀ xs : List α,
    xs.take (xs.takeWhile p).length = xs.takeWhile p
  | [] => rfl
  | x :: xs => by cases hp : p x <;> simp [List.takeWhile, hp, take_takeWhile_length p xs]

theorem drop_takeWhile_length {α : Type} (p : α → Bool) : ∀ xs : List α,
    xs.drop (xs.takeWhile p).length = xs.dropWhile p
  | [] => rfl
  | x :: xs => by cases hp : p x <;> simp [List.takeWhile, List.dropWhile, hp, drop_takeWhile_length p xs]

theorem takeWhile_length_le {α : Type} (p : α → Bool) : ∀ xs : List α, (xs.takeWhile p).length ≤ xs.length
  | [] => Nat.le_refl _
  | x :: xs => by
      cases hp : p x <;> simp [List.takeWhile, hp]
      exact takeWhile_length_le p xs

/-! ## 組み込みの Array の `take_while`・`drop_while` -/

instance : EnumBuiltin "Array" "%take" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Array" "%drop" false := ⟨by decide, by decide⟩

theorem builtinEnumTarget_aryTakeWhile :
    builtinEnumTarget? "Array#take_while&" =
      some (enumMethod "Array" "take_while" [] [] (aryWhileBody "take_while" "%take"), true) := by
  with_unfolding_all rfl

theorem builtinEnumTarget_aryDropWhile :
    builtinEnumTarget? "Array#drop_while&" =
      some (enumMethod "Array" "drop_while" [] [] (aryWhileBody "drop_while" "%drop"), true) := by
  with_unfolding_all rfl

/-- Array の `take_while`・`drop_while` の共通の形: ブロックが状態を変えずに要素 `x` について `q x` を返すなら、繰り返しは
添字 `%i` を `(xs.takeWhile p).length` にして止まり、最後の切り出し `g` の結果を返す。 -/
theorem arr_while_call {ms : Methods} {k b : Nat} {f g : String} {xs : List Value} {c : Ctx} {st : St} {ub : Blk}
    {q : Value → Value} {out : List Value} [EnumBuiltin "Array" g false]
    (htgt : builtinEnumTarget? (blockName (methodKey "Array" f)) = some (enumMethod "Array" f [] [] (aryWhileBody f g), true))
    (hms : NoDef ms (blockName (methodKey "Array" f))) (hpc : ¬ blockName (methodKey "Array" f) = procCallName)
    (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hmode : c.mode = .cruby ∨ xs.length < 9223372036854775807)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [x] s = (.ok (q x), s))
    (hg : ∀ s : St, s.heap = st.heap →
      arraySendO c.mode b g [.int ((xs.takeWhile (fun x => (q x).truthy)).length : Nat)] s =
        (.ok (.ref "Array" st.heap.length), { s with heap := st.heap ++ [.arr out] })) :
    table ms (k + 2) (blockName (methodKey "Array" f)) [.ref "Array" b] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr out] }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hfits := fits_of_n hmode
  have hf0 : Fits c.mode 0 := by have := hfits 0 (by omega); simpa using this
  have hf1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
  rw [table_succ]
  simp [invokeO, invokeDefO, h2, h3, hpc, htgt, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumEachE, aryWhileBody,
    Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumNeedBlockE]
  let p : Value → Bool := fun x => (q x).truthy
  let L : Nat := (xs.takeWhile p).length
  have hL : L ≤ xs.length := takeWhile_length_le p xs
  simp only [Methods.find?] at h1
  simp only [h1]
  generalize hB : Expr.ite Expr.blockGiven _ _ = B
  have key : ∃ S, denote (table ms (k+1)) B c
      { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Array" b)], out := st.out, heap := st.heap, frames := st.frames } =
      (.ok (.ref "Array" st.heap.length), S) ∧ S.out = st.out ∧ S.heap = st.heap ++ [.arr out] ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, selfKey, enumI, denoteArgs_nil,
      blockGivenM_run, blockMarker, lit_run hf0]
    rw [sendBlock_array]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let I : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%i" s.env = some (.int i) ∧ List.lookup blockMarker s.env = some (.bool true) ∧
      List.lookup selfKey s.env = some (.ref "Array" b) ∧
      List.lookup "%x" s.env = none ∧ List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none ∧
      (xs.take i).all p = true
    let Q : Error → St → Prop := fun e s => e = .brk .nil ∧ s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%i" s.env = some (.int L) ∧ List.lookup selfKey s.env = some (.ref "Array" b)
    have hstep : ∀ i (hi : i < xs.length) s, I i s →
        (∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s') ∨
        (∃ e s', BK.run [xs[i]] c s = (.error e, s') ∧ Q e s') := by
      intro i hi s ⟨hsh, hso, hsf, hI, hm, hself, hx, hy, hc', hall⟩
      subst hBK
      have hm1 : List.lookup blockMarker (s.env.set "%x" xs[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hI1 : List.lookup "%i" (s.env.set "%x" xs[i]) = some (.int i) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hI
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hfi : Fits c.mode ((i : Int) + 1) := by have := hfits (i + 1) (by omega); simpa using this
      have hq' : ∀ e, ub [xs[i]] { s with env := e } = (.ok (q xs[i]), { s with env := e }) := fun e => hq _ hxi _ hsf hsh
      simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
        yieldM, yieldO, hm1, hc, hq', var, env_lookup_eq, lookup_set_self, hI1, binop, binopO, lit_run hf1,
        evalBinOp_add hfi]
      by_cases hp : (q xs[i]).truthy = true
      · left
        simp only [hp, ite_true]
        refine ⟨_, _, rfl, hsh, hso, hsf, ?_, ?_, ?_, ?_, ?_, ?_, take_all_succ hi hall hp⟩ <;>
          simp only [restoreVars, hx, hy, hc'] <;>
          simp only [lookup_filter_ite, lookup_set_ite] <;> simp [blockMarker, selfKey] <;>
          simp [blockMarker, selfKey] at hm hself <;> assumption
      · right
        have hp' : (q xs[i]).truthy = false := by simpa using hp
        simp only [hp', Bool.false_eq_true, ite_false, breakM, RubyM.throw]
        simp [handleO, excO]
        have hLi : L = i := takeWhile_length_of_take (by omega) hall (fun _ => hp')
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, hsh, hso, hsf, ?_, ?_⟩ <;>
          simp only [restoreVars, hx, hy, hc'] <;>
          simp only [lookup_filter_ite, lookup_set_ite] <;> simp [hI, hLi, selfKey] <;>
          simp [selfKey] at hself <;> exact hself
    let E0 : Env := [("%i", Value.int 0), ("%block", Value.bool true), ("self", Value.ref "Array" b)]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
    rcases each_arr_stops (mode := c.mode) I Q (fun i s hI => by rw [hI.1]; exact ha) hstep hfuel h0 with
      ⟨s', h, hsh, hso, hsf, hi, -, hself, -, -, -, hall⟩ | ⟨e, s', h, rfl, hsh, hso, hsf, hi, hself⟩
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h]
      have hLn : L = xs.length := takeWhile_length_of_take (Nat.le_refl _) hall (fun h => absurd h (Nat.lt_irrefl _))
      have hi' : List.lookup "%i" s'.env = some (.int (L : Nat)) := by rw [hLn]; exact hi
      simp only [selfKey] at hself
      simp [bindO, hself, denoteArgs_cons, denoteArgs_nil, denote, rubym, var, env_lookup_eq, hi', dispatch_array]
      exact ⟨_, hg s' hsh, hso, rfl, hsf⟩
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h]
      simp only [selfKey] at hself
      simp [bindO, brkResult, hself, denoteArgs_cons, denoteArgs_nil, denote, rubym, var, env_lookup_eq, hi, dispatch_array]
      exact ⟨_, hg s' hsh, hso, rfl, hsf⟩
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [h1]; cases st; simp_all


/-- **組み込みの Array の `take_while`**: ブロックが状態を変えずに要素 `x` について `q x` を返すなら、`take_while` は `q x` が
truthy なあいだの先頭の要素（`xs.takeWhile`）の新しい配列を返す。添字 `%i` を1ずつ足すので、Spinel のモードでは要素の数が
`2^63 - 1` より小さいことを前提にする（CRuby のモードでは前提なし）。 -/
theorem arr_take_while_call {ms : Methods} {k b : Nat} {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value}
    (hms : NoDef ms "Array#take_while&") (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hmode : c.mode = .cruby ∨ xs.length < 9223372036854775807)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [x] s = (.ok (q x), s)) :
    table ms (k + 2) (blockName (methodKey "Array" "take_while")) [.ref "Array" b] c st =
      (.ok (.ref "Array" st.heap.length),
        { st with heap := st.heap ++ [.arr (xs.takeWhile (fun x => (q x).truthy))] }) :=
  arr_while_call (f := "take_while") (g := "%take") builtinEnumTarget_aryTakeWhile hms (by decide) hc ha hfuel hmode hq
    (fun s hs => by simp [arraySendO, hs, ha, allocO, take_takeWhile_length])

/-- **組み込みの Array の `drop_while`**: ブロックが状態を変えずに要素 `x` について `q x` を返すなら、`drop_while` は `q x` が
truthy なあいだの先頭の要素を捨てた残り（`xs.dropWhile`）の新しい配列を返す。前提は `arr_take_while_call` と同じ。 -/
theorem arr_drop_while_call {ms : Methods} {k b : Nat} {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value}
    (hms : NoDef ms "Array#drop_while&") (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hmode : c.mode = .cruby ∨ xs.length < 9223372036854775807)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [x] s = (.ok (q x), s)) :
    table ms (k + 2) (blockName (methodKey "Array" "drop_while")) [.ref "Array" b] c st =
      (.ok (.ref "Array" st.heap.length),
        { st with heap := st.heap ++ [.arr (xs.dropWhile (fun x => (q x).truthy))] }) :=
  arr_while_call (f := "drop_while") (g := "%drop") builtinEnumTarget_aryDropWhile hms (by decide) hc ha hfuel hmode hq
    (fun s hs => by simp [arraySendO, hs, ha, allocO, drop_takeWhile_length])

/-! ## Enumerator の `drop_while` -/

/-- Enumerator の `drop_while` の本体（Enumerable の `drop_while` の `each` を `%each_pack` にしたもの）。 -/
def enumrDropWhileBody : Expr :=
  enumNeedBlockE "drop_while" (.seq (.assign enumF (.bool false)) (.seq (.assign enumR (.arr []))
    (.seq (.sendBlock .self "%each_pack" [] [enumX] [enumX, enumY, cmpVar]
      (.ite (.var enumF) (enumPushE enumR (.var enumX))
        (.ite (.yield [.var enumX]) .nil (.seq (.assign enumF (.bool true)) (enumPushE enumR (.var enumX)))))) (.var enumR))))

theorem builtinEnumTarget_enumrDropWhile :
    builtinEnumTarget? "Enumerator#drop_while&" =
      some (enumMethod "Enumerator" "drop_while" [] [] enumrDropWhileBody, true) := by
  with_unfolding_all rfl

/-- **Enumerator の `drop_while` の一般の仕様（2つの終わり方をまとめた形）**: `enumr_drop_while_yieldsW`（`%each_pack` が正常に終わる）と `enumr_drop_while_errW`
（`%each_pack` が `n` 個を渡したあと例外で止まる）を1つにまとめたもの。メソッドを開くところとブロック1回ぶんの議論は2つの場合で同じなので、
証明を共有する。`pack` は Enumerator の `%each_pack` の呼び出し（`hpk`）。前提の意味は `enumr_drop_while_yieldsW` の説明を見る。 -/
theorem enumr_drop_while_endW {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#drop_while&")
    {pack : Blk → St → Outcome Value}
    (hpk : pack = fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s)
    (Y : Blk) (st : St) (J : Nat → Bool → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i d vs s (e : Env), J i d vs s → J i d vs { s with env := e })
    (hJh : ∀ i d vs s (t : Heap), J i d vs s → J i d vs { s with heap := s.heap ++ t })
    (hJq : ∀ i d vs s (o : HeapObj), J i d vs s → J i d vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 false [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i false vs s → HeapUpd (fun j => h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        J (i + 1) (!v'.truthy) (if v'.truthy then vs else vs ++ [v]) s')
    (hD : ∀ i (_ : i < n) vs s v, J i true vs s → HeapUpd (fun j => h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v → J (i + 1) true (vs ++ [v]) s) :
    (ChunkYieldsW (· = h.length) pack (fun _ => True) (h ++ [.arr []]) n R →
      ∃ d vs s', table ms (k + 5) (blockName "Enumerator#drop_while") [.ref "Enumerator" a] { c with blk := some Y } st =
          (.ok (.ref "Array" h.length), s') ∧
        s'.env = st.env ∧ arrGet s'.heap h.length = some vs ∧
        HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ J n d vs s') ∧
    (∀ (cl m : String) (rv : Value), ChunkErrW (· = h.length) pack (fun _ => True) (h ++ [.arr []]) n R (.exc cl m rv) →
      ∃ s', table ms (k + 5) (blockName "Enumerator#drop_while") [.ref "Enumerator" a] { c with blk := some Y } st =
          (.error (.exc cl m rv), s') ∧
        HeapUpd (fun j => h.length ≤ j) h s'.heap ∧
        ∃ (d : Bool) (vs : List Value) (e : Env) (F : List Env), arrGet s'.heap h.length = some vs ∧
          J n d vs { s' with env := e, frames := F }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : enumrDropWhileBody.hasProcRet = false := by decide
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrDropWhile]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod]
  simp [enumrDropWhileBody, enumNeedBlockE, denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, arrLit, allocO,
    enumPushE, Methods.find?, Expr.hasProcRet, Expr.hasProcRetList,
    withHomeO, selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, Env.lookup, catchRetO, enumR, enumF, outOfModelE, bindO]
  subst hst
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  generalize hYB : yieldBlkO _ _ _ = YB
  let q := st.heap.length
  let E1 : Env := [("%r", Value.ref "Array" q), ("%f", Value.bool false), ("%block", Value.bool true),
    ("self", Value.ref "Enumerator" a)]
  let J' : Nat → St → Prop := fun i s => ∃ E F d vs, s.frames = E :: F ∧
    List.lookup "%r" E = some (.ref "Array" q) ∧ List.lookup "%f" E = some (.bool d) ∧
    List.lookup blockMarker E = some (.bool true) ∧
    List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none ∧
    arrGet s.heap q = some vs ∧ J i d vs { s with frames := F }
  have hJ'0 : J' 0 (St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) (E1 :: st.frames)) := by
    refine ⟨E1, st.frames, false, [], rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [arrGet, q], ?_⟩
    have := hJe _ _ _ _ E1 (hJh _ _ _ _ [HeapObj.arr []] hJ0)
    simpa using this
  subst hpk
  refine ⟨fun hpack => ?_, fun cl m rv hpack => ?_⟩
  all_goals
    have hres := hpack YB
      (St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) (E1 :: st.frames)) J' trivial (HeapUpd.refl _ _)
      (fun i s e ⟨E, F, d, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJ⟩ =>
        ⟨E, F, d, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJe _ _ _ _ e hJ⟩)
      (fun i s t ⟨E, F, d, vs, hF, h1, h2, h3, h4, h5, h6, h7, hJ⟩ =>
        ⟨E, F, d, vs, hF, h1, h2, h3, h4, h5, h6, arrGet_append_list h7 t, hJh _ _ _ _ t hJ⟩)
      hJ'0 (by
        intro i hi s v ⟨E, F, d, vs, hF, hr, hf, hm, hx, hy, hc, hva, hJs⟩ hus hR
        subst hYB
        have hus' : HeapUpd (fun j => st.heap.length ≤ j) st.heap s.heap :=
          HeapUpd.mono (fun j (hj : j = st.heap.length) => Nat.le_of_eq hj.symm) ((HeapUpd.append _ _ _).trans hus)
        have hm1 : List.lookup blockMarker (E.set "%x" v) = some (.bool true) := by
          rw [lookup_set_ne _ _ (by decide)]; exact hm
        have hr1 : (E.set "%x" v).lookup "%r" = .ref "Array" q := by
          rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hr)]
        have hf1 : (E.set "%x" v).lookup "%f" = .bool d := by
          rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hf)]
        have hql : q < s.heap.length := arrGet_lt hva
        cases d
        · -- 印が立っていない: ブロックを呼ぶ
          have hJ1 : J i false vs { env := E.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ _ _ hJs
          obtain ⟨v', s2, hY2, he2, ⟨t, ht⟩, hJ2⟩ := hY i hi vs _ v hJ1 hus' hql hR
          have hq2 : arrGet s2.heap q = some vs := by rw [ht]; exact arrGet_append_list hva _
          have hql2 : q < s2.heap.length := arrGet_lt hq2
          simp at he2
          by_cases hv' : v'.truthy = true
          · refine ⟨.nil, St.mk s.env s2.out s2.heap
              (restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v) :: s2.frames), ?_, rfl, ?_, ?_⟩
            · rw [yieldBlkO_cons hF]
              simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, hf1,
                yieldM, yieldO, hm1, hY2, hv', he2, show (Value.bool false).truthy = false from rfl]
            · rw [ht]; exact HeapUpd.append _ _ _
            · simp only [hv', ite_true, Bool.not_true] at hJ2
              refine ⟨restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v), s2.frames, false, vs, rfl, ?_, ?_, ?_, ?_, ?_, ?_,
                hq2, ?_⟩
              all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
              · simp [lookup_set_ne, hr]
              · simp [lookup_set_ne, hf]
              · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
              · simp
              · simp
              · simp
              · have := hJe _ _ _ _ s.env hJ2
                simpa using this
          · have hv'' : v'.truthy = false := by simpa using hv'
            refine ⟨.ref "Array" q, St.mk s.env s2.out (s2.heap.set q (.arr (vs ++ [v])))
              (restoreVars E [enumX, enumY, cmpVar] ((E.set "%x" v).set "%f" (.bool true)) :: s2.frames), ?_, rfl, ?_, ?_⟩
            · rw [yieldBlkO_cons hF]
              have hr2 : ((E.set "%x" v).set "%f" (.bool true)).lookup "%r" = .ref "Array" q := by
                rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hr)]
              have hx2 : ((E.set "%x" v).set "%f" (.bool true)).lookup "%x" = v := by
                rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact lookup_set_self _ _ _)]
              simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, hr1, hf1,
                yieldM, yieldO, hm1, hY2, hv'', he2, show (Value.bool false).truthy = false from rfl,  
                dispatch_array, arraySendO, hq2, St.setHeap, assign]
              done
            · rw [ht]
              exact (HeapUpd.append _ _ _).trans (HeapUpd.set (W := (· = st.heap.length)) rfl _)
            · simp only [hv'', Bool.false_eq_true, ite_false, Bool.not_false] at hJ2
              refine ⟨restoreVars E [enumX, enumY, cmpVar] ((E.set "%x" v).set "%f" (.bool true)), s2.frames, true, vs ++ [v],
                rfl, ?_, ?_, ?_, ?_, ?_, ?_, arrGet_set_self hql2 _, ?_⟩
              all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
              · simp [lookup_set_ne, hr]
              · simp [lookup_set_self]
              · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
              · simp
              · simp
              · simp
              · have := hJe _ _ _ _ s.env (hJq _ _ _ _ (.arr (vs ++ [v])) hJ2)
                simpa using this
        · -- 印が立っている: ブロックを呼ばずに集める
          have hJ1 : J (i + 1) true (vs ++ [v]) { s with frames := F } := hD i hi vs _ v hJs hus' hql hR
          have hpush : arraySendO c.mode q "<<" [v] { s with env := E.set "%x" v, frames := F } =
              (.ok (.ref "Array" q), { s with env := E.set "%x" v, frames := F, heap := s.heap.set q (.arr (vs ++ [v])) }) := by
            simp [arraySendO, hva, St.setHeap]
          refine ⟨.ref "Array" q, St.mk s.env s.out (s.heap.set q (.arr (vs ++ [v])))
            (restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v) :: F), ?_, rfl, ?_, ?_⟩
          · rw [yieldBlkO_cons hF]
            simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, hr1, hf1,
              Env.lookup_set_self, dispatch_array, hpush, show (Value.bool true).truthy = true from rfl]
          · exact HeapUpd.set (W := (· = st.heap.length)) rfl _
          · refine ⟨restoreVars E [enumX, enumY, cmpVar] (E.set "%x" v), F, true, vs ++ [v], rfl, ?_, ?_, ?_, ?_, ?_, ?_,
              arrGet_set_self hql _, ?_⟩
            all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
            · simp [lookup_set_ne, hr]
            · simp [lookup_set_ne, hf]
            · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
            · simp
            · simp
            · simp
            · have := hJe _ _ _ _ s.env (hJq _ _ _ _ (.arr (vs ++ [v])) hJ1)
              simpa using this)
  · obtain ⟨r, s', hrun, he', hu, E, F, d, vs, hF, hr, hf, hm, hx, hy, hc, hva, hJn⟩ := hres
    have hcb := callBlockO_ok (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun hF
    simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
    erw [hcb]
    simp only [hr]
    have hfin : HeapUpd (fun j => st.heap.length ≤ j) st.heap s'.heap :=
      HeapUpd.mono (fun j (hj : j = st.heap.length) => Nat.le_of_eq hj.symm) ((HeapUpd.append _ _ _).trans hu)
    have hJf := hJe _ _ _ _ st.env hJn
    cases d
    · exact .inl ⟨vs, _, rfl, rfl, hva, hfin, by simpa using hJf⟩
    · exact .inr ⟨vs, _, rfl, rfl, hva, hfin, by simpa using hJf⟩
  · obtain ⟨s', hrun, hu, e, F', E, F, d, vs, hF, hr, hf, hm, hx, hy, hc, hva, hJn⟩ := hres
    have hcb := callBlockO_exc (st := St.mk E1 st.out (st.heap ++ [HeapObj.arr []]) st.frames) hrun
    simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
    erw [hcb]
    simp only [excFix_exc]
    refine ⟨_, rfl, heapUpd_alloc_mono hu, ?_⟩
    cases d
    · exact .inl ⟨vs, by simpa [popFrameSt] using hva, e, F, by simpa [popFrameSt] using hJn⟩
    · exact .inr ⟨vs, by simpa [popFrameSt] using hva, e, F, by simpa [popFrameSt] using hJn⟩

/-- **Enumerator の `drop_while` の一般の仕様**: 番地 `a` の Enumerator の `%each_pack` が、結果の配列（番地 `h.length`）を
書き換えてよい形で `n` 個の値を順に渡すなら（`ChunkYieldsW`）、`drop_while { ... }` は新しい配列を作り、ブロックの値が truthy でない
値が来るまで値を捨て、その値から後ろを全部集めて返す。印 `d`（捨てるのをやめたか）が立ったあとはブロックを呼ばない。
ブロックはヒープの末尾に足すだけとし、不変条件 `J i d vs` を、印が立っていないときはブロックの値 `v'` で
`J (i + 1) (!v'.truthy) (if v'.truthy then vs else vs ++ [v])` に進め（`hY`）、印が立っているときは `J (i + 1) true (vs ++ [v])` に
進める（`hD`）。 -/
theorem enumr_drop_while_yieldsW {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#drop_while&")
    (hpack : ChunkYieldsW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) (h ++ [.arr []]) n R)
    (Y : Blk) (st : St) (J : Nat → Bool → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i d vs s (e : Env), J i d vs s → J i d vs { s with env := e })
    (hJh : ∀ i d vs s (t : Heap), J i d vs s → J i d vs { s with heap := s.heap ++ t })
    (hJq : ∀ i d vs s (o : HeapObj), J i d vs s → J i d vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 false [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i false vs s → HeapUpd (fun j => h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        J (i + 1) (!v'.truthy) (if v'.truthy then vs else vs ++ [v]) s')
    (hD : ∀ i (_ : i < n) vs s v, J i true vs s → HeapUpd (fun j => h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v → J (i + 1) true (vs ++ [v]) s) :
    ∃ d vs s', table ms (k + 5) (blockName "Enumerator#drop_while") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ arrGet s'.heap h.length = some vs ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ J n d vs s' :=
  (enumr_drop_while_endW hms rfl Y st J hst hJe hJh hJq hJ0 hY hD).1 hpack

/-! ### 区切りごとに決まるブロックの値（`sel`）の場合 -/

theorem dropWhile_nil_of_all {α : Type} {p : α → Bool} : ∀ {l : List α}, l.all p = true → l.dropWhile p = []
  | [], _ => rfl
  | x :: l, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp [List.dropWhile, h.1, dropWhile_nil_of_all h.2]

theorem dropWhile_snoc_of_all {α : Type} {p : α → Bool} {x : α} : ∀ {l : List α}, l.all p = true →
    (l ++ [x]).dropWhile p = if p x then [] else [x]
  | [], _ => by cases h : p x <;> simp [List.dropWhile, h]
  | y :: l, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp [h.1, dropWhile_snoc_of_all h.2]

theorem dropWhile_snoc_of_not_all {α : Type} {p : α → Bool} {x : α} : ∀ {l : List α}, l.all p = false →
    (l ++ [x]).dropWhile p = l.dropWhile p ++ [x]
  | [], h => by simp at h
  | y :: l, h => by
      cases hy : p y
      · simp [List.dropWhile, hy]
      · simp only [List.all_cons, hy, Bool.true_and] at h
        simp [List.dropWhile, hy, dropWhile_snoc_of_not_all h]

/-- **Enumerator の `drop_while` の、ブロックの値が渡す値ごとに決まる場合**: `%each_pack` が `rs` の各要素を表す値を順に渡し
（`R i`）、ブロックの値の真偽が `sel rs[i]` なら、結果の配列の中身は `rs.dropWhile sel` を表す（`P`）。`P` は結果の配列の中身と
要素の列の対応で、ヒープの末尾が伸びても、結果の配列を書き換えても保たれ、渡された値を1つ足すと要素を1つ足したものになるとする。
ブロックは状態の不変条件 `I` を保ち、ヒープの末尾に足すだけのものとする。 -/
theorem enumr_drop_while_sel {α : Type} {ms : Methods} {k a : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (rs : List α) (sel : α → Bool) (P : Heap → List Value → List α → Prop)
    (hms : NoDef ms "Enumerator#drop_while&")
    (hpack : ChunkYieldsW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) (h ++ [.arr []]) rs.length R)
    (hPa : ∀ H vs l (t : Heap), P H vs l → P (H ++ t) vs l)
    (hPq : ∀ H vs l (o : HeapObj), P H vs l → P (H.set h.length o) vs l)
    (hP0 : ∀ H, P H [] [])
    (hPs : ∀ i (hi : i < rs.length) H vs l v, P H vs l → R i H v → P H (vs ++ [v]) (l ++ [rs[i]]))
    (Y : Blk) (st : St) (I : St → Prop) (hst : st.heap = h)
    (hIe : ∀ s (e : Env), I s → I { s with env := e })
    (hIh : ∀ s (t : Heap), I s → I { s with heap := s.heap ++ t })
    (hIq : ∀ s (o : HeapObj), I s → I { s with heap := s.heap.set h.length o })
    (hI0 : I st)
    (hY : ∀ i (hi : i < rs.length) s v, I s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → R i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ I s' ∧ v'.truthy = sel rs[i]) :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#drop_while") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ I s' ∧ arrGet s'.heap h.length = some vs ∧ P s'.heap vs (rs.dropWhile sel) ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap := by
  obtain ⟨d, vs, s', hrun, he, hva, hu, hI, -, hP⟩ := enumr_drop_while_yieldsW hms hpack Y st
    (fun i d vs s => I s ∧ d = !(rs.take i).all sel ∧ P s.heap vs ((rs.take i).dropWhile sel)) hst
    (fun _ _ _ _ e ⟨hi, hd, hp⟩ => ⟨hIe _ e hi, hd, hp⟩)
    (fun _ _ _ _ t ⟨hi, hd, hp⟩ => ⟨hIh _ t hi, hd, hPa _ _ _ t hp⟩)
    (fun _ _ _ _ o ⟨hi, hd, hp⟩ => ⟨hIq _ o hi, hd, hPq _ _ _ o hp⟩)
    ⟨hI0, by simp, by simpa using hP0 st.heap⟩
    (by
      intro i hi vs s v ⟨hIs, hd, hp⟩ hus hlt hv
      have hall : (rs.take i).all sel = true := by simpa using hd.symm
      obtain ⟨v', s', hy, he, ⟨t, ht⟩, hI', hg⟩ := hY i hi s v hIs hus hlt hv
      refine ⟨v', s', hy, he, ⟨t, ht⟩, hI', ?_, ?_⟩
      · rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.all_append, hall, hg]
        simp
      · rw [ht, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, dropWhile_snoc_of_all hall, ← hg]
        rw [dropWhile_nil_of_all hall] at hp
        by_cases hvt : v'.truthy = true
        · simp only [hvt, ite_true]
          exact hPa _ _ _ t hp
        · simp only [hvt, Bool.false_eq_true, ite_false]
          exact hPa _ _ _ t (by simpa using hPs i hi _ _ _ v hp hv))
    (by
      intro i hi vs s v ⟨hIs, hd, hp⟩ hus hlt hv
      have hall : (rs.take i).all sel = false := by simpa using hd.symm
      refine ⟨hIs, ?_, ?_⟩
      · rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.all_append, hall]
        simp
      · rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, dropWhile_snoc_of_not_all hall]
        exact hPs i hi _ _ _ v hp hv)
  refine ⟨vs, s', hrun, he, hI, hva, ?_, hu⟩
  rwa [List.take_of_length_le (Nat.le_refl _)] at hP

/-! ### 配列・Range の `each`、`chunk`・`chunk_while`・`slice_when` の Enumerator -/

/-- **配列の `each` の Enumerator の `drop_while`**: ブロックの値の真偽が要素 `x` について `sel x` なら、`sel` が truthy なあいだの
先頭の要素を捨てた残り（`ys.dropWhile sel`）の新しい配列を返す。ブロックは状態の不変条件 `I` を保ち、ヒープの末尾に足すだけとする。 -/
theorem enumr_arr_drop_while {ms : Methods} {k a b : Nat} {fs : List (String × Value)} {ys : List Value} {c : Ctx} {h : Heap}
    {sel : Value → Bool}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#drop_while&") (hf : fieldsGet h a = some fs)
    (hrecv : Env.lookup fs enumrRecv = .ref "Array" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "each") (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (Y : Blk) (st : St) (I : St → Prop) (hst : st.heap = h)
    (hIe : ∀ s (e : Env), I s → I { s with env := e })
    (hIh : ∀ s (t : Heap), I s → I { s with heap := s.heap ++ t })
    (hIq : ∀ s (o : HeapObj), I s → I { s with heap := s.heap.set h.length o })
    (hI0 : I st)
    (hY : ∀ i (hi : i < ys.length) s, I s → HeapUpd (fun j => h.length ≤ j) h s.heap → h.length < s.heap.length →
      ∃ v' s', Y [ys[i]] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ I s' ∧ v'.truthy = sel ys[i]) :
    ∃ s', table ms (k + 5) (blockName "Enumerator#drop_while") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ I s' ∧ arrGet s'.heap h.length = some (ys.dropWhile sel) ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap := by
  have hal : a < h.length := fieldsGet_lt hf
  have hbl : b < h.length := arrGet_lt ha
  obtain ⟨vs, s', hrun, he, hI, hva, hP, hu⟩ := enumr_drop_while_sel ys sel (fun _ vs l => vs = l) hms1
    (chunkYieldsW_of_packStopsW
      (arr_packStopsW (W := (· = h.length)) (k := k + 2) hms (by omega) (by omega) (fieldsGet_append_list hf _) hrecv hmeth
        (arrGet_append_list ha _) hfuel))
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ => rfl)
    (fun i _ H vs l v hp ⟨_, hv⟩ => by subst hp hv; rfl)
    Y st I hst hIe hIh hIq hI0 (fun i hi s v hIs hu hl ⟨_, hv⟩ => by subst hv; exact hY i hi s hIs hu hl)
  subst hP
  exact ⟨s', hrun, he, hI, hva, hu⟩

/-- **Range の `each` の Enumerator の `drop_while`**: 整数 `lo, lo + 1, ...` のうち、`sel` が truthy なあいだの先頭を捨てた残りの
新しい配列を返す。 -/
theorem enumr_range_drop_while {ms : Methods} {k a : Nat} {lo up : Int} {x : Bool} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {sel : Value → Bool} (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#drop_while&") (hf : fieldsGet h a = some fs)
    (hrecv : Env.lookup fs enumrRecv = .range lo up x)
    (hmeth : Env.lookup fs enumrMeth = .sym "each") (hfuel : rangeLen lo up x < c.fuel)
    (Y : Blk) (st : St) (I : St → Prop) (hst : st.heap = h)
    (hIe : ∀ s (e : Env), I s → I { s with env := e })
    (hIh : ∀ s (t : Heap), I s → I { s with heap := s.heap ++ t })
    (hIq : ∀ s (o : HeapObj), I s → I { s with heap := s.heap.set h.length o })
    (hI0 : I st)
    (hY : ∀ i (_ : i < rangeLen lo up x) s, I s → HeapUpd (fun j => h.length ≤ j) h s.heap → h.length < s.heap.length →
      ∃ v' s', Y [.int (lo + i)] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ I s' ∧
        v'.truthy = sel (.int (lo + i))) :
    ∃ s', table ms (k + 5) (blockName "Enumerator#drop_while") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ I s' ∧ arrGet s'.heap h.length = some ((rangeVals lo up x).dropWhile sel) ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap := by
  have hal : a < h.length := fieldsGet_lt hf
  obtain ⟨vs, s', hrun, he, hI, hva, hP, hu⟩ := enumr_drop_while_sel (rangeVals lo up x) sel (fun _ vs l => vs = l) hms1
    (chunkYieldsW_of_packStopsW
      (range_packStopsW (W := (· = h.length)) (k := k + 2) hms (by omega) (fieldsGet_append_list hf _) hrecv hmeth hfuel))
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ => rfl)
    (fun i _ H vs l v hp ⟨_, hv⟩ => by subst hp hv; rfl)
    Y st I hst hIe hIh hIq hI0 (fun i hi s v hIs hu hl ⟨_, hv⟩ => by
      subst hv
      have hi2 : i < rangeLen lo up x := by simpa using hi
      simpa [rangeVals_getElem] using hY i hi2 s hIs hu hl)
  subst hP
  exact ⟨s', hrun, he, hI, hva, hu⟩

/-- **`chunk` の Enumerator の `drop_while`**: 区切り `[キー, 要素の配列]` のうち、ブロックの値の真偽 `sel`（区切りごとに決まる）が
truthy なあいだの先頭を捨て、残りの区切りを順に並べた新しい配列を返す。 -/
theorem enumr_chunk_drop_while {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value} {sel : Value × List Value → Bool}
    (hms : NoDef ms "Enumerator#drop_while&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v)
    (Y : Blk) (st : St) (I : St → Prop) (hst : st.heap = h)
    (hIe : ∀ s (e : Env), I s → I { s with env := e })
    (hIh : ∀ s (t : Heap), I s → I { s with heap := s.heap ++ t })
    (hIq : ∀ s (o : HeapObj), I s → I { s with heap := s.heap.set h.length o })
    (hI0 : I st)
    (hY : ∀ i (hi : i < (chunkRuns (ks.zip ys)).length) s v, I s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → runRF (h.length + 1) (chunkRuns (ks.zip ys)) i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ I s' ∧
        v'.truthy = sel (chunkRuns (ks.zip ys))[i]) :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#drop_while") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ I s' ∧ arrGet s'.heap h.length = some vs ∧
      RunsAtF (h.length + 1) s'.heap vs ((chunkRuns (ks.zip ys)).dropWhile sel) ∧ HeapUpd (fun j => h.length ≤ j) h s'.heap :=
  enumr_drop_while_sel _ sel (RunsAtF (h.length + 1)) hms
    (enumr_chunk_packF (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hlen hfuel hkey hplain)
    (fun _ _ _ t hr => hr.append t) (fun _ _ _ o hr => hr.set_lt (by omega) o) (fun _ => by simp [RunsAtF])
    (fun _ _ _ _ _ _ hr hv => hr.snoc hv) Y st I hst hIe hIh hIq hI0 hY

/-- **`chunk_while`・`slice_when` の Enumerator の `drop_while`**（Proc の値は真偽だけを使う）: 区切りのうち、ブロックの値の真偽
`sel`（区切りごとに決まる）が truthy なあいだの先頭を捨て、残りの区切りを順に並べた新しい配列を返す。 -/
theorem enumr_slice_drop_while_v (inv : Bool) {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys : List Value} {g : Value → Value → Bool} {sel : List Value → Bool}
    (hms : NoDef ms "Enumerator#drop_while&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym (sliceYName inv))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode →
      HeapUpd (fun j => h.length ≤ j) h s.heap →
      ∃ v, table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok v, s) ∧ v.truthy = g a x)
    (Y : Blk) (st : St) (I : St → Prop) (hst : st.heap = h)
    (hIe : ∀ s (e : Env), I s → I { s with env := e })
    (hIh : ∀ s (t : Heap), I s → I { s with heap := s.heap ++ t })
    (hIq : ∀ s (o : HeapObj), I s → I { s with heap := s.heap.set h.length o })
    (hI0 : I st)
    (hY : ∀ i (hi : i < (sliceRuns (sliceCut inv g) ys).length) s v, I s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → sliceRF (h.length + 1) (sliceRuns (sliceCut inv g) ys) i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ I s' ∧
        v'.truthy = sel (sliceRuns (sliceCut inv g) ys)[i]) :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#drop_while") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ I s' ∧ arrGet s'.heap h.length = some vs ∧
      SliceAtF (h.length + 1) s'.heap vs ((sliceRuns (sliceCut inv g) ys).dropWhile sel) ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap :=
  enumr_drop_while_sel _ sel (SliceAtF (h.length + 1)) hms
    (enumr_slice_packF_v inv (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hfuel hcall)
    (fun _ _ _ t hr => hr.append t) (fun _ _ _ o hr => hr.set_lt (by omega) o) (fun _ => by simp [SliceAtF])
    (fun _ _ _ _ _ _ hr hv => hr.snoc hv) Y st I hst hIe hIh hIq hI0 hY

end SpinelSem
