import SpinelSem.MapExcLemmas
import SpinelSem.BlockCtlLemmas

/-!
# 段階115: `Array#reverse_each` と、ブロックなしの `reverse_each` の Enumerator

docs/decisions/2026-12-06-reverse-each.md。

- `whileLoop_count_err`: 回数の決まった while で、本体が例外などで抜けてよい形の不変条件
- `arr_reverse_each_stopsE`: **配列の `reverse_each`**（CRuby の `rb_ary_reverse_each` の写し `aryRevEachE`）は、配列を書き換えない
  ブロックに要素を後ろから（`xs.reverse`）渡す。ブロックは `break` か例外で抜けてよい（`ChunkStopsE`）
- `arr_reverse_each_enumr`: ブロックなしの `Array#reverse_each` は、配列の `reverse_each` を覚えた新しい Enumerator を作る
- `rev_enum_chunkStopsE`: その Enumerator の `%each_pack` も `xs.reverse` を順に渡す。`enumr_map_stopsE` などの一般の仕様に渡すと、
  `xs.reverse_each.map { ... }` などの仕様が出る
-/

namespace SpinelSem

/-- **回数の決まった while（本体が例外などで抜けてよい形）**: 不変条件 `P i`（`i` 回まわったあと）のもとで、`i < n` なら条件は真で、
本体は成功して `P (i + 1)` に進むか、`break`・`next` でない失敗 `e` で `Q e` を満たして抜ける。`i = n` なら条件は偽で `Fin` が
成り立つ。このとき、上限が `n - i` より大きければ、while は nil を返して `Fin` か、失敗 `e` で `Q e` になる。 -/
theorem whileLoop_count_err {cond body : RubyM Value} {c : Ctx} {n : Nat} (P : Nat → St → Prop) (Fin : St → Prop)
    (Q : Error → St → Prop)
    (hstep : ∀ i s, i ≤ n → P i s → ∃ vc s1, cond c s = (.ok vc, s1) ∧
      (i < n → vc.truthy = true ∧ ((∃ v s2, body c s1 = (.ok v, s2) ∧ P (i + 1) s2) ∨
        (∃ e s2, body c s1 = (.error e, s2) ∧ (∀ w, e ≠ .brk w) ∧ (∀ w, e ≠ .next w) ∧ Q e s2))) ∧
      (i = n → vc.truthy = false ∧ Fin s1)) :
    ∀ fuel i s, i ≤ n → n - i < fuel → P i s → ∃ r s', whileLoop cond body c fuel s = (r, s') ∧
      ((r = .ok .nil ∧ Fin s') ∨ (∃ e, r = .error e ∧ Q e s'))
  | 0, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | fuel + 1, i, s, hi, hf, hp => by
    obtain ⟨vc, s1, hc, ht, hfin⟩ := hstep i s hi hp
    rw [whileLoop_succ, hc, bindO_ok]
    by_cases hin : i < n
    · obtain ⟨hv, hb⟩ := ht hin
      rcases hb with ⟨v, s2, hb, hp2⟩ | ⟨e, s2, hb, hnb, hnn, hq⟩
      · simp only [hv, ite_true, hb, handleO_ok]
        exact whileLoop_count_err P Fin Q hstep fuel (i + 1) s2 hin (by omega) hp2
      · simp only [hv, ite_true, hb, handleO_error_other hnn hnb]
        exact ⟨_, _, rfl, .inr ⟨e, rfl, hq⟩⟩
    · obtain ⟨hv, hF⟩ := hfin (by omega)
      exact ⟨_, s1, by simp [hv], .inl ⟨rfl, hF⟩⟩

theorem builtinEnumTarget_aryRevEach :
    builtinEnumTarget? "Array#reverse_each&" = some (aryReverseEachM, true) := by
  with_unfolding_all rfl

/-- **配列の `reverse_each`（途中で止まりうる形）**: 番地 `b` の配列 `xs` を書き換えないブロック（`¬ W b`）に、要素を後ろから順に
（`xs.reverse` の順に）渡し、どれも値を返せば配列を返す。ブロックは `break` か例外で抜けてよく、そのときは `reverse_each` も同じ
失敗で終わる。添字 `%j` を長さから 1 ずつ減らすので、Spinel のモードでは長さが Integer に収まることを前提にする。 -/
theorem arr_reverse_each_stopsE {W : Nat → Prop} {ms : Methods} {k b : Nat} {xs : List Value} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Array#reverse_each&") (hbW : ¬ W b) (hb : arrGet h b = some xs)
    (hmode : c.mode = .cruby ∨ xs.length < 9223372036854775807) (hfuel : xs.length < c.fuel) :
    ChunkStopsE W (fun y st => table ms (k + 3) (blockName (methodKey "Array" "reverse_each")) [.ref "Array" b]
      { c with blk := some y } st) (fun _ => True) h xs.length (seqR xs.reverse) := by
  intro y st J Q _ hst hJ hJh h0 hy
  have hb' := hst.arrGet hbW hb
  obtain ⟨h1, h2, h3⟩ := hms
  dsimp only
  rw [table_succ]
  simp only [blockName, methodKey] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName]
  simp [builtinEnumTarget_aryRevEach, invokeBuiltinO, invokeBlockO, aryReverseEachM, enumMethod, Methods.find?]
  have hpr : (Expr.ite .blockGiven aryRevEachE (enumrNewE "reverse_each" .nil)).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [aryRevEachE, denote, rubym, selfVal, evalSelf, liftE, List.lookup, selfKey, denoteArgs_cons, denoteArgs_nil,
    dispatch_array, arraySendO, hb', blockMarker, blockGivenM_run]
  let n := xs.length
  let E : Nat → Env := fun j => [(enumJ, .int j), ("%block", Value.bool true), ("self", Value.ref "Array" b)]
  have hfits := fits_of_n hmode
  simp only [whileM]
  generalize hW : whileLoop _ _ _ _ _ = Wr
  let P : Nat → St → Prop := fun i s => s.env = E (n - i) ∧ HeapUpd W h s.heap ∧ J i s
  let Q' : Error → St → Prop := fun e s => ((∃ d w, e = .brkOut d w) ∧ Q e s) ∨
    (∃ cl m rv, e = .exc cl m rv ∧ ∀ E : Env, Q e { s with env := E })
  obtain ⟨r, s', hr, hcase⟩ : ∃ r s', Wr = (r, s') ∧ ((r = .ok .nil ∧ P n s') ∨ (∃ e, r = .error e ∧ Q' e s')) := by
    rw [← hW]
    refine whileLoop_count_err P (P n) Q' ?_ c.fuel 0 _ (Nat.zero_le _) (by omega) ⟨by simp [E, n, Env.set, enumJ], hst, hJ _ _ _ h0⟩
    intro i s hi ⟨hes, hhs, hJs⟩
    have hb2 : arrGet s.heap b = some xs := hhs.arrGet hbW hb
    have hf0 : Fits c.mode 0 := fits_of_or (.inr ⟨by decide, by decide⟩)
    have hf1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
    let c' : Ctx := { mode := c.mode, fuel := c.fuel, blk := some y }
    have hl0 : ∀ s : St, lit 0 c' s = (.ok (.int 0), s) := fun s => lit_run (c := c') hf0
    have hl1 : ∀ s : St, lit 1 c' s = (.ok (.int 1), s) := fun s => lit_run (c := c') hf1
    refine ⟨.bool (decide (((n - i : Nat) : Int) > 0)), s, ?_, ?_, ?_⟩
    · simp [rubym, var, hes, E, Env.lookup, List.lookup, enumJ, hl0, binop, binopO, evalBinOp_gt]
    · intro hin
      refine ⟨by simp; omega, ?_⟩
      have hj1 : Fits c.mode (((n - i : Nat) : Int) - 1) := by
        have := hfits (n - i - 1) (by omega)
        rw [show ((n - i : Nat) : Int) - 1 = ((n - i - 1 : Nat) : Int) by omega]; exact this
      have hv : xs[n - i - 1]'(by omega) = xs.reverse[i]'(by simp; omega) := by
        simp [List.getElem_reverse]; congr 1; omega
      have hJ1 := hJ i s (E (n - i - 1)) hJs
      have hc : ((n - i : Nat) : Int) - 1 = ((n - i - 1 : Nat) : Int) := by omega
      rcases hy i hin { env := E (n - i - 1), out := s.out, heap := s.heap, frames := s.frames } (xs[n - i - 1]'(by omega))
          hJ1 hhs ⟨by simp; omega, hv⟩ with
        ⟨v', s2, hy1, he2, hh2, hJ2⟩ | ⟨d, w, s2, hy1, -, hQ⟩ | ⟨cl, m, rv, s2, hy1, hQ⟩
      · left
        have hb3 : arrGet s2.heap b = some xs := (hhs.trans hh2).arrGet hbW hb
        refine ⟨.nil, s2, ?_, ?_⟩
        · simp [rubym, var, hes, E, Env.lookup, List.lookup, enumJ, hl1, binop, binopO, evalBinOp_sub hj1, assign, Env.set,
            denoteArgs_cons, denoteArgs_nil, denote, selfVal, evalSelf, liftE, selfKey, dispatch_array, arraySendO, hb2,
            arrIndex, normIndex, yieldM, yieldO, blockMarker, hc]
          dsimp only [E, enumJ] at hy1 he2
          have hlt : n - i - 1 < xs.length := by omega
          have hneg : ¬ (((n - i - 1 : Nat) : Int) < 0) := by omega
          simp only [hneg, ite_false, Int.toNat_natCast]
          rw [ite_eq_left (by omega), List.getElem?_eq_getElem hlt, Option.getD_some, hy1]
          simp [he2, List.lookup, dispatch_array, arraySendO, hb3, evalBinOp_lt]
          omega
        · exact ⟨by rw [he2, Nat.sub_add_eq], hhs.trans hh2, hJ2⟩
      all_goals
        right
        have hneg : ¬ (((n - i - 1 : Nat) : Int) < 0) := by omega
        have hlt : n - i - 1 < xs.length := by omega
        dsimp only [E, enumJ] at hy1
      · refine ⟨.brkOut d w, s2, ?_, fun _ h => Error.noConfusion h, fun _ h => Error.noConfusion h, Or.inl ⟨⟨d, w, rfl⟩, hQ⟩⟩
        simp [rubym, var, hes, E, Env.lookup, List.lookup, enumJ, hl1, binop, binopO, evalBinOp_sub hj1, assign, Env.set,
          denoteArgs_cons, denoteArgs_nil, denote, selfVal, evalSelf, liftE, selfKey, dispatch_array, arraySendO, hb2,
          arrIndex, normIndex, yieldM, yieldO, blockMarker, hc]
        simp only [hneg, ite_false, Int.toNat_natCast]
        rw [ite_eq_left (by omega), List.getElem?_eq_getElem hlt, Option.getD_some, hy1]
        rfl
      · refine ⟨.exc cl m rv, s2, ?_, fun _ h => Error.noConfusion h, fun _ h => Error.noConfusion h, Or.inr ⟨cl, m, rv, rfl, hQ⟩⟩
        simp [rubym, var, hes, E, Env.lookup, List.lookup, enumJ, hl1, binop, binopO, evalBinOp_sub hj1, assign, Env.set,
          denoteArgs_cons, denoteArgs_nil, denote, selfVal, evalSelf, liftE, selfKey, dispatch_array, arraySendO, hb2,
          arrIndex, normIndex, yieldM, yieldO, blockMarker, hc]
        simp only [hneg, ite_false, Int.toNat_natCast]
        rw [ite_eq_left (by omega), List.getElem?_eq_getElem hlt, Option.getD_some, hy1]
        rfl
    · intro hn
      subst hn
      refine ⟨by simp [n], ?_, hhs, ?_⟩
      · rw [hes]
      · exact hJs
  rw [hr]
  rcases hcase with ⟨rfl, hes', hhs', hJn⟩ | ⟨e, rfl, ⟨⟨d, w, rfl⟩, hQ⟩ | ⟨cl, m, rv, rfl, hQ⟩⟩
  · refine ⟨.ok (.ref "Array" b), { s' with env := st.env }, ?_, .inl ⟨⟨_, rfl⟩, rfl, hhs', hJ _ _ _ hJn⟩⟩
    simp [hes', E, List.lookup, enumJ]
  · exact ⟨_, s', by simp [bindO], .inr ⟨_, rfl, hQ⟩⟩
  · refine ⟨.error (.exc cl m rv), s', by simp [bindO], .inr ⟨_, rfl, ?_⟩⟩
    simpa using hQ s'.env

/-! ## ブロックなしの `reverse_each` の Enumerator -/

/-- 番地 `a` の Enumerator が、番地 `b` の配列の `reverse_each` を覚えている（位置・`peek` で覚えた値・終わった印は問わない）。 -/
def RevEnumRecv (h : Heap) (a b : Nat) : Prop :=
  ∃ fs, fieldsGet h a = some fs ∧ Env.lookup fs enumrRecv = .ref "Array" b ∧ Env.lookup fs enumrMeth = .sym "reverse_each"

/-- 配列の `reverse_each` の Enumerator（番地 `a`）の `%each_pack` は、受けた値をそのまま `yield` するブロックをつけて、配列の
`reverse_each` を呼ぶ（`enumr_aseq_pack_unfold` の `reverse_each` 版）。 -/
theorem enumr_rev_pack_unfold {ms : Methods} {k a b : Nat} {fs : List (String × Value)}
    {c : Ctx} {Y : Blk} {st : St} (hms0 : NoDef ms "Enumerator#%each_pack&") (hf : fieldsGet st.heap a = some fs)
    (hrecv : Env.lookup fs enumrRecv = .ref "Array" b) (hmeth : Env.lookup fs enumrMeth = .sym "reverse_each") :
    table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some Y } st =
      blockCallEnd st.env (callBlockO (table ms (k + 3) (blockName (methodKey "Array" "reverse_each")) [.ref "Array" b]
        { c with blk := some (fwdBlk (table ms (k + 3)) c [enumX, enumY] Y) })
        { st with env := [("%block", .bool true), ("self", .ref "Enumerator" a)] }) := by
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
  have hcs : caseSelect c.mode (Value.sym "reverse_each") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 23 := by
    cases c.mode <;> rfl
  simp only [hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE true)) _ 23 (by decide)]
  simp [enumrKinds, enumrCallE, aseqName, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv,
    denoteArgs_nil, List.lookup]
  rw [sendBlock_array_enum _ _ (by decide)]
  rfl

/-- **配列の `reverse_each` の Enumerator の `%each_pack`（Enumerator 自身を書き換えてよく、例外で抜けてよい形）**: 番地 `a` の
Enumerator が番地 `b` の配列の `reverse_each` を覚えていれば（呼ぶときの状態の前提 `RevEnumRecv`）、`%each_pack` は配列の要素を
後ろから順に（`xs.reverse`）ブロックに渡す。ブロックは途中で `break` か例外で抜けてよい。覚えた配列とメソッドを読むのは呼んだときの
1回だけなので、ブロックは Enumerator の番地 `a` を書き換えてよい（`W a` でもよい）。配列 `b` は書き換えない。 -/
theorem rev_enum_chunkStopsE {W : Nat → Prop} {ms : Methods} {k a b : Nat} {xs : List Value} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#reverse_each&") (hbW : ¬ W b)
    (hb : arrGet h b = some xs) (hmode : c.mode = .cruby ∨ xs.length < 9223372036854775807) (hfuel : xs.length < c.fuel) :
    ChunkStopsE W (fun y st => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } st) (fun st => RevEnumRecv st.heap a b) h xs.length (seqR xs.reverse) :=
  chunkStopsE_layer (ls := [enumX, enumY]) (table ms (k + 3)) c
    (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v) (arr_reverse_each_stopsE hms1 hbW hb hmode hfuel)
    (fun _ _ ⟨_, hf, hrecv, hmeth⟩ _ => enumr_rev_pack_unfold hms0 hf hrecv hmeth) ⟨rfl, rfl, by simp [enumX, enumY]⟩

theorem builtinEnumTarget_aryRevEachPlain :
    builtinEnumTarget? "Array#reverse_each" = some (aryReverseEachM, false) := by
  with_unfolding_all rfl

/-- **ブロックなしの `Array#reverse_each`**: 新しい Enumerator（番地はヒープの末尾）を作り、配列の `reverse_each` を覚える。 -/
theorem arr_reverse_each_enumr {ms : Methods} {k b : Nat} {c : Ctx} {st : St} (hms : EnumrFree ms)
    (hr : NoDef ms "Array#reverse_each") :
    ∃ fs, dispatch (table ms (k + 2)) (.ref "Array" b) "reverse_each" [] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      RevEnumRecv (st.heap ++ [.fields fs]) st.heap.length b := by
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h4, h5, h6⟩ := hms "Enumerator#initialize" (by decide)
  have hfb : enumFallback "Array" "reverse_each" false = true := by decide
  simp [dispatch, dispatchO, hfb]
  rw [table_succ]
  simp [invokeO, methodKey, h1, h2, h3, procCallName, builtinEnumTarget_aryRevEachPlain, invokeBuiltinO, invokeDefO,
    aryReverseEachM, enumMethod, enumrNewE]
  have hpr : (Expr.ite .blockGiven aryRevEachE (enumrNewE "reverse_each" .nil)).hasProcRet = false := by decide
  simp only [enumrNewE] at hpr
  simp only [hpr, withHomeO_false]
  simp [denote, rubym, selfVal, evalSelf, liftE, selfKey, denoteArgs_cons, denoteArgs_nil, newObj, ctorName,
    methodKey, blockGivenM, blockMarker, List.lookup, table_succ]
  simp [List.lookup, invokeO, h4, h5, h6, procCallName, builtinEnumTarget_enumrInit, invokeBuiltinO, invokeDefO, enumrInitM]
  have hpr2 : ((Expr.assign ctorKey ((Expr.var ctorKey).send "%alloc" [])).seq
                    ((Expr.ivarSet enumrRecv (Expr.var cmpA)).seq
                      ((Expr.ivarSet enumrMeth (Expr.var cmpB)).seq
                        ((Expr.ivarSet enumrArg (Expr.var enumE3)).seq (Expr.var ctorKey))))).hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [denote, rubym, dispatch, dispatchO, allocName, allocO, ivarSet, ivarSetO, curRef, List.lookup, ctorKey, cmpA, cmpB,
    enumE3, Env.set, List.filter, fieldsGet, St.setHeap, denoteArgs_nil, enumrArg, enumrMeth, enumrRecv, Env.lookup]
  refine ⟨[("@%arg", Value.nil), ("@%meth", Value.sym "reverse_each"), ("@%recv", Value.ref "Array" b)], by simp [fieldsGet],
    ?_, ?_⟩ <;> simp [Env.lookup, List.lookup, enumrRecv, enumrMeth]

end SpinelSem
