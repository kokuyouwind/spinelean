import SpinelSem.ArrFindLemmas
import SpinelSem.ArrayBlockLemmas
import SpinelSem.ElemsEachPushLemmas


/-!
# 組み込みの Array の `delete_if`（ブロックつき）の一般の仕様

`Array#delete_if` は `builtinEnumTable` の本体（`aryKeepE "delete_if" false`。CRuby の `reject_bang_i` と
後始末の `select_bang_ensure`）で動く。添字 `%i` で調べ、残す要素を `%j` の位置に詰めていく繰り返しと、
最後に長さを `%j` にそろえる `pop` を、繰り返しの不変条件（先頭 `i` 個から残した要素 `delKept`）で示す。

- `arr_delete_if_pure`: ブロックが状態を変えずに要素 `x` について `q x` を返すなら、`delete_if` は自分を返し、
  配列の中身を `q x` が偽の要素だけにする。積んだ変数・出力は変えない。後始末の `pop` は取り除いた要素の新しい配列を
  ヒープの末尾に作るので、ヒープはほかの番地を変えずに伸びることがある
- `arr_pop_n_run`: `pop(m)`（`m` は long に収まる）は末尾 `m` 個の新しい配列を返し、残りを自分にする
-/

namespace SpinelSem

section DeleteIf

/-- 先頭 `i` 個のうち、ブロックが偽を返して残る要素。 -/
def delKept (q : Value → Value) (xs : List Value) (i : Nat) : List Value := (xs.take i).filter (fun x => !(q x).truthy)

theorem delKept_length_le (q : Value → Value) (xs : List Value) (i : Nat) : (delKept q xs i).length ≤ i := by
  unfold delKept
  exact Nat.le_trans (List.length_filter_le _ _) (by simp; omega)

theorem delKept_succ (q : Value → Value) (xs : List Value) {i : Nat} (hi : i < xs.length) :
    delKept q xs (i + 1) = if (q xs[i]).truthy then delKept q xs i else delKept q xs i ++ [xs[i]] := by
  unfold delKept
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.filter_append]
  cases h : (q xs[i]).truthy <;> simp [h]

theorem append_drop_getElem {xs K : List Value} {i : Nat} (hK : K.length ≤ i) (hi : i < xs.length) :
    (K ++ xs.drop K.length)[i]'(by simp; omega) = xs[i] := by
  rw [List.getElem_append_right (by omega)]
  simp only [List.getElem_drop]
  congr 1; omega

theorem append_drop_cons {xs K : List Value} (h : K.length < xs.length) :
    K ++ xs.drop K.length = K ++ xs[K.length] :: xs.drop (K.length + 1) := by
  rw [List.drop_eq_getElem_cons h]

theorem arrSet_append_drop {xs K : List Value} (h : K.length < xs.length) (v : Value) :
    arrSet (K ++ xs.drop K.length) K.length v = .ok (K ++ v :: xs.drop (K.length + 1)) := by
  have hl : (K ++ xs.drop K.length).length = xs.length := by simp; omega
  have hn : normIndex (K ++ xs.drop K.length).length (K.length : Int) = K.length := by
    unfold normIndex; rw [ite_eq_right (by omega)]
  simp only [arrSet, hn]
  rw [ite_eq_right (by omega), ite_eq_left (by rw [hl]; omega)]
  simp only [Int.toNat_natCast]
  rw [List.set_append_right _ _ (by omega)]
  simp only [Nat.sub_self]
  conv => lhs; rw [List.drop_eq_getElem_cons h]
  rfl

end DeleteIf

theorem arr_pop_n_run {mode : IntMode} {st : St} {a : Nat} {ys : List Value} {hp : Heap} (hh : st.heap = hp)
    (h : arrGet hp a = some ys) {m : Nat} (hm : m < 9223372036854775807) :
    arraySendO mode a "pop" [.int m] st =
      allocO "Array" (.arr (ys.drop (ys.length - m))) (st.setHeap a (.arr (ys.take (ys.length - m)))) := by
  subst hh
  have hi : inInt64 (m : Int) = true := by
    unfold inInt64 int64Min int64Max; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have h0 : ¬ ((m : Int) < 0) := by omega
  have e : arraySendO mode a "pop" [.int m] st = arraySendRest mode a ys "pop" [.int m] st := by
    simp only [arraySendO, h]; rfl
  rw [e]
  have e2 : arraySendRest mode a ys "pop" [.int m] st =
      (if !inInt64 (m : Int) then (.error (.outOfModel "Array#pop with an Integer that is not a long"), st)
       else if (m : Int) < 0 then (.error (.exc "ArgumentError" "negative array size"), st)
       else allocO "Array" (.arr (ys.drop (ys.length - (m : Int).toNat))) (st.setHeap a (.arr (ys.take (ys.length - (m : Int).toNat))))) := rfl
  rw [e2]
  simp only [hi, h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Int.toNat_natCast]

theorem builtinEnumTarget_aryDeleteIf :
    builtinEnumTarget? "Array#delete_if&" =
      some (enumMethod "Array" "delete_if" [] [] (.seq (aryKeepE "delete_if" false) .self), true) := by
  with_unfolding_all rfl

theorem arr_delete_if_pure {ms : Methods} {k b : Nat} {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value}
    (hms : NoDef ms "Array#delete_if&") (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs)
    (hfuel : xs.length < c.fuel) (hsmall : xs.length < 9223372036854775807)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → ub [x] s = (.ok (q x), s)) :
    ∃ st', table ms (k + 3) (blockName (methodKey "Array" "delete_if")) [.ref "Array" b] c st = (.ok (.ref "Array" b), st') ∧
      arrGet st'.heap b = some (xs.filter (fun x => !(q x).truthy)) ∧ st'.env = st.env ∧ st'.out = st.out ∧
      st'.frames = st.frames ∧ st.heap.length ≤ st'.heap.length ∧
      ∀ p, p < st.heap.length → p ≠ b → st'.heap[p]? = st.heap[p]? := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [blockName, methodKey] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName]
  simp [builtinEnumTarget_aryDeleteIf, invokeBuiltinO, invokeBlockO, enumMethod, Methods.find?]
  have hpr : (Expr.seq (aryKeepE "delete_if" false) .self).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [aryKeepE, enumNeedBlockE, aryIncE, arySelfAtE, aryKeepEnsureE, denote, rubym, selfVal, evalSelf, liftE, List.lookup, selfKey,
    blockMarker, blockGivenM_run]
  simp only [ensureM, RubyM.bind_run]
  generalize hW : whileM _ _ c _ = WL
  let n := xs.length
  let K : Nat → List Value := delKept q xs
  let P : Nat → St → Prop := fun i s => i ≤ n ∧ List.lookup "%i" s.env = some (.int i) ∧
    List.lookup "%j" s.env = some (.int (K i).length) ∧ List.lookup "%block" s.env = some (.bool true) ∧
    List.lookup "self" s.env = some (.ref "Array" b) ∧ s.out = st.out ∧ s.frames = st.frames ∧
    s.heap = st.heap.set b (.arr (K i ++ xs.drop (K i).length))
  have hbl : b < st.heap.length := arrGet_lt ha
  have hfits := fits_of_n (m := c.mode) (Or.inr hsmall)
  have hf1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
  have hlen : ∀ i, i ≤ n → (K i ++ xs.drop (K i).length).length = n := by
    intro i hi; have := delKept_length_le q xs i; simp [K, n]; omega
  have harr : ∀ i s, P i s → arrGet s.heap b = some (K i ++ xs.drop (K i).length) := by
    intro i s hP; rw [hP.2.2.2.2.2.2.2]; exact arrGet_set_self hbl _
  obtain ⟨r, s', hr, hcase⟩ : ∃ r s', WL = (r, s') ∧ ((r = .ok .nil ∧ P n s') ∨ (∃ e, r = .error e ∧ False)) := by
    rw [← hW]
    refine whileLoop_count_err P (P n) (fun _ _ => False) ?_ c.fuel 0 _ (Nat.zero_le _) (by omega) ?_
    · intro i s hi hP
      obtain ⟨-, hli, hlj, hlb, hls, hso, hsf, hsh⟩ := hP
      have ha2 := harr i s ⟨hi, hli, hlj, hlb, hls, hso, hsf, hsh⟩
      refine ⟨.bool (decide ((i : Int) < n)), s, ?_, ?_, ?_⟩
      · simp [rubym, var, Env.lookup_of_lookup hli, selfVal, evalSelf, liftE, selfKey, hls, denoteArgs_nil,
          dispatch_array, arraySendO, ha2, hlen i hi, evalBinOp_lt, enumI]
        done
      · intro hin
        refine ⟨by simp [n, hin], .inl ?_⟩
        have hKi := delKept_length_le q xs i
        have hxi : (K i ++ xs.drop (K i).length)[i]'(by rw [hlen i hi]; exact hin) = xs[i] := append_drop_getElem hKi hin
        have hidx : arrIndex (K i ++ xs.drop (K i).length) i = xs[i] := by
          rw [arrIndex_of_lt _ (by rw [hlen i hi]; exact hin), hxi]
        have hmem : xs[i] ∈ xs := List.getElem_mem hin
        let s1 : St := { s with env := s.env.set enumX xs[i] }
        have hy1 : ub [xs[i]] s1 = (.ok (q xs[i]), s1) := hq _ hmem s1 hsf
        have hfi1 : Fits c.mode ((i : Int) + 1) := by have := hfits (i + 1) (by omega); simpa using this
        have hlb1 : List.lookup blockMarker s1.env = some (.bool true) := by
          simp only [s1]; rw [lookup_set_ne _ _ (by decide)]; exact hlb
        simp only [RubyM.bind_run, selfVal, evalSelf, liftE, selfKey, hls, bindO_ok, denoteArgs_cons, denoteArgs_nil,
          denote, var, Env.lookup_of_lookup hli, enumI]
        rw [dispatch_array, arr_index_run (st := s) rfl ha2, hidx]
        simp only [bindO_ok, assign_run]
        rw [show ({ s with env := s.env.set enumX xs[i] } : St) = s1 from rfl]
        simp only [Env.lookup_set_self, bindO_ok, yieldM_run hc hlb1, hy1]
        have hli1 : List.lookup "%i" s1.env = some (.int i) := by simp only [s1]; rw [lookup_set_ne _ _ (by decide)]; exact hli
        have hlj1 : List.lookup "%j" s1.env = some (.int (K i).length) := by
          simp only [s1]; rw [lookup_set_ne _ _ (by decide)]; exact hlj
        have hls1 : List.lookup "self" s1.env = some (.ref "Array" b) := by
          simp only [s1]; rw [lookup_set_ne _ _ (by decide)]; exact hls
        have hK1 := delKept_succ q xs hin
        -- 最後の `i += 1`
        have tail : ∀ s3 : St, List.lookup "%i" s3.env = some (.int i) →
            bindO (lit 1 c s3) (fun a st'_1 => bindO (binop BinOp.add (s3.env.lookup "%i") a c st'_1) fun a st' =>
              (Except.ok a, { env := st'.env.set "%i" a, out := st'.out, heap := st'.heap, frames := st'.frames })) =
            (.ok (.int ((i : Int) + 1)), { s3 with env := s3.env.set "%i" (.int ((i : Int) + 1)) }) := by
          intro s3 h3
          simp [lit_run hf1, Env.lookup_of_lookup h3, binop, binopO, evalBinOp_add hfi1, liftE]
        by_cases hqt : (q xs[i]).truthy = true
        · have hKe : K (i + 1) = K i := by simp only [K, hK1, hqt, ite_true]
          refine ⟨.int ((i : Int) + 1), { s1 with env := s1.env.set "%i" (.int ((i : Int) + 1)) }, ?_, ?_⟩
          · simp only [hqt, ite_true, pure]
            exact tail s1 hli1
          · refine ⟨by omega, by simp [lookup_set_self], ?_, ?_, ?_, hso, hsf, ?_⟩
            · rw [lookup_set_ne _ _ (by decide), hlj1, hKe]
            · rw [lookup_set_ne _ _ (by decide)]; exact hlb1
            · rw [lookup_set_ne _ _ (by decide)]; exact hls1
            · simp only [s1]; rw [hsh, hKe]
        · have hqf : (q xs[i]).truthy = false := by simpa using hqt
          have hKe : K (i + 1) = K i ++ [xs[i]] := by simp only [K, hK1, hqf]; simp
          have hKi' : (K i).length ≤ i := hKi
          have hjn : (K i).length < n := by omega
          have hfj1 : Fits c.mode (((K i).length : Int) + 1) := by have := hfits ((K i).length + 1) (by omega); simpa using this
          have hL : K (i + 1) ++ xs.drop (K (i + 1)).length = K i ++ xs[i] :: xs.drop ((K i).length + 1) := by
            rw [hKe]; simp
          have hstep1 : ∀ s3 : St, List.lookup "%j" s3.env = some (.int (K i).length) →
              bindO (var enumJ c s3) (fun x st' => bindO (lit 1 c st') fun x_2 st'_1 =>
                bindO (binop BinOp.add x x_2 c st'_1) fun a st' => assign enumJ a c st') =
              (.ok (.int (((K i).length : Int) + 1)), { s3 with env := s3.env.set "%j" (.int (((K i).length : Int) + 1)) }) := by
            intro s3 h3
            simp [var_run, enumJ, Env.lookup_of_lookup h3, lit_run hf1, binop, binopO, evalBinOp_add hfj1, liftE, assign_run]
          by_cases hij : i = (K i).length
          · refine ⟨.int ((i : Int) + 1), { s1 with env := (s1.env.set "%j" (.int (((K i).length : Int) + 1))).set "%i" (.int ((i : Int) + 1)) }, ?_, ?_⟩
            · simp only [hqt, Bool.false_eq_true, ite_false, RubyM.bind_run, var_run, Env.lookup_of_lookup hli1, enumJ,
                Env.lookup_of_lookup hlj1, bindO_ok]
              simp only [binop, binopO, evalBinOp_ne, liftE, ← hij, ne_eq, not_true_eq_false, decide_false, bindO_ok]
              have hli2 : (s1.env.set "%j" (.int (((K i).length : Int) + 1))).lookup "%i" = .int i := by
                rw [Env.lookup_set_of_ne _ _ (by decide)]; exact Env.lookup_of_lookup hli1
              simp [Value.truthy, lit_run hf1, Env.lookup_of_lookup hlj1, evalBinOp_add hfj1,
                evalBinOp_add hfi1, hli2, assign_run]
              rw [← hij]
            · have hlen1 : (K (i + 1)).length = (K i).length + 1 := by rw [hKe]; simp
              refine ⟨by omega, by simp [lookup_set_self], ?_, ?_, ?_, hso, hsf, ?_⟩
              · rw [lookup_set_ne _ _ (by decide), lookup_set_self, hlen1]; simp
              · rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hlb1
              · rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hls1
              · show s.heap = _
                rw [hsh, hL, append_drop_cons (by simp [n] at hjn; exact hjn)]
                congr 4
                simp only [← hij]
          · have hjn' : (K i).length < xs.length := hjn
            let Lnew := K i ++ xs[i] :: xs.drop ((K i).length + 1)
            have ha1 : arrGet s1.heap b = some (K i ++ xs.drop (K i).length) := ha2
            refine ⟨.int ((i : Int) + 1), { s1 with env := (s1.env.set "%j" (.int (((K i).length : Int) + 1))).set "%i" (.int ((i : Int) + 1)), heap := s1.heap.set b (.arr Lnew) }, ?_, ?_⟩
            · have hne : ((i : Int) ≠ ((K i).length : Int)) := by omega
              simp only [hqt, Bool.false_eq_true, ite_false, RubyM.bind_run, var_run, Env.lookup_of_lookup hli1, enumJ,
                Env.lookup_of_lookup hlj1, bindO_ok]
              simp only [binop, binopO, evalBinOp_ne, liftE, hne, ne_eq, not_false_eq_true, decide_true, bindO_ok, Value.truthy,
                ]
              have hlx1 : List.lookup enumX s1.env = some xs[i] := lookup_set_self _ _ _
              simp only [↓reduceIte]
              simp only [RubyM.bind_run, selfVal, evalSelf, liftE, selfKey, hls1, bindO_ok, denoteArgs_cons, denoteArgs_nil, denote, var,
                Env.lookup_of_lookup hlj1, Env.lookup_of_lookup hlx1]
              rw [dispatch_array, arr_set_run (st := s1) rfl ha1 (arrSet_append_drop hjn' xs[i])]
              have hli2 : (s1.env.set "%j" (.int (((K i).length : Int) + 1))).lookup "%i" = .int i := by
                rw [Env.lookup_set_of_ne _ _ (by decide)]; exact Env.lookup_of_lookup hli1
              simp [St.setHeap, lit_run hf1, Env.lookup_of_lookup hlj1, evalBinOp_add hfj1,
                evalBinOp_add hfi1, hli2, assign_run, Lnew]
            · have hlen1 : (K (i + 1)).length = (K i).length + 1 := by rw [hKe]; simp
              refine ⟨by omega, by simp [lookup_set_self], ?_, ?_, ?_, hso, hsf, ?_⟩
              · rw [lookup_set_ne _ _ (by decide), lookup_set_self, hlen1]; simp
              · rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hlb1
              · rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hls1
              · show s.heap.set b _ = _
                rw [hsh, hL, List.set_set]
      · intro hn
        refine ⟨by simp [n, hn], ?_⟩
        subst hn
        exact ⟨Nat.le_refl _, hli, hlj, hlb, hls, hso, hsf, hsh⟩
    · refine ⟨Nat.zero_le _, by simp [enumI, enumJ, Env.set, List.lookup], by simp [enumI, enumJ, Env.set, K, delKept],
        by simp [enumI, enumJ, Env.set, List.lookup], by simp [enumI, enumJ, Env.set, List.lookup], rfl, rfl, ?_⟩
      simp only [K, delKept, List.take_zero, List.filter_nil, List.length_nil, List.drop_zero, List.nil_append]
      exact (heap_set_arrGet ha).symm
  obtain ⟨rfl, hP⟩ : r = .ok .nil ∧ P n s' := hcase.resolve_right (fun ⟨_, _, h⟩ => h)
  obtain ⟨-, hli, hlj, hlb, hls, hso, hsf, hsh⟩ := hP
  have hKn : K n = xs.filter (fun x => !(q x).truthy) := by simp only [K, delKept, n, List.take_length]
  have hjle : (K n).length ≤ n := delKept_length_le q xs n
  have ha2 := harr n s' ⟨Nat.le_refl _, hli, hlj, hlb, hls, hso, hsf, hsh⟩
  have hlenn := hlen n (Nat.le_refl _)
  rw [hr]
  simp only [bindO_ok, var_run, enumI, enumJ, Env.lookup_of_lookup hli, Env.lookup_of_lookup hlj, binop, binopO, evalBinOp_eq, liftE]
  by_cases hjn : (K n).length = n
  · have hdrop : xs.drop (K n).length = [] := by rw [hjn]; simp [n]
    rw [hdrop, List.append_nil] at ha2 hsh hlenn
    simp only [hjn, decide_true, truthy_bool, ↓reduceIte, RubyM.pure_run, ensureO, bindO_ok, selfVal, evalSelf, liftE, selfKey, hls,
      denoteArgs_nil]
    rw [dispatch_array]
    simp only [arraySendO, ha2, hlenn, bindO_ok, assign_run, andM_run, enumN,
      ]
    have hjN : (s'.env.set "%n" (.int n)).lookup "%j" = .int (K n).length := by
      rw [Env.lookup_set_of_ne _ _ (by decide)]; exact Env.lookup_of_lookup hlj
    have hnN : (s'.env.set "%n" (.int n)).lookup "%n" = .int n := Env.lookup_set_self _ _ _
    simp only [RubyM.bind_run, var_run, hjN, hnN, bindO_ok, binop, binopO, evalBinOp_lt, liftE, truthy_bool, hjn, Int.lt_irrefl,
      decide_false, Bool.false_eq_true, ↓reduceIte, RubyM.pure_run]
    rw [lookup_set_ne _ _ (by decide), hls]
    refine ⟨_, rfl, ?_, rfl, hso, hsf, ?_, ?_⟩
    · show arrGet s'.heap b = _
      rw [ha2, hKn]
    · show _ ≤ s'.heap.length
      rw [hsh, List.length_set]; exact Nat.le_refl _
    · intro p _ hpb
      show s'.heap[p]? = _
      rw [hsh, List.getElem?_set_ne (Ne.symm hpb)]
  · have hjlt : (K n).length < n := by omega
    have hne : ¬((n : Int) = ((K n).length : Int)) := by omega
    simp only [hne, decide_false, truthy_bool, Bool.false_eq_true, ↓reduceIte, ensureO, bindO_ok, selfVal, evalSelf, liftE,
      selfKey, hls, denoteArgs_nil]
    rw [dispatch_array]
    simp only [arraySendO, ha2, hlenn, bindO_ok, assign_run, andM_run]
    have hjN : (s'.env.set "%n" (.int n)).lookup "%j" = .int (K n).length := by
      rw [Env.lookup_set_of_ne _ _ (by decide)]; exact Env.lookup_of_lookup hlj
    have hiN : (s'.env.set "%n" (.int n)).lookup "%i" = .int n := by
      rw [Env.lookup_set_of_ne _ _ (by decide)]; exact Env.lookup_of_lookup hli
    have hnN : (s'.env.set "%n" (.int n)).lookup "%n" = .int n := Env.lookup_set_self _ _ _
    have hsN : List.lookup "self" (s'.env.set "%n" (.int n)) = some (.ref "Array" b) := by
      rw [lookup_set_ne _ _ (by decide), hls]
    have hfs : Fits c.mode ((n : Int) - ((K n).length : Int)) := by
      have := hfits (n - (K n).length) (by omega); rw [Int.ofNat_sub (by omega)] at this; exact this
    simp only [RubyM.bind_run, hjN, hiN, hnN, enumN, bindO_ok, binop, binopO, evalBinOp_lt, liftE, truthy_bool,
      Int.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, Int.ofNat_lt.mpr hjlt, decide_true, selfVal, evalSelf, selfKey,
      hsN, denoteArgs_cons, denoteArgs_nil, denote, var, evalBinOp_sub hfs]
    rw [← Int.ofNat_sub (by omega), dispatch_array,
      arr_pop_n_run (st := { env := s'.env.set "%n" (.int n), out := s'.out, heap := s'.heap, frames := s'.frames }) rfl ha2
        (by omega)]
    simp only [hlenn, Nat.sub_sub_self (Nat.le_of_lt hjlt), List.take_left', allocO, St.setHeap, bindO_ok, hsN, catchRetO_ok]
    have hbl' : b < (s'.heap.set b (.arr (K n))).length := by rw [List.length_set, hsh, List.length_set]; exact hbl
    refine ⟨_, rfl, ?_, rfl, hso, hsf, ?_, ?_⟩
    · show arrGet (List.set s'.heap b (HeapObj.arr (K n)) ++ _) b = _
      rw [arrGet_append hbl', arrGet_set_self (by rw [hsh, List.length_set]; exact hbl), hKn]
    · show _ ≤ List.length (List.set s'.heap b (HeapObj.arr (K n)) ++ _)
      rw [List.length_append, List.length_set, hsh, List.length_set]; omega
    · intro p hp hpb
      show (List.set s'.heap b (HeapObj.arr (K n)) ++ _)[p]? = _
      rw [List.getElem?_append_left (by rw [List.length_set, hsh, List.length_set]; exact hp),
        List.getElem?_set_ne (Ne.symm hpb), hsh, List.getElem?_set_ne (Ne.symm hpb)]

end SpinelSem
