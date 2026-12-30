import SpinelSem.EnumrCallLemmas
import SpinelSem.ChunkMapLemmas
import SpinelSem.EnumrSelectLemmas

/-!
# ブロックなしの `step` が返す ArithmeticSequence

docs/decisions/2026-12-04-arith-seq.md。
-/

namespace SpinelSem

/-! ## 整数の列の長さ -/

/-- 整数の ArithmeticSequence の長さ（CRuby の `arith_seq_size` の Integer の場合を、そのまま Lean で書いたもの）。 -/
def aseqIntSize (a b s : Int) (x : Bool) : Int :=
  if (b - a).fdiv s < 0 then 0
  else if x = true ∧ a + s * (b - a).fdiv s = b then (b - a).fdiv s else (b - a).fdiv s + 1

/-- `a.step(b, s)`・`(a..b).step(s)`（`x` なら `a...b`）が渡す値の列: `a, a + s, a + 2s, ...` を `aseqIntSize` 個。 -/
def stepVals (a b : Int) (x : Bool) (s : Int) : List Value :=
  (List.range (aseqIntSize a b s x).toNat).map (fun i : Nat => .int (a + i * s))

@[simp] theorem stepVals_length (a b : Int) (x : Bool) (s : Int) :
    (stepVals a b x s).length = (aseqIntSize a b s x).toNat := by simp [stepVals]

@[simp] theorem stepVals_getElem (a b : Int) (x : Bool) (s : Int) (i : Nat) (hi : i < (stepVals a b x s).length) :
    (stepVals a b x s)[i] = .int (a + i * s) := by simp [stepVals]

theorem aseqIntSize_nonneg (a b s : Int) (x : Bool) : 0 ≤ aseqIntSize a b s x := by
  unfold aseqIntSize; split <;> (try split) <;> omega

theorem fdiv_bounds_pos {d s : Int} (hs : 0 < s) :
    d = d.fmod s + d.fdiv s * s ∧ 0 ≤ d.fmod s ∧ d.fmod s < s :=
  ⟨(Int.fmod_add_fdiv_mul d s).symm, Int.fmod_nonneg_of_pos d hs, Int.fmod_lt_of_pos d hs⟩

theorem fdiv_bounds_neg {d s : Int} (hs : s < 0) :
    d = d.fmod s + d.fdiv s * s ∧ d.fmod s ≤ 0 ∧ s < d.fmod s := by
  refine ⟨(Int.fmod_add_fdiv_mul d s).symm, ?_, ?_⟩
  · have h1 := Int.fmod_nonneg_of_pos (-d) (b := -s) (by omega)
    have h2 := Int.neg_fmod_neg d s
    omega
  · have h1 := Int.fmod_lt_of_pos (-d) (b := -s) (by omega)
    have h2 := Int.neg_fmod_neg d s
    omega

/-- **`step` の繰り返しの条件と、CRuby の長さの式が一致する**: `i` 回目の値 `a + i * s` が終わりを越えないこと（`stepNext` の条件）と、
`i` が `aseqIntSize` より小さいことは同じ。 -/
theorem aseq_cond_iff {a b s : Int} (x : Bool) (hs : s ≠ 0) (i : Nat) :
    (if 0 < s then (if x = true then a + i * s < b else a + i * s ≤ b)
      else (if x = true then b < a + i * s else b ≤ a + i * s)) ↔ (i : Int) < aseqIntSize a b s x := by
  unfold aseqIntSize
  generalize hl : (b - a).fdiv s = l
  have hi0 : (0 : Int) ≤ i := by omega
  have e1 : (l + 1) * s = l * s + s := by rw [Int.add_mul, Int.one_mul]
  have e2 : s * l = l * s := Int.mul_comm s l
  rcases Int.lt_or_gt_of_ne hs with hn | hp
  · obtain ⟨hd, hr0, hr1⟩ := fdiv_bounds_neg (d := b - a) hn
    rw [hl] at hd
    generalize (b - a).fmod s = r at hd hr0 hr1
    have hns : ¬ 0 < s := by omega
    have hc : ((i : Int) ≤ l ∧ l * s ≤ i * s) ∨ (l + 1 ≤ (i : Int) ∧ i * s ≤ (l + 1) * s) := by
      by_cases h : (i : Int) ≤ l
      · exact .inl ⟨h, (Int.mul_le_mul_right_of_neg hn).2 h⟩
      · exact .inr ⟨by omega, (Int.mul_le_mul_right_of_neg hn).2 (by omega)⟩
    have hc2 : (i : Int) < l → l * s < i * s := fun h => Int.mul_lt_mul_of_neg_right h hn
    have hc3 : (i : Int) = l → l * s = i * s := fun h => by rw [h]
    cases x <;> simp only [hns, ite_false, Bool.false_eq_true, ite_true, true_and] <;>
      (by_cases h1 : l < 0 <;> by_cases h2 : a + s * l = b <;> simp only [h1, h2, ite_true, ite_false, and_true, and_false] <;>
        omega)
  · obtain ⟨hd, hr0, hr1⟩ := fdiv_bounds_pos (d := b - a) hp
    rw [hl] at hd
    generalize (b - a).fmod s = r at hd hr0 hr1
    have hc : ((i : Int) ≤ l ∧ i * s ≤ l * s) ∨ (l + 1 ≤ (i : Int) ∧ (l + 1) * s ≤ i * s) := by
      by_cases h : (i : Int) ≤ l
      · exact .inl ⟨h, (Int.mul_le_mul_right hp).2 h⟩
      · exact .inr ⟨by omega, (Int.mul_le_mul_right hp).2 (by omega)⟩
    have hc2 : (i : Int) < l → i * s < l * s := fun h => Int.mul_lt_mul_of_pos_right h hp
    have hc3 : (i : Int) = l → l * s = i * s := fun h => by rw [h]
    cases x <;> simp only [hp, ite_false, Bool.false_eq_true, ite_true, true_and] <;>
      (by_cases h1 : l < 0 <;> by_cases h2 : a + s * l = b <;> simp only [h1, h2, ite_true, ite_false, and_true, and_false] <;>
        omega)

/-- `step` の `i` 回目は `stepVals` の `i` 番目（幅が 0 でなければ）。 -/
theorem stepNext_eq {a b s : Int} (x : Bool) (hs : s ≠ 0) (i : Nat) (st : St) :
    stepNext a b x s i st = (stepVals a b x s)[i]? := by
  have hc := aseq_cond_iff (a := a) (b := b) x hs i
  have h0 := aseqIntSize_nonneg a b s x
  unfold stepNext
  by_cases h : (i : Int) < aseqIntSize a b s x
  · have hi : i < (stepVals a b x s).length := by simp; omega
    rw [List.getElem?_eq_getElem hi, stepVals_getElem]
    simp only [hc.2 h, ite_true]
  · have hi : ¬ i < (stepVals a b x s).length := by simp; omega
    rw [List.getElem?_eq_none (by omega)]
    simp only [iff_false_intro (fun h' => h (hc.1 h')), ite_false]

/-- **端を含む増えていく列の中身**: 幅 `s` が正なら、`v` が `stepVals a b false s` に入るのは、`v` が `a + i * s`（`i` は 0 以上）で
`b` を越えないとき、そのときに限る。 -/
theorem mem_stepVals_pos {a b s : Int} (hs : 0 < s) (v : Value) :
    v ∈ stepVals a b false s ↔ ∃ i : Nat, v = .int (a + i * s) ∧ a + i * s ≤ b := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' := hi
    rw [stepVals_length] at hi'
    have hc := (aseq_cond_iff (a := a) (b := b) (s := s) false (by omega) i).2 (by omega)
    simp only [hs, ite_true, Bool.false_eq_true, ite_false] at hc
    exact ⟨i, stepVals_getElem a b false s i hi, hc⟩
  · rintro ⟨i, rfl, hle⟩
    have hc := (aseq_cond_iff (a := a) (b := b) (s := s) false (by omega) i).1 (by simp [hs, hle])
    have h0 := aseqIntSize_nonneg a b s false
    have hi : i < (stepVals a b false s).length := by simp; omega
    exact ⟨i, hi, stepVals_getElem a b false s i hi⟩

/-! ## 内部の配列の `%aseq_y` -/

theorem builtinEnumTarget_arrAseqY :
    builtinEnumTarget? "Array#%aseq_y&" = some (enumMethod "Array" aseqName [] [] aseqEachE, true) := by
  kernel_rfl

/-- **内部の配列 `[r, a, b, s, x]` の `%aseq_y`（途中で止まりうる形）**: `r` が Integer の `a`（端を含む）か Range の `a..b`
（`x` なら `a...b`）で、幅 `s` が 0 でなければ、`stepVals a b x s` を順にブロックに渡す。ブロックは番地 `W` を書き換えてよく、
`break` か例外で抜けてもよい（例外を足した。`break` だけの形 `arr_aseq_y_stopsW` はその系）。 -/
theorem arr_aseq_y_stopsE {W : Nat → Prop} {ms : Methods} {k w : Nat} {r : Value} {a b s : Int} {x : Bool} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Array#%aseq_y&") (hwW : ¬ W w)
    (hw : arrGet h w = some [r, .int a, .int b, .int s, .bool x])
    (hr : (r = .int a ∧ x = false) ∨ r = .range a b x) (hs : s ≠ 0)
    (hfuel : (stepVals a b x s).length < c.fuel) :
    ChunkStopsE W (fun y st => table ms (k + 3) (blockName (methodKey "Array" aseqName)) [.ref "Array" w]
      { c with blk := some y } st) (fun _ => True) h (stepVals a b x s).length (seqR (stepVals a b x s)) := by
  intro y st J Q _ hst hJ hJh h0 hy
  have hw' := hst.arrGet hwW hw
  obtain ⟨h1, h2, h3⟩ := hms
  dsimp only
  rw [table_succ]
  simp only [blockName, methodKey, aseqName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName]
  simp [builtinEnumTarget_arrAseqY, invokeBuiltinO, invokeBlockO, enumMethod, Methods.find?]
  have hpr : aseqEachE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [aseqEachE, aseqAt, denote, rubym, selfVal, evalSelf, liftE, List.lookup, selfKey, denoteArgs_cons, denoteArgs_nil,
    dispatch_array, arraySendO, hw', arrIndex, blockMarker, normIndex]
  have hnil : ∀ n, isAVH st.heap (Value.int n) "NilClass" = false := fun _ => rfl
  simp only [hnil, Bool.false_eq_true, ite_false]
  let P0 : Env := [("%block", Value.bool true), ("self", Value.ref "Array" w)]
  let c' : Ctx := { mode := c.mode, fuel := c.fuel, blk := some y }
  let blk : List Value → St → Outcome Value := fun ws s =>
    (blockM [enumX] [enumX, enumY] (do let l ← denoteArgs (table ms (k + 2)) [Expr.var enumX]; yieldM l)).run ws c' s
  let st0 : St := { env := P0, out := st.out, heap := st.heap, frames := st.frames }
  have hcall : (if isAVH st.heap r "Range" = true then
        sendBlock (table ms (k + 2)) r "step" [Value.int s]
          (blockM [enumX] [enumX, enumY] do
            let __do_lift ← denoteArgs (table ms (k + 2)) [Expr.var enumX]
            yieldM __do_lift) c' st0
      else
        sendBlock (table ms (k + 2)) r "step" [Value.int b, Value.int s]
          (blockM [enumX] [enumX, enumY] do
            let __do_lift ← denoteArgs (table ms (k + 2)) [Expr.var enumX]
            yieldM __do_lift) c' st0) =
      catchBrkO (blockLoop blk (stepNext a b x s) 0 c.fuel st0) (fun _ st' => (.ok r, st')) := by
    rcases hr with ⟨rfl, rfl⟩ | rfl
    · simp [isAVH, isAV, reservedClassNames, classAncestors, objectTail, Value.className, sendBlock_int, blockSendO, stepO, hs]
      rfl
    · simp [isAVH, isAV, reservedClassNames, classAncestors, objectTail, Value.className, sendBlock_range, blockSendO, stepO, hs]
      rfl
  simp only [c', st0, P0] at hcall
  rw [hcall]
  let I : Nat → St → Prop := fun i s => J i s ∧ HeapUpd W h s.heap ∧ s.env = P0
  let Q' : Error → St → Prop := fun e s => ((∃ d w, e = .brkOut d w) ∨ (∃ cl m rv, e = .exc cl m rv)) ∧ Q e s
  have hstep : ∀ i (hi : i < (stepVals a b x s).length) s', I i s' →
      (∃ v s'', blk [(stepVals a b x s)[i]] s' = (.ok v, s'') ∧ I (i + 1) s'') ∨
      (∃ e s'', blk [(stepVals a b x s)[i]] s' = (.error e, s'') ∧ Q' e s'') := by
    intro i hi s' ⟨hJs, hhs, hes⟩
    have hJ1 := hJ i s' (P0.set enumX (stepVals a b x s)[i]) hJs
    have hmk : List.lookup blockMarker (P0.set enumX (stepVals a b x s)[i]) = some (.bool true) := by
      simp [P0, Env.set, List.lookup, blockMarker, enumX]
    have hv : (stepVals a b x s)[i] = .int (a + i * s) := stepVals_getElem a b x s i hi
    rcases hy i hi _ _ hJ1 hhs ⟨hi, rfl⟩ with ⟨v, s'', h1, he1, hh1, hJ2⟩ | ⟨d, w, s'', h1, -, hQ⟩ |
        ⟨cl, m, rv, s'', h1, hQ⟩
    · rw [hv] at h1 hmk
      left
      refine ⟨v, { s'' with env := P0 }, ?_, hJ _ _ _ hJ2, hhs.trans hh1, rfl⟩
      simp [blk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var,
        yieldM, yieldO, hmk, c', h1, Env.lookup_set_self]
      rw [he1]; simp [P0, restoreVars, Env.set, List.lookup, enumX, enumY]
    · rw [hv] at h1 hmk
      right
      refine ⟨_, { s'' with env := restoreVars s'.env [enumX, enumY] s''.env }, ?_, .inl ⟨d, w, rfl⟩, hQ _⟩
      simp [blk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var,
        yieldM, yieldO, hmk, c', h1, Env.lookup_set_self]
    · rw [hv] at h1 hmk
      right
      refine ⟨.exc cl m rv, { s'' with env := restoreVars P0 [enumX, enumY] s''.env }, ?_, .inr ⟨cl, m, rv, rfl⟩, hQ _⟩
      simp [blk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var,
        yieldM, yieldO, hmk, c', h1, Env.lookup_set_self]
  rcases blockLoop_seq_stops (stepNext_eq x hs) I Q' hstep c.fuel 0 st0 (by omega) (by omega)
      (show I 0 _ from ⟨hJ 0 st P0 h0, hst, rfl⟩) with
    ⟨ws, s', hl, hJ', hh', -⟩ | ⟨e, s', hl, ⟨d, w, rfl⟩ | ⟨cl, m, rv, rfl⟩, hQ⟩
  · refine ⟨.ok r, { s' with env := st.env }, ?_, .inl ⟨⟨_, rfl⟩, rfl, hh', ?_⟩⟩
    · erw [hl]; rfl
    · simpa using hJ _ _ st.env hJ'
  · refine ⟨_, _, ?_, .inr ⟨_, rfl, hQ⟩⟩
    erw [hl]; rfl
  · refine ⟨_, _, ?_, .inr ⟨_, rfl, hQ⟩⟩
    erw [hl]; rfl

/-- 内部の配列の `%aseq_y`（`break` だけで抜ける形）: `arr_aseq_y_stopsE` の系。 -/
theorem arr_aseq_y_stopsW {W : Nat → Prop} {ms : Methods} {k w : Nat} {r : Value} {a b s : Int} {x : Bool} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Array#%aseq_y&") (hwW : ¬ W w)
    (hw : arrGet h w = some [r, .int a, .int b, .int s, .bool x])
    (hr : (r = .int a ∧ x = false) ∨ r = .range a b x) (hs : s ≠ 0)
    (hfuel : (stepVals a b x s).length < c.fuel) :
    PackStopsW W (fun y st => table ms (k + 3) (blockName (methodKey "Array" aseqName)) [.ref "Array" w]
      { c with blk := some y } st) h (stepVals a b x s).length (seqR (stepVals a b x s)) :=
  packStopsW_of_chunkStopsE (arr_aseq_y_stopsE hms hwW hw hr hs hfuel)

/-! ## ArithmeticSequence（Enumerator）の `%each_pack` -/

/-- ArithmeticSequence（番地 `a`。内部の配列（番地 `w`）の `%aseq_y` を覚えている Enumerator）の `%each_pack` は、受けた値を
そのまま `yield` するブロックをつけて、内部の配列の `%aseq_y` を呼ぶ（`enumr_fwd_pack_unfold` の ArithmeticSequence 版）。 -/
theorem enumr_aseq_pack_unfold {ms : Methods} {k a w : Nat} {fs : List (String × Value)}
    {c : Ctx} {Y : Blk} {st : St} (hms0 : NoDef ms "Enumerator#%each_pack&") (hf : fieldsGet st.heap a = some fs)
    (hrecv : Env.lookup fs enumrRecv = .ref "Array" w) (hmeth : Env.lookup fs enumrMeth = .sym aseqName) :
    table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some Y } st =
      blockCallEnd st.env (callBlockO (table ms (k + 3) (blockName (methodKey "Array" aseqName)) [.ref "Array" w]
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
  have hcs : caseSelect c.mode (Value.sym aseqName) (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 22 := by
    cases c.mode <;> rfl
  simp only [hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE true)) _ 22 (by decide)]
  rw [show (enumrKinds.map (enumrCallE true))[22]'_ = _ from enumrCallE_aseq]
  simp [denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv,
    denoteArgs_nil, List.lookup]
  rw [sendBlock_array_enum _ _ (by decide)]
  rfl

/-- **ArithmeticSequence の `%each_pack` の段**: 内部の配列の `%aseq_y` の `PackStopsW` から、Enumerator の `%each_pack` の
`PackStopsW` が従う。 -/
theorem enumr_aseq_pack_stops {W : Nat → Prop} {ms : Methods} {k a w : Nat}
    {fs : List (String × Value)} {c : Ctx} {h : Heap} {n : Nat} {R : Nat → Heap → Value → Prop}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (haW : ¬ W a) (hf : fieldsGet h a = some fs)
    (hrecv : Env.lookup fs enumrRecv = .ref "Array" w) (hmeth : Env.lookup fs enumrMeth = .sym aseqName)
    (hin : PackStopsW W (fun y s => table ms (k + 3) (blockName (methodKey "Array" aseqName)) [.ref "Array" w]
      { c with blk := some y } s) h n R) :
    PackStopsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) h n R :=
  packStopsW_layer (ls := [enumX, enumY]) (table ms (k + 3)) c
    (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v) hin
    (fun Y st hst => enumr_aseq_pack_unfold hms0 (hst.fieldsGet haW hf) hrecv hmeth) ⟨rfl, rfl, by simp [enumX, enumY]⟩

/-! ## ArithmeticSequence を作る -/

theorem builtinEnumTarget_intStep :
    builtinEnumTarget? "Integer#step" = some (enumMethod "Integer" "step" [cmpA, cmpB] [enumOptU, aseqOptStep] aseqNumMakeE, false) := by
  kernel_rfl

theorem builtinEnumTarget_aseqForm :
    builtinEnumTarget? "Enumerator#%aseq_form" = some (enumMethod "Enumerator" aseqFormName [cmpA] [] aseqFormE, false) := by
  kernel_rfl

/-- `a.step(b, s)`（ブロックなし。Integer の `a`・`b`・`s`、`s ≠ 0`）は、ヒープの末尾に内部の配列 `[a, a, b, s, false]` と、
その `%aseq_y` を覚えた Enumerator を作る。 -/
theorem int_step_aseq {ms : Methods} {k : Nat} {a b s : Int} {c : Ctx} {st : St} (hms : EnumrFree ms)
    (hr : NoDef ms "Integer#step") (hs : s ≠ 0) :
    ∃ fs, dispatch (table ms (k + 2)) (.int a) "step" [.int b, .int s] c st =
      (.ok (.ref "Enumerator" (st.heap.length + 1)),
        { st with heap := st.heap ++ [.arr [.int a, .int a, .int b, .int s, .bool false], .fields fs] }) ∧
      EnumSt (st.heap ++ [.arr [.int a, .int a, .int b, .int s, .bool false], .fields fs]) (st.heap.length + 1)
        (.ref "Array" st.heap.length) (.sym aseqName) .nil 0 none := by
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h4, h5, h6⟩ := hms "Enumerator#initialize" (by decide)
  have hb : isBuiltinMethod "Integer" "step" = false := by decide
  simp [dispatch, dispatchO, primSendO, runtimeName, Value.className, hb]
  rw [table_succ]
  simp [invokeO, methodKey, h1, h2, h3, procCallName, builtinEnumTarget_intStep, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : aseqNumMakeE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [aseqNumMakeE, aseqMakeE, denote, rubym, selfVal, evalSelf, liftE, List.lookup, selfKey, denoteArgs_cons, denoteArgs_nil,
    newObj, ctorName, methodKey, var, cmpA, cmpB, enumU, table_succ]
  simp [hs, arrLit, bindO, invokeO, h4, h5, h6, procCallName, builtinEnumTarget_enumrInit, invokeBuiltinO, invokeDefO, enumrInitM]
  have hpr2 : ((Expr.assign ctorKey ((Expr.var ctorKey).send "%alloc" [])).seq
                    ((Expr.ivarSet enumrRecv (Expr.var cmpA)).seq
                      ((Expr.ivarSet enumrMeth (Expr.var cmpB)).seq
                        ((Expr.ivarSet enumrArg (Expr.var enumE3)).seq (Expr.var ctorKey))))).hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [denote, rubym, dispatch, dispatchO, allocName, allocO, ivarSet, ivarSetO, curRef, List.lookup, ctorKey, cmpA, cmpB,
    enumE3, Env.set, List.filter, fieldsGet, St.setHeap, denoteArgs_nil, enumrArg, enumrMeth, enumrRecv, Env.lookup]
  -- 終わりが nil かどうか（`aseqNumMakeE`）
  simp [show isAVH st.heap (Value.int b) "NilClass" = false from rfl]
  obtain ⟨h7, h8, h9⟩ := hms "Enumerator#%aseq_form" (by decide)
  have hpr3 : aseqFormE.hasProcRet = false := by decide
  simp [aseqNumFormE, denote, rubym, var, Env.lookup, List.lookup, enumU, enumV, Value.truthy, aseqFormName, table_succ, invokeO,
    methodKey, h7, h8, h9, procCallName, builtinEnumTarget_aseqForm, invokeBuiltinO, invokeDefO, enumMethod, hpr3, withHomeO_false]
  simp [aseqFormE, aseqP, denote, rubym, ivar, ivarO, ivarSet, ivarSetO, curRef, selfVal, evalSelf, liftE, List.lookup, selfKey,
    fieldsGet, Env.lookup, Env.set, St.setHeap, enumrMeth, aseqFormIvar, cmpA, var, catchRetO, ctorKey, bindO]
  refine ⟨[("@%form", Value.sym "step:es"), ("@%arg", Value.nil), ("@%meth", Value.sym aseqName), ("@%recv", Value.ref "Array" st.heap.length)],
    by simp [fieldsGet], ?_, ?_, ?_, .inr ⟨rfl, ?_⟩, ?_, ?_⟩ <;>
    simp [Env.lookup, List.lookup, enumrRecv, enumrMeth, enumrArg, enumrPos, enumrDone, enumrHasPeek, Value.truthy]

/-! ## ArithmeticSequence の書き方の印（`%aseq_form`。docs/decisions/2026-12-21-aseq-inspect.md） -/

/-- **書き方の印を残す**: ArithmeticSequence（番地 `a`）の `%aseq_form(t)` は自分を返し、フィールドの `@%form` を `t` にする。 -/
theorem dispatch_aseq_form {ms : Methods} {k a : Nat} {fs : List (String × Value)} {t : String} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hf : fieldsGet st.heap a = some fs) (hm : Env.lookup fs enumrMeth = .sym aseqName) :
    dispatch (table ms (k + 1)) (.ref "Enumerator" a) aseqFormName [.sym t] c st =
      (.ok (.ref "Enumerator" a), st.setHeap a (.fields (Env.set fs aseqFormIvar (.sym t)))) := by
  obtain ⟨h7, h8, h9⟩ := hms "Enumerator#%aseq_form" (by decide)
  have hpr3 : aseqFormE.hasProcRet = false := by decide
  have hm' : List.lookup "@%meth" fs = some (.sym aseqName) := by
    simp only [Env.lookup, enumrMeth] at hm
    split at hm <;> simp_all
  simp [dispatch, dispatchO, aseqFormName, table_succ, invokeO, methodKey, h7, h8, h9, procCallName, builtinEnumTarget_aseqForm,
    invokeBuiltinO, invokeDefO, enumMethod, hpr3, withHomeO_false]
  simp [aseqFormE, aseqP, denote, rubym, ivar, ivarO, ivarSet, ivarSetO, curRef, selfVal, evalSelf, liftE, List.lookup, selfKey,
    Env.lookup, Env.set, St.setHeap, enumrMeth, aseqFormIvar, cmpA, var, catchRetO, bindO, allocName, ctorKey, binop]
  simp [hf, hm', evalBinOp, Value.truthy, binopO, eqH, Value.isStrRef, liftE, List.lookup, St.setHeap, Env.set, Env.lookup]


/-- 印を残しても、Enumerator の状態（`EnumSt`）は変わらない。 -/
theorem enumSt_aseq_form {h : Heap} {a : Nat} {r m g : Value} {i : Nat} {pk : Option Value} {fs : List (String × Value)}
    {t : String} (hf : fieldsGet h a = some fs) (hE : EnumSt h a r m g i pk) :
    EnumSt (h.set a (.fields (Env.set fs aseqFormIvar (.sym t)))) a r m g i pk := by
  obtain ⟨fs', hf', h1, h2, h3, h4, h5, h6⟩ := hE
  rw [hf] at hf'
  cases hf'
  have ha : a < h.length := by
    unfold fieldsGet at hf
    cases hh : h[a]? with
    | none => simp [hh] at hf
    | some o => exact (List.getElem?_eq_some_iff.1 hh).1
  have hl : ∀ y, y ≠ aseqFormIvar → Env.lookup (Env.set fs aseqFormIvar (.sym t)) y = Env.lookup fs y :=
    fun y hy => Env.lookup_set_of_ne fs _ hy
  refine ⟨Env.set fs aseqFormIvar (.sym t), by simp [fieldsGet, ha], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hl _ (by decide)]; exact h1
  · rw [hl _ (by decide)]; exact h2
  · rw [hl _ (by decide)]; exact h3
  · rw [hl _ (by decide)]; exact h4
  · rw [hl _ (by decide)]; exact h5
  · cases pk with
    | none => rw [hl _ (by decide)]; exact h6
    | some v => rw [hl _ (by decide), hl _ (by decide)]; exact h6

/-! ## ArithmeticSequence の `to_a`・`map` -/

/-- **ArithmeticSequence の `%each_pack`**: 番地 `a` の Enumerator が内部の配列 `[r, a', b, s, x]`（番地 `w`）の `%aseq_y` を
覚えていれば、`%each_pack` は `stepVals a' b x s` を順に渡す（`arr_aseq_y_stopsW` と `enumr_aseq_pack_stops` を重ねたもの）。 -/
theorem enumr_aseq_packW {W : Nat → Prop} {ms : Methods} {k a w : Nat} {fs : List (String × Value)} {r : Value}
    {a' b s : Int} {x : Bool} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%aseq_y&") (haW : ¬ W a) (hwW : ¬ W w)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym aseqName)
    (hw : arrGet h w = some [r, .int a', .int b, .int s, .bool x])
    (hr : (r = .int a' ∧ x = false) ∨ r = .range a' b x) (hs : s ≠ 0)
    (hfuel : (stepVals a' b x s).length < c.fuel) :
    PackStopsW W (fun y st => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } st) h (stepVals a' b x s).length (seqR (stepVals a' b x s)) :=
  enumr_aseq_pack_stops hms0 haW hf hrecv hmeth (arr_aseq_y_stopsW hms1 hwW hw hr hs hfuel)

/-- **ArithmeticSequence の `to_a`**: `a.step(b, s).to_a`・`(a..b).step(s).to_a` は `stepVals a b x s` の新しい配列を返す。 -/
theorem enumr_aseq_to_a {ms : Methods} {k a w : Nat} {fs : List (String × Value)} {r : Value}
    {a' b s : Int} {x : Bool} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Enumerator#to_a") (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%aseq_y&")
    (ha : a < h.length) (hwl : w < h.length)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym aseqName)
    (hw : arrGet h w = some [r, .int a', .int b, .int s, .bool x])
    (hr : (r = .int a' ∧ x = false) ∨ r = .range a' b x) (hs : s ≠ 0)
    (hfuel : (stepVals a' b x s).length < c.fuel) (st : St) (hst : st.heap = h) :
    ∃ s', table ms (k + 5) "Enumerator#to_a" [.ref "Enumerator" a] c st = (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ s'.out = st.out ∧ arrGet s'.heap h.length = some (stepVals a' b x s) ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap := by
  have hpack := chunkYieldsW_of_packStopsW (enumr_aseq_packW (W := (· = h.length)) (k := k) hms0 hms1 (by omega) (by omega)
    (fieldsGet_append_list hf [.arr []]) hrecv hmeth (arrGet_append_list hw [.arr []]) hr hs hfuel)
  obtain ⟨vs, s', hrun, he, hvl, hva, hu, hJ⟩ := enumr_to_a_yieldsW (f := "to_a") builtinEnumTarget_enumrToA hms (by decide)
    hpack st (fun i vs t => vs = (stepVals a' b x s).take i ∧ t.out = st.out) hst
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) ⟨rfl, rfl⟩
    (fun i hi vs t v ⟨hJ, ho⟩ _ _ hv => by
      obtain ⟨hi', rfl⟩ := hv
      refine ⟨?_, ho⟩
      rw [hJ, List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some])
  refine ⟨s', hrun, he, hJ.2, ?_, hu⟩
  rw [hva, hJ.1, List.take_of_length_le (Nat.le_refl _)]

/-- **ArithmeticSequence の `map`**: ブロックが状態を変えず、値 `v` に `g v` を返すなら、`map` は `stepVals` に `g` を写した
新しい配列を返す。 -/
theorem enumr_aseq_map {ms : Methods} {k a w : Nat} {fs : List (String × Value)} {r : Value}
    {a' b s : Int} {x : Bool} {c : Ctx} {h : Heap} {g : Value → Value}
    (hms : NoDef ms "Enumerator#map&") (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%aseq_y&")
    (ha : a < h.length) (hwl : w < h.length)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym aseqName)
    (hw : arrGet h w = some [r, .int a', .int b, .int s, .bool x])
    (hr : (r = .int a' ∧ x = false) ∨ r = .range a' b x) (hs : s ≠ 0)
    (hfuel : (stepVals a' b x s).length < c.fuel) (Y : Blk)
    (hY : ∀ v (s : St), Y [v] s = (.ok (g v), s)) (st : St) (hst : st.heap = h) :
    ∃ s', table ms (k + 5) (blockName "Enumerator#map") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ s'.out = st.out ∧ arrGet s'.heap h.length = some ((stepVals a' b x s).map g) ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap := by
  have hpack := chunkYieldsW_of_packStopsW (enumr_aseq_packW (W := (· = h.length)) (k := k) hms0 hms1 (by omega) (by omega)
    (fieldsGet_append_list hf [.arr []]) hrecv hmeth (arrGet_append_list hw [.arr []]) hr hs hfuel)
  obtain ⟨vs, s', hrun, he, hvl, hva, hu, hJ⟩ := enumr_map_yieldsW hms (ValsOther.of_meth hf hmeth) hpack Y st
    (fun i vs t => vs = ((stepVals a' b x s).take i).map g ∧ t.out = st.out) hst
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) ⟨rfl, rfl⟩
    (fun i hi vs t v ⟨hJ, ho⟩ _ _ hv => by
      obtain ⟨hi', rfl⟩ := hv
      refine ⟨_, t, hY _ t, rfl, ⟨[], by simp⟩, ?_, ho⟩
      rw [hJ, List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some, List.map_append]; rfl)
  refine ⟨s', hrun, he, hJ.2, ?_, hu⟩
  rw [hva, hJ.1, List.take_of_length_le (Nat.le_refl _)]

end SpinelSem
