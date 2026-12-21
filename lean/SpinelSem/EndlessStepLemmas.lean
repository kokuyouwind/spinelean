import SpinelSem.AseqSumLemmas

/-!
# 終わりのない `step` と、キーワード引数の `step`

docs/decisions/2026-12-04-endless-step.md。

- ブロックつきの終わりのない `a.step(nil, s) { ... }`（`infStepO`）: 値 `a + i * s` を渡し続け、ブロックが `break` などで
  止めたところで止まる（`inf_step_stops`）。値が Fixnum の範囲を越えたら意味論の対象外（`fixBlk`）なので、止まるまでの値が
  範囲に収まることを前提にする
- キーワード引数の `step`（`%step_kw`）は、位置の引数の `step(終わり, 幅)` と同じ（ブロックつきは `step_kw_to_by` など、
  ブロックなしは `int_step_kw_by_to`）
- ブロックつきの、終わりのある Integer の `a.step(b, s) { ... }`: 値は `stepVals a b false s`（`step_inv`）
-/

namespace SpinelSem

/-! ## 終わりのない繰り返し -/

/-- **終わりのない繰り返しが途中で止まる形（`N` 回目までの値だけを言う形）**: `nxt` が `N` 回目までは値 `f i` を返すとき、`N` 回目までの
どこかでブロックが失敗すれば、`blockLoop` はその失敗で止まる。`i < N` のあいだはブロックが成功して `I` を保つか、失敗して `Q` で止まり、
`N` 回目は必ず失敗する（上限 `n` は `N - i` より大きいこと）。`N` 回目より先の値を言わなくてよい形にした
（Float の `step` は、添字を倍精度にした値が無限大より小さいあいだだけ値を渡す）。 -/
theorem blockLoop_endless_stops_le {blk : List Value → St → Outcome Value} {nxt : Nat → St → Option Value} {f : Nat → Value}
    (I : Nat → St → Prop) (Q : Error → St → Prop) (N : Nat) (hnx : ∀ i s, i ≤ N → nxt i s = some (f i))
    (hstep : ∀ i s, i ≤ N → I i s →
      (i < N ∧ ∃ v s', blk [f i] s = (.ok v, s') ∧ I (i + 1) s') ∨ (∃ e s', blk [f i] s = (.error e, s') ∧ Q e s')) :
    ∀ n i s, N - i < n → i ≤ N → I i s → ∃ e s', blockLoop blk nxt i n s = (.error e, s') ∧ Q e s' := by
  intro n
  induction n with
  | zero => intro i s h; omega
  | succ n ih =>
    intro i s hn hi hI
    rcases hstep i s hi hI with ⟨hlt, v, s1, h1, hI1⟩ | ⟨e, s1, h1, hQ⟩
    · obtain ⟨e, s2, h2, hQ⟩ := ih (i + 1) s1 (by omega) (by omega) hI1
      exact ⟨e, s2, by simp [blockLoop, hnx i s hi, h1, h2], hQ⟩
    · exact ⟨e, s1, by simp [blockLoop, hnx i s hi, h1], hQ⟩

/-- **終わりのない繰り返しが途中で止まる形**: `nxt` が毎回値 `f i` を返すとき、`N` 回目までのどこかでブロックが失敗すれば、
`blockLoop` はその失敗で止まる。`i < N` のあいだはブロックが成功して `I` を保つか、失敗して `Q` で止まり、`N` 回目は必ず失敗する
（上限 `n` は `N - i` より大きいこと）。`blockLoop_endless_stops_le` の系。 -/
theorem blockLoop_endless_stops {blk : List Value → St → Outcome Value} {nxt : Nat → St → Option Value} {f : Nat → Value}
    (hnx : ∀ i s, nxt i s = some (f i)) (I : Nat → St → Prop) (Q : Error → St → Prop) (N : Nat)
    (hstep : ∀ i s, i ≤ N → I i s →
      (i < N ∧ ∃ v s', blk [f i] s = (.ok v, s') ∧ I (i + 1) s') ∨ (∃ e s', blk [f i] s = (.error e, s') ∧ Q e s')) :
    ∀ n i s, N - i < n → i ≤ N → I i s → ∃ e s', blockLoop blk nxt i n s = (.error e, s') ∧ Q e s' :=
  blockLoop_endless_stops_le I Q N (fun i s _ => hnx i s) hstep

/-- **ブロックつきの終わりのない `a.step(nil, s) { ... }`（`break` で止める）**: 幅が 0 でなく、`a`・`s` と `N` 回目までの値
`a + i * s` が Fixnum の範囲に収まるとき、ブロックが `i < N` 回目は成功して `I` を保ち、どこかで `break v` で抜ければ、
呼び出しは `v` を返す（上限は `N` より大きいこと）。 -/
theorem inf_step_breaks {blk : List Value → St → Outcome Value} {a s : Int} {bound : Nat} {st : St}
    (I : Nat → St → Prop) (Q : Value → St → Prop) (N : Nat) (hs : s ≠ 0)
    (hfa : fixnumOk a = true) (hfs : fixnumOk s = true) (hfix : ∀ i ≤ N, fixnumOk (a + i * s) = true)
    (hstep : ∀ i s', i ≤ N → I i s' →
      (i < N ∧ ∃ v s'', blk [.int (a + i * s)] s' = (.ok v, s'') ∧ I (i + 1) s'') ∨
      (∃ v s'', blk [.int (a + i * s)] s' = (.error (.brk v), s'') ∧ Q v s''))
    (hbound : N < bound) (h0 : I 0 st) :
    ∃ v s', blockSendO mode blk bound (.int a) "step" [.nil, .int s] st = (.ok v, s') ∧ Q v s' := by
  let Q' : Error → St → Prop := fun e s' => ∃ v, e = .brk v ∧ Q v s'
  have hstep' : ∀ i s', i ≤ N → I i s' →
      (i < N ∧ ∃ v s'', fixBlk blk [.int (a + i * s)] s' = (.ok v, s'') ∧ I (i + 1) s'') ∨
      (∃ e s'', fixBlk blk [.int (a + i * s)] s' = (.error e, s'') ∧ Q' e s'') := by
    intro i s' hi hI
    have hf : fixBlk blk [.int (a + i * s)] s' = blk [.int (a + i * s)] s' := by
      simp [fixBlk, fixBlk.fixVal, hfix i hi]
    rw [hf]
    rcases hstep i s' hi hI with h | ⟨v, s'', h1, hQ⟩
    · exact .inl h
    · exact .inr ⟨_, s'', h1, v, rfl, hQ⟩
  obtain ⟨e, s', hl, v, rfl, hQ⟩ := blockLoop_endless_stops (f := fun i : Nat => .int (a + i * s))
    (fun i st => rfl) I Q' N hstep' bound 0 st (by omega) (by omega) h0
  refine ⟨v, s', ?_, hQ⟩
  simp [blockSendO, stepMoreO, numStepO, infStepO, hs, hfa, hfs]
  have hl' : blockLoop (fixBlk blk) (stepInfNext a s) 0 bound st = (.error (.brk v), s') := hl
  simp [hl']

/-! ## キーワード引数の `step` -/

theorem step_kw_to_by (mode : IntMode) (blk : List Value → St → Outcome Value) (bound : Nat) (a b s : Int) (st : St) :
    blockSendO mode blk bound (.int a) "%step_kw" [.sym "to", .int b, .sym "by", .int s] st =
      blockSendO mode blk bound (.int a) "step" [.int b, .int s] st := by
  simp [blockSendO, stepMoreO, numStepKwO, stepKwArgs, stepKwArgs.stepKwBy, numStepO]

theorem step_kw_by_to (mode : IntMode) (blk : List Value → St → Outcome Value) (bound : Nat) (a b s : Int) (st : St) :
    blockSendO mode blk bound (.int a) "%step_kw" [.sym "by", .int s, .sym "to", .int b] st =
      blockSendO mode blk bound (.int a) "step" [.int b, .int s] st := by
  simp [blockSendO, stepMoreO, numStepKwO, stepKwArgs, stepKwArgs.stepKwBy, numStepO]

theorem step_kw_by (mode : IntMode) (blk : List Value → St → Outcome Value) (bound : Nat) (a s : Int) (st : St) :
    blockSendO mode blk bound (.int a) "%step_kw" [.sym "by", .int s] st =
      blockSendO mode blk bound (.int a) "step" [.nil, .int s] st := by
  simp [blockSendO, stepMoreO, numStepKwO, stepKwArgs, stepKwArgs.stepKwBy]

/-! ### ブロックなしのキーワード引数の `step` -/

theorem builtinEnumTarget_intStepKw :
    builtinEnumTarget? "Integer#%step_kw" =
      some (enumMethod "Integer" stepKwName [cmpA, cmpB, "%kc", "%kd"] [.nil, .nil] stepKwE, false) := by
  with_unfolding_all rfl

/-- **ブロックなしのキーワード引数の `a.step(by: s, to: b)`**（Integer、`s ≠ 0`）: 位置の引数の `a.step(b, s)`（`int_step_aseq`）と
同じ内部の配列と ArithmeticSequence を作る（`%step_kw` の本体 `stepKwE` が `self.step(b, s)` を呼ぶ）。 -/
theorem int_step_kw_by_to {ms : Methods} {k : Nat} {a b s : Int} {c : Ctx} {st : St} (hms : EnumrFree ms)
    (hr : NoDef ms "Integer#step") (hr2 : NoDef ms "Integer#%step_kw") (hs : s ≠ 0) :
    ∃ fs, dispatch (table ms (k + 3)) (.int a) "%step_kw" [.sym "by", .int s, .sym "to", .int b] c st =
      (.ok (.ref "Enumerator" (st.heap.length + 1)),
        { st with heap := st.heap ++ [.arr [.int a, .int a, .int b, .int s, .bool false], .fields fs] }) ∧
      EnumSt (st.heap ++ [.arr [.int a, .int a, .int b, .int s, .bool false], .fields fs]) (st.heap.length + 1)
        (.ref "Array" st.heap.length) (.sym aseqName) .nil 0 none := by
  obtain ⟨h1, h2, h3⟩ := hr2
  rw [dispatch_int_open _ _ _ _ (by decide) (by decide), table_succ]
  simp [invokeO, methodKey, h1, h2, h3, procCallName, builtinEnumTarget_intStepKw, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : stepKwE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [stepKwE, denote, rubym, selfVal, evalSelf, liftE, List.lookup, selfKey, denoteArgs_cons, denoteArgs_nil, var, cmpA, cmpB,
    Env.lookup, assign, Env.set, Value.truthy]
  have he : evalBinOp c.mode .eq (.int s) .nil = .ok (.bool false) := by
    cases hm : c.mode <;> rfl
  simp [he, var, Env.lookup, List.lookup]
  obtain ⟨fs, hd, hes⟩ := int_step_aseq (k := k) (a := a) (b := b) (s := s) (c := c)
    (st := { st with env := [("%by", Value.int s), ("%lim", Value.int b), ("self", Value.int a), ("%a", Value.sym "by"),
      ("%b", Value.int s), ("%kc", Value.sym "to"), ("%kd", Value.int b)] }) hms hr hs
  -- 位置の引数の `step` が残した印 `step:es` を、キーワード引数を書いた順の印 `step:by,to` に書き換える（`dispatch_aseq_form`）
  have hfs : fieldsGet (st.heap ++ [.arr [.int a, .int a, .int b, .int s, .bool false], .fields fs]) (st.heap.length + 1) =
      some fs := by simp [fieldsGet]
  have hm : Env.lookup fs enumrMeth = .sym aseqName := by
    obtain ⟨fs0, hf0, -, hm0, -⟩ := hes
    rw [hfs] at hf0
    cases hf0
    exact hm0
  refine ⟨Env.set fs aseqFormIvar (.sym "step:by,to"), ?_, ?_⟩
  · rw [hd]
    simp [bindO, binop, binopO, evalBinOp, List.lookup, liftE, symLit]
    rw [dispatch_aseq_form (k := k + 1) hms hfs hm]
    simp [St.setHeap, catchRetO]
  · have h := enumSt_aseq_form (t := "step:by,to") hfs hes
    simpa [List.set_append] using h
/-! ## ブロックつきの、終わりのある Integer の `step` -/

/-- **`a.step(b, s) { ... }`**（Integer、`s ≠ 0`）: 各回のブロックが `stepVals a b false s` の `i` 番目（`a + i * s`）を受け取って
成功し `I (i + 1)` を保つなら、`I`（値の数）で終わって受け手 `a` を返す（値の数が上限より少ないこと）。 -/
theorem step_inv {blk : List Value → St → Outcome Value} {a b s : Int} {bound : Nat} {st : St} (hs : s ≠ 0)
    (I : Nat → St → Prop)
    (hstep : ∀ i, i < (stepVals a b false s).length → ∀ s', I i s' →
      ∃ v s'', blk [.int (a + i * s)] s' = (.ok v, s'') ∧ I (i + 1) s'')
    (hbound : (stepVals a b false s).length < bound) (h0 : I 0 st) :
    ∃ s', blockSendO mode blk bound (.int a) "step" [.int b, .int s] st = (.ok (.int a), s') ∧
      I (stepVals a b false s).length s' := by
  have hstep' : ∀ i (hi : i < (stepVals a b false s).length) s', I i s' →
      (∃ v s'', blk [(stepVals a b false s)[i]] s' = (.ok v, s'') ∧ I (i + 1) s'') ∨
      (∃ e s'', blk [(stepVals a b false s)[i]] s' = (.error e, s'') ∧ False) := by
    intro i hi s' hI
    rw [stepVals_getElem]
    exact .inl (hstep i hi s' hI)
  rcases blockLoop_seq_stops (stepNext_eq false hs) I (fun _ _ => False) hstep' bound 0 st (by omega) (by omega) h0 with
    ⟨ws, s', hl, hI⟩ | ⟨e, s', -, hF⟩
  · exact ⟨s', by simp [blockSendO, stepO, hs, hl], hI⟩
  · exact hF.elim

end SpinelSem
