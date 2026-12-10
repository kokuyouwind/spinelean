import SpinelSem.HashSliceConsWiRevLemmas

/-!
# ブロックが受け手の Hash を書き換えてよい `each_slice`

docs/decisions/2026-12-10-hash-slice-mut.md。Hash の `each_slice(n)` は Enumerable の本体で、区切りを組み立てるブロックを Hash の
`%each_assoc` に渡す。`%each_assoc` は組をその都度読むので、利用者のブロックがまだ読んでいない組の値を書き換えると、書き換えた値が
後の区切りに入る。読む組の列 `F` は利用者のブロックの不変条件 `J` で言う（`hash_each_cons_mut` の `each_slice` 版）。

満ちていない最後の区切りは、`each` が終わって「動いている `each` の数」を戻してから渡る（CRuby の `enum_each_slice` も `each` の後で
渡す）。なのでその区切りのブロックは受け手の Hash に新しいキーを足してよい（RuntimeError にならない）。最後の区切りのブロックには、
`J` が成り立つ状態の数を1つ戻した状態を渡す（`hYl`）。

- `hash_each_slice_mut`: 区切りの大きさを受け手の数で抑える前の引数 `N` と、抑えたあとの `n` で言う形
-/

namespace SpinelSem

/-- **ブロックが受け手の値を書き換えてよい Hash の `each_slice(N) { ... }`**: 番地 `a` の Hash（呼んだときの組の列 `es`）の
`each_slice(N)`（`0 < N < 2^62`）は、区切りの大きさを `n`（組の数が `N` より少なければその数、ほかは `N`）にして、読む組の列 `F` を
`n` 個ずつに区切った、呼び出しの前のヒープ `h` より後ろの新しい配列を順に渡す（`assocSliceR F n h.length`）。`F` は利用者のブロックの
不変条件 `J` で決まる: `j` 個の区切りを渡したあと（`j = i / n`）の Hash の `i` 番目の組は `F[i]`（`hread`）で、組の数は呼んだときと同じ。
`J 0` は回し始めた（`each` の数を1つ増やした）状態で言う。満ちた区切り（`j < F.length / n`）は回している最中に渡す（`hY`）。
満ちていない最後の区切りは、`J (F.length / n)` が成り立つ状態の `each` の数を1つ戻した状態で渡す（`hYl`）。ブロックは成功して進むか、
`break` か例外で抜けてよい。利用者のブロックは呼び出しの後に作った番地を書き換えない（受け手の Hash は書き換えてよい）。
終わった状態は、割り切れるときは `J (F.length / n)` が成り立つ状態の数を1つ戻したもの、割り切れないときは最後の区切りのブロックが
`J (F.length / n + 1)` を成り立たせた状態。 -/
theorem hash_each_slice_mut {W : Nat → Prop} {ms : Methods} {k n N a : Nat} {es F : List (Value × Value)} {d : Value}
    {m : Nat} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Hash#each_slice&") (hN : 0 < N) (hN' : N < 2 ^ 62)
    (hnN : n = if 0 < es.length ∧ es.length < N then es.length else N) (hfuel : F.length < c.fuel)
    (hlen : es.length = F.length) (hal : a < h.length) (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (Y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop)
    (hst : HeapUpd W h st.heap) (hh : hashGet st.heap a = some (es, d, m))
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 { st with heap := st.heap.set a (.hash es d (m + 1)) })
    (hread : ∀ i (hi : i < F.length) s, J (i / n) s →
      ∃ es' d' m', hashGet s.heap a = some (es', d', m') ∧ es'[i]? = some F[i])
    (hY : ∀ j (_ : j < F.length / n) s v, J j s → HeapUpd (fun j => W j ∨ j = a) h s.heap →
      assocSliceR F n h.length j s.heap v →
      (∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (j + 1) s') ∨
      (∃ d w s', Y [v] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E }))
    (hYl : 0 < F.length % n → ∀ s v, J (F.length / n) s → HeapUpd (fun j => W j ∨ j = a) h s.heap →
      assocSliceR F n h.length (F.length / n) (hashIterSet (· - 1) a s).heap v →
      (∃ v' s', Y [v] (hashIterSet (· - 1) a s) = (.ok v', s') ∧ s'.env = s.env ∧ J (F.length / n + 1) s') ∨
      (∃ d w s', Y [v] (hashIterSet (· - 1) a s) = (.error (.brkOut d w), s') ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v] (hashIterSet (· - 1) a s) = (.error (.exc cl m rv), s') ∧
        ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 3) (blockName "Hash#each_slice") [.ref "Hash" a, .int N] { c with blk := some Y } st = (r, s') ∧
      ((∃ v' s1, r = .ok v' ∧ s'.env = st.env ∧
          (F.length % n = 0 → J (F.length / n) s1 ∧ s' = { hashIterSet (· - 1) a s1 with env := st.env }) ∧
          (0 < F.length % n → J (F.length / n + 1) s1 ∧ s' = { s1 with env := st.env })) ∨
       (∃ e s1, r = .error e ∧ Q e s1 ∧ (s' = hashIterSet (· - 1) a s1 ∨ s' = s1))) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : hashEachSliceBody.hasProcRet = false := by decide
  have hn : 0 < n := by split at hnN <;> omega
  have hlt : ¬ ((4611686018427387904 : Int) ≤ (N : Int)) := by omega
  have hn0 : N ≠ 0 := by omega
  have hha : st.heap[a]? = some (.hash es d m) := heap_of_hashGet hh
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_hashEachSliceB]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod]
  simp [hashEachSliceBody, Expr.assocEach, enumSizeArgE, enumrNewE, denote, blockGivenM, selfKey, blockMarker,
    List.lookup, rubym, arrLit, allocO,
    enumPushE, Methods.find?, Expr.hasProcRet, Expr.hasProcRetList, cmpA, isAVH, isAV, Value.className, classAncestors, objectTail,
    reservedClassNames, evalBinOp_le, evalBinOp_ge, hlt, hn0,
    withHomeO, selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, Env.lookup, catchRetO, enumR, outOfModelE, bindO]
  have hprL : hashSliceLimitE.assocEach.hasProcRet = false := by decide
  have hlim := hashSliceLimit_run (call := table ms (k + 2)) (c := { mode := c.mode, fuel := c.fuel, blk := some Y })
    (out := st.out) (H := st.heap) (F := st.frames)
    (E := [("%block", Value.bool true), ("self", Value.ref "Hash" a), ("%a", Value.int N)]) rfl rfl hh hnN
  simp only [hprL, hlim]
  simp [Env.set, List.filter, List.lookup]
  rw [sendBlock_hash]
  let W' : Nat → Prop := fun j => W j ∨ j = a
  let Wi : Nat → Prop := fun j => W' j ∨ h.length ≤ j
  let Wq : Nat → Prop := fun j => h.length ≤ j
  let E1 : Env := [("%r", Value.ref "Array" st.heap.length), ("%a", Value.int n), ("%s", Value.int es.length),
    ("%block", Value.bool true), ("self", Value.ref "Hash" a)]
  let ctx : Ctx := { mode := c.mode, fuel := c.fuel, blk := some Y }
  let I : Nat → St → Prop := fun i s => ∃ zs : List Value, zs.length = i ∧
    SliceInvV J zs n (.ref "Hash" a) Wq i { s with frames := s.env :: s.frames } ∧ HeapUpd Wi h s.heap ∧
    AssocTrack F h.length zs s.env s.heap
  let Q' : Error → St → Prop := fun e s => (∃ d w, e = .brkOut d w ∧ ∀ E : Env, Q e { s with env := E }) ∨
    ∃ cl m rv, e = .exc cl m rv ∧ ∀ E : Env, Q e { s with env := E }
  let S0 : St := St.mk E1 st.out (st.heap ++ [.arr []]) st.frames
  have hal' : a < st.heap.length := (List.getElem?_eq_some_iff.1 hha).1
  have hha0 : S0.heap[a]? = some (.hash es d m) := by
    simp only [S0]; rw [List.getElem?_append_left hal']; exact hha
  have hS0 : hashIterSet (· + 1) a S0 = { S0 with heap := S0.heap.set a (.hash es d (m + 1)) } := hashIterSet_heap hha0
  have h0 : I 0 (hashIterSet (· + 1) a S0) := by
    rw [hS0]
    have hset : (st.heap ++ [HeapObj.arr []]).set a (.hash es d (m + 1)) =
        st.heap.set a (.hash es d (m + 1)) ++ [.arr []] := List.set_append_left _ _ hal'
    refine ⟨[], rfl, ⟨E1, st.frames, st.env, st.heap.set a (.hash es d (m + 1)), [.arr []], st.heap.length, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, by simp only [S0, hset], by simp, hst.1, ?_, Nat.zero_le _, ?_⟩, ?_, assocTrack_nil⟩
    · simp only [S0, hset, slicePart_zero]; simp [arrGet]
    · rw [Nat.zero_div]
      simpa using hJ0
    · exact ((hst.mono fun j hj => .inl (.inl hj)).trans (HeapUpd.append _ _ _)).trans
        (HeapUpd.set (W := Wi) (.inl (.inr rfl)) _)
  have hstep : ∀ i (hi : i < F.length) s, I i s →
      (∃ v s', blockO [enumX] [enumX, enumY, cmpVar] (sliceBlkM (table ms (k + 2)) ctx) [.ref "Array" s.heap.length]
          { s with heap := s.heap ++ [.arr [F[i].1, F[i].2]] } = (.ok v, s') ∧ I (i + 1) s') ∨
      (∃ e s', blockO [enumX] [enumX, enumY, cmpVar] (sliceBlkM (table ms (k + 2)) ctx) [.ref "Array" s.heap.length]
          { s with heap := s.heap ++ [.arr [F[i].1, F[i].2]] } = (.error e, s') ∧ Q' e s') := by
    intro i hi s ⟨zs, hzl, hsl, hu, htr⟩
    let v : Value := .ref "Array" s.heap.length
    let s1 : St := { s with heap := s.heap ++ [.arr [F[i].1, F[i].2]] }
    obtain ⟨q0, hr0, hq0, hq0'⟩ : ∃ q0, List.lookup "%r" s.env = some (.ref "Array" q0) ∧ q0 < s.heap.length ∧
        h.length ≤ q0 := by
      obtain ⟨E, F, _, _, _, q, hF, hr, -, -, -, -, -, -, -, -, hq2, hg, -⟩ := hsl
      simp only [List.cons.injEq] at hF
      obtain ⟨rfl, -⟩ := hF
      exact ⟨q, hr, arrGet_lt hg, hq2⟩
    let Wqs : Nat → Prop := fun j => h.length ≤ j ∧ (List.lookup "%r" s.env = some (.ref "Array" j) ∨ s1.heap.length ≤ j)
    have hsl1 : SliceInvV J (zs ++ [v]) n (.ref "Hash" a) Wqs i { s1 with frames := s1.env :: s1.frames } :=
      ((hsl.append _).snoc hzl v).retarget (fun E F q hF hr hq => by
        simp only [List.cons.injEq] at hF
        obtain ⟨rfl, -⟩ := hF
        exact ⟨hq, .inl hr⟩)
    have hu1 : HeapUpd Wi h s1.heap := hu.trans (HeapUpd.append _ _ _)
    have htr1 : AssocTrack F h.length (zs ++ [v]) s1.env s1.heap := htr.snoc hzl hi hu.1 hr0 hq0
    have hil : i < (zs ++ [v]).length := by simp [hzl]
    have hyi : (zs ++ [v])[i] = v := by simp [hzl]
    rcases slice_blk_stepBH (W := W') (Wu := W) (Wi := Wi) (Wq := Wqs) (ms := ms) (k := k) (c := c) (Y := Y) (Q := Q)
        (Fl := st.frames.length) hn (fun j hj => hj) (fun j hj => .inr hj.1) hJe hJh i hil s1 hsl1 hu1
        (fun j hj => ⟨Nat.le_trans hu1.1 hj, .inr hj⟩) (by
          intro j hj s2 v' hJ hu2 ⟨q, hv', hg⟩ ⟨q', hq', hwq, _⟩ hrel hfull
          rw [hv'] at hq'; cases hq'
          have hjl : j < F.length / n := by
            have h1 : (j + 1) * n ≤ F.length := by rw [Nat.succ_mul]; omega
            have h2 := (Nat.le_div_iff_mul_le hn).2 h1
            omega
          have htr2 := htr1.upd hrel (fun p _ hp hne hx => hx.elim hne (fun h => by omega)) (fun _ _ h => h)
          have hR : assocSliceR F n h.length j s2.heap v' := by
            rw [hv']
            refine assocSliceR_of htr2 hg hwq ?_
            simp only [List.length_append, List.length_singleton, hzl]
            omega
          exact hY j hjl s2 v' hJ hu2 hR) with ⟨v', s', e1, hu', hsl'⟩ | ⟨d, w, s', e1, -, hQ⟩ | ⟨cl, m, rv, s', e1, hQ⟩
    · left
      rw [hyi] at e1
      have hnX : ∀ p, h.length ≤ p → p < s1.heap.length → List.lookup "%r" s1.env ≠ some (.ref "Array" p) →
          ¬ (W p ∨ List.lookup "%r" s1.env = some (.ref "Array" p) ∨ s1.heap.length ≤ p) :=
        fun p hp hpl hne hx => hx.elim (hWt p hp) (fun hx => hx.elim hne (fun h => by omega))
      obtain ⟨q', hr', hq''⟩ : ∃ q', List.lookup "%r" s'.env = some (.ref "Array" q') ∧ Wqs q' := by
        obtain ⟨E, F, _, _, _, q, hF, hr, -, -, -, -, -, -, -, -, hq2, -⟩ := hsl'
        simp only [List.cons.injEq] at hF
        obtain ⟨rfl, -⟩ := hF
        exact ⟨q, hr, hq2⟩
      refine ⟨v', s', e1, zs ++ [v], by simp [hzl], hsl'.retarget (fun _ _ _ _ _ h => h.1),
        hu1.trans (hu'.mono fun j hj => ?_), htr1.upd hu' (fun p hp hpl hne => hnX p hp hpl hne) ?_⟩
      · rcases hj with hj | hj | hj
        · exact .inl (.inl hj)
        · rw [show s1.env = s.env from rfl, hr0] at hj; cases hj; exact .inr hq0'
        · exact .inr (Nat.le_trans hu1.1 hj)
      · intro p hp hrp
        rw [hr'] at hrp; cases hrp
        rcases hq''.2 with h' | h'
        · exact h'
        · omega
    · right
      rw [hyi] at e1
      exact ⟨_, s', e1, .inl ⟨d, w, rfl, hQ⟩⟩
    · right
      rw [hyi] at e1
      exact ⟨_, s', e1, .inr ⟨cl, m, rv, rfl, hQ⟩⟩
  have hh0 : hashGet S0.heap a = some (es, d, m) := hashGet_of_eq hha0
  have hreadI : ∀ i (hi : i < F.length) s, I i s → ∃ es' d' m', hashGet s.heap a = some (es', d', m') ∧ es'[i]? = some F[i] := by
    rintro i hi s ⟨_, _, ⟨E, F', E2, H1, t, q, -, -, -, -, -, -, -, -, hH, -, -, -, -, hJ⟩, -⟩
    obtain ⟨es', d', m', hg, hz⟩ := hread i hi _ hJ
    exact ⟨es', d', m', by rw [show s.heap = H1 ++ t from hH]; exact hashGet_append_left hg, hz⟩
  rcases each_assoc_mut (mode := c.mode) (bound := c.fuel) (st := S0)
      (blk := fun ws s => blockO [enumX] [enumX, enumY, cmpVar] (sliceBlkM (table ms (k + 2)) ctx) ws s) I Q' hh0
      hlen hreadI hstep hfuel h0 with ⟨s', e, hI⟩ | ⟨e, s', e2, hq⟩
  · rw [show enumAssocEach = "%each_assoc" from rfl] at e
    obtain ⟨zs, hzl, ⟨E, F', E2, H1, t, q, hF, hr, hm, hx, hy, hc, ha, hself, hH, hq1, hq2, hg, hil, hJ⟩, hu', htr⟩ := hI
    simp only [List.cons.injEq] at hF
    obtain ⟨hE, hFr⟩ := hF
    obtain ⟨hb2, hb1, hb3⟩ := hashIterSet_upd (f := (· - 1)) (a := a) (s := s')
    erw [e, hb1]
    have hqa : ¬ q = a := by have : h.length ≤ q := hq2; omega
    have hgS : arrGet (hashIterSet (· - 1) a s').heap q = some (slicePart zs n zs.length) := by
      rw [hzl]; exact hb2.arrGet hqa hg
    have hlen' : (slicePart zs n zs.length).length = F.length % n := by
      rw [slicePart_length (Nat.le_refl _), hzl]
    have hr0 : List.lookup "%r" s'.env = some (.ref "Array" q) := by rw [hE]; exact hr
    have hm0 : List.lookup blockMarker s'.env = some (.bool true) := by rw [hE]; exact hm
    have hs0 : List.lookup "self" s'.env = some (.ref "Hash" a) := by rw [hE]; exact hself
    have hJs : J (F.length / n) s' := by
      have h1 := hJe _ _ s'.env (hJh _ _ t hJ)
      simp only at hH
      rw [← hH, ← hFr] at h1
      simpa using h1
    have hUs : HeapUpd W' h s'.heap := ⟨hu'.1, fun j hj hw => hu'.2 j hj (fun hx => hx.elim hw (fun hx => by omega))⟩
    have htrS : AssocTrack F h.length zs s'.env (hashIterSet (· - 1) a s').heap :=
      htr.upd hb2 (fun p hp _ _ hx => by omega) (fun _ _ h => h)
    dsimp only
    simp only [hr0]
    simp [dispatch_array, arraySendO, hgS, hlen', evalBinOp, intBinOp]
    by_cases hz : F.length % n = 0
    · have hzz : ¬ (0 : Int) < (F.length : Int) % (n : Int) := by rw [← Int.natCast_emod]; omega
      simp [hzz, hs0]
      refine ⟨_, _, ⟨rfl, rfl⟩, .inl ⟨⟨_, rfl⟩, rfl, { s' with env := st.env }, fun _ => ⟨hJe _ _ _ hJs, ?_⟩,
        fun h => absurd hz (by omega)⟩⟩
      refine Eq.trans ?_ (congrArg (fun s : St => { s with env := st.env }) (hashIterSet_env _ _ s' st.env).symm)
      rw [hb1]
    · have hpos : 0 < F.length % n := Nat.pos_of_ne_zero hz
      have hR : assocSliceR F n h.length (F.length / n) (hashIterSet (· - 1) a s').heap (.ref "Array" q) := by
        refine assocSliceR_of htrS (by rw [hgS, ← hzl, slicePart_end hn]) hq2 (by rw [hzl])
      have hyl : yieldM [Value.ref "Array" q] { mode := c.mode, fuel := c.fuel, blk := some Y }
          { s' with heap := (hashIterSet (· - 1) a s').heap } =
          Y [Value.ref "Array" q] { s' with heap := (hashIterSet (· - 1) a s').heap } :=
        yieldM_run rfl (st := { s' with heap := (hashIterSet (· - 1) a s').heap }) hm0 _
      have hzz : (0 : Int) < (F.length : Int) % (n : Int) := by rw [← Int.natCast_emod]; omega
      simp [hzz, denoteArgs_cons, denoteArgs_nil, denote, rubym, var, Env.lookup_of_lookup hr0]
      erw [hyl]
      rcases hYl hpos s' _ hJs hUs hR with ⟨v', s3, hY2, he3, hJ3⟩ | ⟨d0, w, s3, hY2, hQ⟩ | ⟨cl, m0, rv, s3, hY2, hQ⟩
      · rw [hb1] at hY2
        erw [hY2]
        simp [he3, hs0]
        exact ⟨_, _, ⟨rfl, rfl⟩, .inl ⟨⟨_, rfl⟩, rfl, s3, fun h => absurd h hz, fun _ => ⟨hJ3, rfl⟩⟩⟩
      · rw [hb1] at hY2
        erw [hY2]
        exact ⟨_, _, rfl, .inr ⟨_, rfl, _, by simpa using hQ s3.env, .inr rfl⟩⟩
      · rw [hb1] at hY2
        erw [hY2]
        exact ⟨_, _, rfl, .inr ⟨_, rfl, _, by simpa using hQ s3.env, .inr rfl⟩⟩
  · rw [show enumAssocEach = "%each_assoc" from rfl] at e2
    erw [e2]
    rcases hq with ⟨d0, w, rfl, hQ⟩ | ⟨cl, m0, rv, rfl, hQ⟩
    · exact ⟨_, _, rfl, .inr ⟨_, rfl, s', by simpa using hQ s'.env, .inl rfl⟩⟩
    · exact ⟨_, _, rfl, .inr ⟨_, rfl, s', by simpa using hQ s'.env, .inl rfl⟩⟩

end SpinelSem
