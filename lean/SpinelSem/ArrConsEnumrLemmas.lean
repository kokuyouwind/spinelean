import SpinelSem.EnumrCallLemmas
import SpinelSem.SliceWiRevEachLemmas

/-!
# 配列から直接作った `each_cons` の Enumerator

docs/decisions/2026-12-08-arr-cons-enumr.md。`xs.each_cons(k)`（ブロックなし）は、配列 `xs` と `each_cons` と `k` を覚えた
Enumerator になる。その `%each_pack` は、配列の `each_cons` に、受けた値をそのまま `yield` するブロックをつけて呼ぶ。配列の
`each_cons` は組み込みではなく Enumerable の本体で、窓を組み立てるブロックを配列の組み込みの `each` に渡す（Enumerator の `each_cons` は
同じブロックを `%each_pack` に渡す）。

- `cons_blk_stepB`: 窓を組み立てるブロックの1回ぶんの、組み込みの `each` が呼ぶ形（`blockO`。`cons_blk_runEF` から）
- `arr_each_cons_grow`: 配列の `each_cons(n) { ... }` は、読む要素の列 `F` の窓の新しい配列を順にブロックに渡す。利用者のブロックは
  受け手の配列を書き換えて（伸ばして）よく、`F` は利用者のブロックの不変条件が決める（docs/decisions/2026-12-10-array-cons-grow.md）
- `arr_each_cons_stopsGEF`: 配列の `each_cons(n) { ... }` は、窓の新しい配列を順にブロックに渡す（`ChunkStopsE`。例外・`break` で抜けてよい）。
  `arr_each_cons_grow` の、配列を書き換えない場合
- `arr_cons_enumr_chunkStopsE`: 配列の `each_cons(n)` の Enumerator の `%each_pack` も同じ
- `arr_cons_wi_reverse_each_stopsE`: その `with_index(o)` の Enumerator を `reverse_each { ... }` で回す
-/

namespace SpinelSem

/-- 配列の `each_cons` の本体（Enumerable の `each_cons` の、ブロックなしなら Enumerator を作る形）。`enumrEachConsBody` の
`%each_pack` が `each` になったもの。 -/
def arrEachConsBody : Expr :=
  enumSizeArgE "each_cons" "invalid size" (.ite .blockGiven
    (.seq (.assign enumR (.arr []))
      (.seq (.sendBlock .self "each" [] [enumX] [enumX, enumY, cmpVar] consBlkE) .self))
    (enumrNewE "each_cons" (.var cmpA)))

theorem builtinEnumTarget_arrEachConsB :
    builtinEnumTarget? "Array#each_cons&" =
      some (enumMethod "Array" "each_cons" [cmpA] [] arrEachConsBody, true) := by
  kernel_rfl

/-- **窓を組み立てるブロックの1回ぶん（組み込みの `each` が呼ぶ形）**: `cons_blk_runEF` の、ブロックを `blockO` で呼ぶ形。
ローカル変数 `s.env` が `each_cons` の本体の変数で、`frames` は呼び出し元のまま。不変条件は、ローカル変数を `frames` の先頭に
積んだ状態で `ConsInvV` を言う。 -/
theorem cons_blk_stepBN {W Wi : Nat → Prop} {ms : Methods} {n : Nat} {sv : Value} {k : Nat} {c : Ctx} {Y : Blk} {h : Heap}
    {ys : List Value} {J : Nat → St → Prop} {Q : Error → St → Prop} {Fl : Nat} (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : min n ys.length < c.fuel)
    (hWt : ∀ j, h.length ≤ j → ¬ W j) (hWin : ∀ j, Wi j → W j ∨ h.length ≤ j) (hWW : ∀ j, W j → Wi j)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hY : ∀ j, j < ys.length + 1 - n → ∀ s v, J j s → HeapUpd W h s.heap →
      eachConsR ys n j s.heap v → (∃ q, v = .ref "Array" q ∧ h.length ≤ q) →
      (∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (j + 1) s') ∨
      (∃ d w s', Y [v] s = (.error (.brkOut d w), s') ∧ d < Fl ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E }))
    (i : Nat) (hi : i < ys.length) (s : St) (hs : ConsInvV J ys n sv h Wi i { s with frames := s.env :: s.frames })
    (hu : HeapUpd Wi h s.heap) (hfresh : ∀ j, s.heap.length ≤ j → Wi j) :
    (∃ v' s', blockO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) consBlkE
        { mode := c.mode, fuel := c.fuel, blk := some Y }) [ys[i]] s = (.ok v', s') ∧
        HeapUpd Wi s.heap s'.heap ∧ ConsInvV J ys n sv h Wi (i + 1) { s' with frames := s'.env :: s'.frames }) ∨
    (∃ d w s', blockO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) consBlkE
        { mode := c.mode, fuel := c.fuel, blk := some Y }) [ys[i]] s = (.error (.brkOut d w), s') ∧ d < Fl ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
    (∃ cl m rv s', blockO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) consBlkE
        { mode := c.mode, fuel := c.fuel, blk := some Y }) [ys[i]] s = (.error (.exc cl m rv), s') ∧
        ∀ E : Env, Q (.exc cl m rv) { s' with env := E }) := by
  have hrun := cons_blk_runEFN (ms := ms) (k := k) (Q := Q) (Fl := Fl) hn hn' hfuel hWt hWin hWW hJe hJh hY i hi _ hs hu hfresh
    s.env s.frames rfl
  have hb : bindParams s.env [enumX] [ys[i]] = s.env.set "%x" ys[i] := by simp [bindParams, enumX]
  simp only [blockO, List.length_singleton, Nat.le_refl, and_self, true_or, ite_true, hb]
  rcases hrun with ⟨v', s', h1, h2, h3⟩ | ⟨d, w, s', h1, h2, h3⟩ | ⟨cl, m, rv, s', h1, h2⟩
  · left
    refine ⟨v', { s' with env := restoreVars s.env [enumX, enumY, cmpVar] s'.env }, by rw [h1]; rfl, h2, ?_⟩
    simpa using h3.env (restoreVars s.env [enumX, enumY, cmpVar] s'.env)
  · right; left
    exact ⟨d, w, { s' with env := restoreVars s.env [enumX, enumY, cmpVar] s'.env }, by rw [h1]; rfl, h2,
      fun E => by simpa using h3 E⟩
  · right; right
    exact ⟨cl, m, rv, { s' with env := restoreVars s.env [enumX, enumY, cmpVar] s'.env }, by rw [h1]; rfl,
      fun E => by simpa using h2 E⟩

/-- `cons_blk_stepBN` の系（主張は前のまま）。 -/
theorem cons_blk_stepB {W Wi : Nat → Prop} {ms : Methods} {n : Nat} {sv : Value} {k : Nat} {c : Ctx} {Y : Blk} {h : Heap}
    {ys : List Value} {J : Nat → St → Prop} {Q : Error → St → Prop} {Fl : Nat} (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : ys.length < c.fuel)
    (hWt : ∀ j, h.length ≤ j → ¬ W j) (hWin : ∀ j, Wi j → W j ∨ h.length ≤ j) (hWW : ∀ j, W j → Wi j)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hY : ∀ j, j < ys.length + 1 - n → ∀ s v, J j s → HeapUpd W h s.heap →
      eachConsR ys n j s.heap v → (∃ q, v = .ref "Array" q ∧ h.length ≤ q) →
      (∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (j + 1) s') ∨
      (∃ d w s', Y [v] s = (.error (.brkOut d w), s') ∧ d < Fl ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E }))
    (i : Nat) (hi : i < ys.length) (s : St) (hs : ConsInvV J ys n sv h Wi i { s with frames := s.env :: s.frames })
    (hu : HeapUpd Wi h s.heap) (hfresh : ∀ j, s.heap.length ≤ j → Wi j) :
    (∃ v' s', blockO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) consBlkE
        { mode := c.mode, fuel := c.fuel, blk := some Y }) [ys[i]] s = (.ok v', s') ∧
        HeapUpd Wi s.heap s'.heap ∧ ConsInvV J ys n sv h Wi (i + 1) { s' with frames := s'.env :: s'.frames }) ∨
    (∃ d w s', blockO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) consBlkE
        { mode := c.mode, fuel := c.fuel, blk := some Y }) [ys[i]] s = (.error (.brkOut d w), s') ∧ d < Fl ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
    (∃ cl m rv s', blockO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) consBlkE
        { mode := c.mode, fuel := c.fuel, blk := some Y }) [ys[i]] s = (.error (.exc cl m rv), s') ∧
        ∀ E : Env, Q (.exc cl m rv) { s' with env := E }) :=
  cons_blk_stepBN hn hn' (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hfuel) hWt hWin hWW hJe hJh hY i hi s hs hu hfresh

/-- **ブロックが受け手を書き換えてよい配列の `each_cons(n) { ... }`**: 番地 `p` の配列について、`each_cons(n)`（`0 < n < 2^62`）は、
読む要素の列 `F` の長さ `n` の窓 `(F.drop j).take n` を、呼び出しの前のヒープ `h` より後ろの新しい配列にして `F.length + 1 - n` 個
順に渡す。`F` は利用者のブロックの不変条件 `J` で決まる: `j` 個の窓を渡したあと（`i` 個目までを読み、`j = i + 1 - n`）の配列の `i` 番目は
`F[i]`（`hread`）で、窓を全部渡したあとの配列の長さは `F.length` 以下（`hend`）。ブロックは成功して進むか、`break` か例外で抜けてよい。
利用者のブロックは呼び出しの後に作った番地を書き換えない（受け手の配列 `p` は書き換えてよい）。 -/
theorem arr_each_cons_grow {W : Nat → Prop} {ms : Methods} {k p n : Nat} {c : Ctx} {h : Heap} {F : List Value}
    (hms : NoDef ms "Array#each_cons&") (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : F.length < c.fuel)
    (hWt : ∀ j, h.length ≤ j → ¬ W j) (Y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop)
    (hst : HeapUpd W h st.heap)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t }) (hJ0 : J 0 st)
    (hread : ∀ i (hi : i < F.length) s, J (i + 1 - n) s → ∃ zs, arrGet s.heap p = some zs ∧ zs[i]? = some F[i])
    (hend : ∀ s, J (F.length + 1 - n) s → ∃ zs, arrGet s.heap p = some zs ∧ zs.length ≤ F.length)
    (hY : ∀ i (_ : i < F.length + 1 - n) s v, J i s → HeapUpd W h s.heap →
      (eachConsR F n i s.heap v ∧ ∃ q, v = .ref "Array" q ∧ h.length ≤ q) →
      (∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', Y [v] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 3) (blockName "Array#each_cons") [.ref "Array" p, .int n] { c with blk := some Y } st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J (F.length + 1 - n) s') ∨ (∃ e, r = .error e ∧ Q e s')) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : arrEachConsBody.hasProcRet = false := by decide
  have hpr2 : consBlkE.hasProcRet = false := by decide
  have hlt : ¬ ((4611686018427387904 : Int) ≤ (n : Int)) := by omega
  have hn0 : n ≠ 0 := by omega
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrEachConsB]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod]
  simp [arrEachConsBody, enumSizeArgE, numNotIntE, argErrE, enumrNewE, denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, arrLit, allocO,
    Methods.find?, Expr.hasProcRet, Expr.hasProcRetList, hpr2, cmpA, isAVH, isAV, Value.className, classAncestors, objectTail,
    reservedClassNames, evalBinOp_le, evalBinOp_ge, hlt, hn0,
    withHomeO, selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, Env.lookup, catchRetO, enumR, outOfModelE, bindO]
  rw [sendBlock_array]
  let Wi : Nat → Prop := fun j => W j ∨ h.length ≤ j
  let E1 : Env := [("%r", Value.ref "Array" st.heap.length), ("%block", Value.bool true), ("self", Value.ref "Array" p),
    ("%a", Value.int n)]
  let I : Nat → St → Prop := fun i s =>
    ConsInvV J F n (.ref "Array" p) h Wi i { s with frames := s.env :: s.frames } ∧ HeapUpd Wi h s.heap
  let Q' : Error → St → Prop := fun e s => (∃ d w, e = .brkOut d w ∧ ∀ E : Env, Q e { s with env := E }) ∨
    ∃ cl m rv, e = .exc cl m rv ∧ ∀ E : Env, Q e { s with env := E }
  have h0 : I 0 (St.mk E1 st.out (st.heap ++ [.arr []]) st.frames) := by
    refine ⟨⟨E1, st.frames, st.env, st.heap, [.arr []], st.heap.length, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ => Nat.le_refl _, hst.1, .inr hst.1, ?_, Nat.zero_le _, ?_⟩,
      (hst.mono (fun j hj => .inl hj)).trans (HeapUpd.append _ _ _)⟩
    · rw [consPart_zero]; simp [arrGet]
    · rw [show 0 + 1 - n = 0 by omega]; simpa using hJ0
  have hstep : ∀ i (hi : i < F.length) s, I i s →
      (∃ v s', (blockM [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) consBlkE)).run [F[i]]
          { mode := c.mode, fuel := c.fuel, blk := some Y } s = (.ok v, s') ∧ I (i + 1) s') ∨
      (∃ e s', (blockM [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) consBlkE)).run [F[i]]
          { mode := c.mode, fuel := c.fuel, blk := some Y } s = (.error e, s') ∧ Q' e s') := by
    intro i hi s ⟨hs, hu⟩
    rcases cons_blk_stepB (ms := ms) (k := k) (c := c) (Y := Y) (Q := Q) (Fl := st.frames.length) hn hn' hfuel hWt
        (fun j hj => hj) (fun j hj => .inl hj) hJe hJh (fun j hj s v hJ hu hR hq => hY j hj s v hJ hu ⟨hR, hq⟩) i hi s hs hu
        (fun j hj => .inr (Nat.le_trans hu.1 hj)) with ⟨v', s', h1, h2, h3⟩ | ⟨d, w, s', h1, -, h3⟩ | ⟨cl, m, rv, s', h1, h2⟩
    · exact .inl ⟨v', s', h1, h3, hu.trans h2⟩
    · exact .inr ⟨_, s', h1, .inl ⟨d, w, rfl, h3⟩⟩
    · exact .inr ⟨_, s', h1, .inr ⟨cl, m, rv, rfl, h2⟩⟩
  have hreadI : ∀ i (hi : i < F.length) s, I i s → ∃ zs, arrGet s.heap p = some zs ∧ zs[i]? = some F[i] := by
    intro i hi s hI
    obtain ⟨⟨E, F', E2, H1, t, q, -, -, -, -, -, -, -, -, hH, -, -, -, -, -, hJ⟩, -⟩ := hI
    obtain ⟨zs, hg, hz⟩ := hread i hi _ hJ
    exact ⟨zs, by rw [show s.heap = H1 ++ t from hH]; exact arrGet_append_list hg t, hz⟩
  have hendI : ∀ s, I F.length s → ∃ zs, arrGet s.heap p = some zs ∧ zs.length ≤ F.length := by
    intro s hI
    obtain ⟨⟨E, F', E2, H1, t, q, -, -, -, -, -, -, -, -, hH, -, -, -, -, -, hJ⟩, -⟩ := hI
    obtain ⟨zs, hg, hz⟩ := hend _ hJ
    exact ⟨zs, by rw [show s.heap = H1 ++ t from hH]; exact arrGet_append_list hg t, hz⟩
  dsimp only
  rcases each_arr_mut (mode := c.mode) (bound := c.fuel) (N := F.length)
      (blk := fun ws s => (blockM [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) consBlkE)).run ws
        { mode := c.mode, fuel := c.fuel, blk := some Y } s) I Q'
      (fun i hi s hI => by
        obtain ⟨zs, hg, hz⟩ := hreadI i hi s hI
        exact ⟨zs, F[i], hg, hz, hstep i hi s hI⟩)
      hendI hfuel h0 with ⟨s', e, hI, hu'⟩ | ⟨e, s', e2, hq⟩
  · obtain ⟨E, F', E2, H1, t, q, hF, -, -, -, -, -, -, hself, hH, -, -, -, -, -, hJ⟩ := hI
    simp only [List.cons.injEq] at hF
    obtain ⟨rfl, rfl⟩ := hF
    erw [e]
    simp only [hself]
    refine ⟨_, _, rfl, .inl ⟨⟨_, rfl⟩, rfl, heapUpd_tail_iff.1 hu', ?_⟩⟩
    have := hJe _ _ st.env (hJh _ _ t hJ)
    rw [hH]; simpa using this
  · erw [e2]
    rcases hq with ⟨d, w, rfl, hQ⟩ | ⟨cl, m, rv, rfl, hQ⟩
    · exact ⟨_, _, rfl, .inr ⟨_, rfl, by simpa using hQ s'.env⟩⟩
    · exact ⟨_, _, rfl, .inr ⟨_, rfl, by simpa using hQ s'.env⟩⟩

/-- **配列の `each_cons(n) { ... }`（例外で抜けてよい形・窓の配列が新しいことつき）**: 番地 `p` の配列 `ys` について、`each_cons(n)`
（`0 < n < 2^62`）は、`ys` の長さ `n` の窓 `(ys.drop j).take n` を、呼び出しの前のヒープ `h` より後ろの新しい配列にして
`ys.length + 1 - n` 個順に渡す。ブロックは成功して進むか、`break` か例外で抜けてよい。利用者のブロックは配列 `p` と、呼び出しの後に
作った番地を書き換えない。`enumr_each_cons_stopsGEF` の、受け手が配列の場合。 -/
theorem arr_each_cons_stopsGEF {W : Nat → Prop} {ms : Methods} {k p n : Nat} {c : Ctx} {h : Heap} {ys : List Value}
    (hms : NoDef ms "Array#each_cons&") (hpW : ¬ W p) (ha : arrGet h p = some ys)
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel) (hWt : ∀ j, h.length ≤ j → ¬ W j) :
    ChunkStopsE W (fun y s => table ms (k + 3) (blockName "Array#each_cons") [.ref "Array" p, .int n]
      { c with blk := some y } s) (fun _ => True) h (ys.length + 1 - n)
      (fun i H v => eachConsR ys n i H v ∧ ∃ q, v = .ref "Array" q ∧ h.length ≤ q) := by
  intro Y st J Q _ hst hJe hJh hJ0 hY
  have hpl : ¬ W p := hpW
  obtain ⟨r, s', hrun, hcase⟩ := arr_each_cons_grow (F := ys) (k := k) hms hn hn' hfuel hWt Y st
    (fun i s => J i s ∧ HeapUpd W h s.heap) Q hst
    (fun i s e hJ => ⟨hJe i s e hJ.1, hJ.2⟩)
    (fun i s t hJ => ⟨hJh i s t hJ.1, hJ.2.trans (HeapUpd.append _ _ _)⟩) ⟨hJ0, hst⟩
    (fun i hi s hJ => ⟨ys, hJ.2.arrGet hpl ha, List.getElem?_eq_getElem hi⟩)
    (fun s hJ => ⟨ys, hJ.2.arrGet hpl ha, Nat.le_refl _⟩)
    (fun i hi s v hJ _ hR => (hY i hi s v hJ.1 hJ.2 hR).imp
      (fun ⟨v', s', h1, h2, h3, h4⟩ => ⟨v', s', h1, h2, h3, h4, hJ.2.trans h3⟩) id)
  exact ⟨r, s', hrun, hcase.imp (fun ⟨v', hr, he, hu, hJ⟩ => ⟨v', hr, he, hu, hJ.1⟩) id⟩

/-- 番地 `b` の Enumerator が、配列（番地 `p`）の `each_cons(n)` を覚えていれば、その `%each_pack` は、受けた値をそのまま
`yield` するブロックをつけて配列の `each_cons(n)` を呼ぶ。 -/
theorem arr_cons_pack_unfold {ms : Methods} {k b p : Nat} {n : Int} {fs : List (String × Value)}
    {c : Ctx} {Y : Blk} {st : St} (hms0 : NoDef ms "Enumerator#%each_pack&") (hf : fieldsGet st.heap b = some fs)
    (hrecv : Env.lookup fs enumrRecv = .ref "Array" p) (hmeth : Env.lookup fs enumrMeth = .sym "each_cons")
    (harg : Env.lookup fs enumrArg = .int n) :
    table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b] { c with blk := some Y } st =
      blockCallEnd st.env (callBlockO (table ms (k + 3) (blockName "Array#each_cons") [.ref "Array" p, .int n]
        { c with blk := some (fwdBlk (table ms (k + 3)) c [enumX, enumY] Y) })
        { st with env := [("%block", .bool true), ("self", .ref "Enumerator" b)] }) := by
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
  have hcs : caseSelect c.mode (Value.sym "each_cons") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 11 := by
    cases c.mode <;> rfl
  simp only [hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE true)) _ 11 (by decide)]
  rw [show (enumrKinds.map (enumrCallE true))[11]'_ = enumrCallE true ("each_cons", true, false) from rfl,
    denote_enumrCallE_each_cons _ rfl hf hrecv (by decide)]
  simp [denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, harg,
    denoteArgs_cons, denoteArgs_nil, List.lookup]
  rw [sendBlock_array_enum _ _ (by decide)]
  rfl

/-- **配列の `each_cons(n)` の Enumerator の `%each_pack`（例外で抜けてよい形）**: 番地 `b` の Enumerator が番地 `p` の配列 `ys` の
`each_cons(n)`（`0 < n < 2^62`）を覚えていれば、その `%each_pack` は `ys` の長さ `n` の窓を新しい配列（番地は呼び出しの前のヒープ `h`
より後ろ）にして順にブロックに渡す。ブロックは成功して進むか、`break` か例外で抜けてよい。ブロックは配列 `p` と Enumerator `b` と、
呼び出しの後に作った番地を書き換えない。 -/
theorem arr_cons_enumr_chunkStopsE {W : Nat → Prop} {ms : Methods} {k b p n : Nat} {fs : List (String × Value)}
    {ys : List Value} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#each_cons&") (hbW : ¬ W b) (hpW : ¬ W p)
    (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" p)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (ha : arrGet h p = some ys) (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel) :
    ChunkStopsE W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
      { c with blk := some y } s) (fun _ => True) h (ys.length + 1 - n) (eachConsRF ys n h.length) :=
  chunkStopsE_layer (ls := [enumX, enumY]) (table ms (k + 3)) c
    (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v)
    (arr_each_cons_stopsGEF (k := k) hms1 hpW ha hn hn' hfuel hWt)
    (fun Y st _ hst => arr_cons_pack_unfold hms0 (hst.fieldsGet hbW hf) hrecv hmeth harg) ⟨rfl, rfl, by simp [enumX, enumY]⟩

/-- **配列の `each_cons(n)` の `with_index(o)` の Enumerator を `reverse_each { ... }` で回す（例外で抜けてよい形）**:
番地 `a` の Enumerator が番地 `b` の Enumerator の `with_index(o)` を覚え、`b` が番地 `p` の配列 `ys` の `each_cons(n)`
（`0 < n < 2^62`）を覚えていれば、ヒープの長さが `L` の状態から呼んだ `a` の `reverse_each { ... }` は、`i` 回目に番地 `L + 1` 以上の
組の配列 `[x, o + (S - 1 - i)]` を渡す（`S` は窓の数 `n' + 1 - n`、`n'` は `ys` の長さ。`x` は番地 `L + 1` 以上の配列で、中身は
`ys` の `S - 1 - i` 番目からの長さ `n` の窓）。ブロックは成功して進むか、`break` か例外で抜けてよい。ブロックが書き換えてよい番地 `W` は、
呼び出しより後ろで `L` より前にあること。`revChainS_cons_wi_reverse_each_stopsE` の、一番内側が配列の `each_cons` の場合。 -/
theorem arr_cons_wi_reverse_each_stopsE {W : Nat → Prop} {ms : Methods} {k a b p L n : Nat} {o : Int}
    {ys : List Value} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (hrev : NoDef ms "Enumerator#reverse_each&")
    (hcs : NoDef ms "Array#each_cons&")
    (hW : ∀ j, W j → h.length ≤ j ∧ j < L) (hL : h.length ≤ L) (hwr : WiRecv h a b o)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" p)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (ha : arrGet h p = some ys) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : ys.length < c.fuel) (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807)
    (hfit : ∀ j : Nat, j ≤ ys.length + 1 - n → Fits c.mode (o + j)) :
    ChunkStopsE W (fun y s => table ms (k + 7) (blockName "Enumerator#reverse_each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => s.heap.length = L) h (ys.length + 1 - n)
      (revR (ys.length + 1 - n) (wiR (eachConsRF ys n (L + 1)) o (L + 1))) := by
  have hpl := arrGet_lt ha
  have hbl := fieldsGet_lt hf
  have hlt : ∀ {q}, q < h.length → ¬ (W q ∨ q = L) :=
    fun hq hw => hw.elim (fun hw => by have := (hW _ hw).1; omega) (fun h => by omega)
  refine wi_reverse_each_stopsELR (k := k + 2) (Pb := fun _ => True) hms hwi hrev hW hL hwr
    (fun H hu hH => ⟨trivial, ?_⟩) ?_ ?_ (by omega) (hmode.imp id (fun h => by omega)) hfit
  · have hin := arr_cons_enumr_chunkStopsE (W := fun j => W j ∨ j = L) (k := k) (c := c) (hms _ (by decide)) hcs
      (hlt hbl) (hlt hpl)
      (fun j hj hw => hw.elim (fun hw => by have := (hW j hw).2; omega) (fun h => by omega))
      (hu.fieldsGet (hlt hbl) hf) hrecv hmeth harg (hu.arrGet (hlt hpl) ha) hn hn' hfuel
    rw [hH] at hin
    exact hin
  · intro i H t v ⟨⟨q, hv, hg⟩, hfr⟩
    exact ⟨⟨q, hv, arrGet_append_list hg t⟩, hfr⟩
  · intro i H H' v ⟨⟨q, hv, hg⟩, q', hv', hq'⟩ hu
    have hqq : q = q' := by rw [hv] at hv'; cases hv'; rfl
    subst hqq
    exact ⟨⟨q, hv, hu.arrGet (fun hw => hw.elim (fun hw => by have := (hW _ hw).2; omega) (fun h => by omega)) hg⟩,
      q, hv', hq'⟩

end SpinelSem
