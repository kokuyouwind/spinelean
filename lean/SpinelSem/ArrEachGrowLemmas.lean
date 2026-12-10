import SpinelSem.NumMixLemmas
import SpinelSem.ArrConsEnumrLemmas

/-!
# 終わらない組み込みの `Array#each`

docs/decisions/2026-12-10-array-each-grow.md。組み込みの `Array#each` は毎回いまの配列の `i` 番目を読み直す（`arrNext`。CRuby の
`rb_ary_each` も長さを読み直す）。ブロックが受け手の配列を伸ばし続けると、まだ読んでいない要素がいつも残るので繰り返しは終わらない。

- `blockLoop_arr_outOfFuel`: 上限 `B` より前のどの回でも、いまの配列に `i` 番目があってブロックが成功すれば、繰り返しは上限で
  尽きる（`.outOfFuel`）
- `each_arr_outOfFuel`: それを `ary.each { ... }`（`blockSendO`）に当てた形。どの上限でもそうなら、意味論でも終わらない
- `arr_each_cons_outOfFuel`: 配列の `each_cons(n) { ... }`（Enumerable の本体が配列の `each` に窓を組み立てるブロックを渡す）で、
  上限より長い読む要素の列 `F` のどの窓でも利用者のブロックが成功すれば、呼び出しは上限で尽きる（`arr_each_cons_grow` の終わらない版）
-/

namespace SpinelSem

/-- **終わらない `Array#each` の繰り返し**: 上限 `B` より前のどの回 `i` でも、不変条件 `I i` のもとでいまの配列 `zs` に `i` 番目
`x` があり、ブロックが `x` を受けて成功し `I (i + 1)` に進めるなら、繰り返しは上限で尽きる（`.outOfFuel`）。 -/
theorem blockLoop_arr_outOfFuel {blk : List Value → St → Outcome Value} {b : Nat} (B : Nat) (I : Nat → St → Prop)
    (hstep : ∀ i, i < B → ∀ s, I i s → ∃ zs x, arrGet s.heap b = some zs ∧ zs[i]? = some x ∧
      ∃ v s', blk [x] s = (.ok v, s') ∧ I (i + 1) s') :
    ∀ n i s, i + n ≤ B → I i s → ∃ s', blockLoop blk (arrNext b) i n s = (.error .outOfFuel, s') := by
  intro n
  induction n with
  | zero => intro i s _ _; exact ⟨s, rfl⟩
  | succ n ih =>
    intro i s hn hI
    obtain ⟨zs, x, hb, hx, v, s1, h1, hI1⟩ := hstep i (by omega) s hI
    obtain ⟨s2, h2⟩ := ih (i + 1) s1 (by omega) hI1
    exact ⟨s2, by simp [blockLoop, arrNext, hb, hx, h1, h2]⟩

/-- **終わらない組み込みの `ary.each { ... }`**: 上限 `bound` より前のどの回でも、いまの配列に `i` 番目があってブロックが成功するなら
（`blockLoop_arr_outOfFuel` の前提）、呼び出しは上限で尽きる（`.outOfFuel`）。 -/
theorem each_arr_outOfFuel {blk : List Value → St → Outcome Value} {b : Nat} {bound : Nat} {st : St} (I : Nat → St → Prop)
    (hstep : ∀ i, i < bound → ∀ s, I i s → ∃ zs x, arrGet s.heap b = some zs ∧ zs[i]? = some x ∧
      ∃ v s', blk [x] s = (.ok v, s') ∧ I (i + 1) s')
    (h0 : I 0 st) :
    ∃ s', blockSendO mode blk bound (.ref "Array" b) "each" [] st = (.error .outOfFuel, s') := by
  obtain ⟨s', h⟩ := blockLoop_arr_outOfFuel bound I hstep bound 0 st (by omega) h0
  exact ⟨s', by simp [blockSendO, h]⟩

/-- **終わらない配列の `each_cons(n) { ... }`**: 番地 `p` の配列について、`each_cons(n)`（`0 < n < 2^62`、`n` は繰り返しの上限より
小さい）は、読む要素の列 `F`（上限 `c.fuel` 個以上）の長さ `n` の窓を順に渡す。`F` は利用者のブロックの不変条件 `J` で決まる
（`hread`。`arr_each_cons_grow` と同じ）。どの窓でも利用者のブロックが成功して `J` を進めるなら、`each` が上限まで要素を読み続けるので、
呼び出しは上限で尽きる（`.outOfFuel`）。利用者のブロックは呼び出しの後に作った番地を書き換えない（受け手の配列 `p` は書き換えてよい）。 -/
theorem arr_each_cons_outOfFuel {W : Nat → Prop} {ms : Methods} {k p n : Nat} {c : Ctx} {h : Heap} {F : List Value}
    (hms : NoDef ms "Array#each_cons&") (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : n < c.fuel) (hF : c.fuel ≤ F.length)
    (hWt : ∀ j, h.length ≤ j → ¬ W j) (Y : Blk) (st : St) (J : Nat → St → Prop)
    (hst : HeapUpd W h st.heap)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t }) (hJ0 : J 0 st)
    (hread : ∀ i (hi : i < F.length) s, J (i + 1 - n) s → ∃ zs, arrGet s.heap p = some zs ∧ zs[i]? = some F[i])
    (hY : ∀ i (_ : i < F.length + 1 - n) s v, J i s → HeapUpd W h s.heap →
      (eachConsR F n i s.heap v ∧ ∃ q, v = .ref "Array" q ∧ h.length ≤ q) →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') :
    ∃ s', table ms (k + 3) (blockName "Array#each_cons") [.ref "Array" p, .int n] { c with blk := some Y } st =
      (.error .outOfFuel, s') := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : arrEachConsBody.hasProcRet = false := by decide
  have hpr2 : consBlkE.hasProcRet = false := by decide
  have hlt : ¬ ((4611686018427387904 : Int) ≤ (n : Int)) := by omega
  have hn0 : n ≠ 0 := by omega
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrEachConsB]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod]
  simp [arrEachConsBody, enumSizeArgE, enumrNewE, denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, arrLit, allocO,
    Methods.find?, Expr.hasProcRet, Expr.hasProcRetList, hpr2, cmpA, isAVH, isAV, Value.className, classAncestors, objectTail,
    reservedClassNames, evalBinOp_le, evalBinOp_ge, hlt, hn0,
    withHomeO, selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, Env.lookup, catchRetO, enumR, outOfModelE, bindO]
  rw [sendBlock_array]
  let Wi : Nat → Prop := fun j => W j ∨ h.length ≤ j
  let E1 : Env := [("%r", Value.ref "Array" st.heap.length), ("%block", Value.bool true), ("self", Value.ref "Array" p),
    ("%a", Value.int n)]
  let I : Nat → St → Prop := fun i s =>
    ConsInvV J F n (.ref "Array" p) h Wi i { s with frames := s.env :: s.frames } ∧ HeapUpd Wi h s.heap
  have h0 : I 0 (St.mk E1 st.out (st.heap ++ [.arr []]) st.frames) := by
    refine ⟨⟨E1, st.frames, st.env, st.heap, [.arr []], st.heap.length, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ => Nat.le_refl _, hst.1, .inr hst.1, ?_, Nat.zero_le _, ?_⟩,
      (hst.mono (fun j hj => .inl hj)).trans (HeapUpd.append _ _ _)⟩
    · rw [consPart_zero]; simp [arrGet]
    · rw [show 0 + 1 - n = 0 by omega]; simpa using hJ0
  have hstep : ∀ i (hi : i < F.length) s, I i s →
      ∃ v s', (blockM [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) consBlkE)).run [F[i]]
          { mode := c.mode, fuel := c.fuel, blk := some Y } s = (.ok v, s') ∧ I (i + 1) s' := by
    intro i hi s ⟨hs, hu⟩
    rcases cons_blk_stepBN (ms := ms) (k := k) (c := c) (Y := Y) (Q := fun _ _ => False) (Fl := st.frames.length) hn hn'
        (Nat.lt_of_le_of_lt (Nat.min_le_left _ _) hfuel) hWt
        (fun j hj => hj) (fun j hj => .inl hj) hJe hJh (fun j hj s v hJ hu hR hq => .inl (hY j hj s v hJ hu ⟨hR, hq⟩)) i hi s hs hu
        (fun j hj => .inr (Nat.le_trans hu.1 hj)) with ⟨v', s', h1, h2, h3⟩ | ⟨d, w, s', h1, -, h3⟩ | ⟨cl, m, rv, s', h1, h2⟩
    · exact ⟨v', s', h1, h3, hu.trans h2⟩
    · exact (h3 s'.env).elim
    · exact (h2 s'.env).elim
  have hreadI : ∀ i (hi : i < F.length) s, I i s → ∃ zs, arrGet s.heap p = some zs ∧ zs[i]? = some F[i] := by
    intro i hi s hI
    obtain ⟨⟨E, F', E2, H1, t, q, -, -, -, -, -, -, -, -, hH, -, -, -, -, -, hJ⟩, -⟩ := hI
    obtain ⟨zs, hg, hz⟩ := hread i hi _ hJ
    exact ⟨zs, by rw [show s.heap = H1 ++ t from hH]; exact arrGet_append_list hg t, hz⟩
  dsimp only
  obtain ⟨s', e⟩ := each_arr_outOfFuel (mode := c.mode) (bound := c.fuel)
      (blk := fun ws s => (blockM [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) consBlkE)).run ws
        { mode := c.mode, fuel := c.fuel, blk := some Y } s) I
      (fun i hi s hI => by
        have hiF : i < F.length := by omega
        obtain ⟨zs, hg, hz⟩ := hreadI i hiF s hI
        obtain ⟨v, s', h1, h2⟩ := hstep i hiF s hI
        exact ⟨zs, F[i], hg, hz, v, s', h1, h2⟩)
      h0
  erw [e]
  exact ⟨_, rfl⟩

end SpinelSem
