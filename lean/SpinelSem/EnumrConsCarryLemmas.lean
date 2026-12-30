import SpinelSem.EnumrConsMutateLemmas

/-!
# 窓の2番目より後ろの値をブロックが書き換える `each_cons`

docs/decisions/2026-12-13-enumr-cons-carry.md。`EnumrConsMutateLemmas` の `enumr_each_cons_stopsETXSG` は、窓の中の値の配列のうち
書き換えてよいのを先頭の値（`consHead`。次の窓に入らない）に限っていた。2番目より後ろの値（`s[1]` など）は次の窓にも入るので、
書き換えると次の窓が受ける値が変わる。ここでは、値の関係を「何個の窓を回したあとか」（版）で言い、ブロックが回ごとに版を1つ進める
約束を `ChunkStopsETXSG` の `SR`（`consSRV`）で言う。

- `consWin H p`: ヒープ `H` の最後の番地が配列で、その中に番地 `p` の配列がある（窓の中の値の配列）
- `consSRV Rv L H H'`: 窓の回の約束。`L` 以上で `H` の最後より前の番地は、窓の中の値の配列のほかは変わらない。窓の2番目より後ろの値は、
  版 `j` の値の関係 `Rv j` から版 `j + 1` の値の関係に進む
- `heldConsLRV`: 版つきの値の関係で言う、渡す窓
- `consWinF Fv`・`consSRVF Fv`: 書き換えてよい番地を、窓の中の値が持つ番地 `Fv`（Hash の値 `[組の配列, 番号]` の組の配列など）に広げた形
  （docs/decisions/2026-12-13-hash-cons-pair-carry.md）。`consSRV` は `Fv H v p := v = .ref "Array" p` の `consSRVF`（`consSRV_eq_F`）
- `enumr_each_cons_stopsETXSGVF`: 中の `%each_pack` が版 `i + 1 - n` の値を渡す `ChunkStopsETXM` なら、`each_cons(n) { ... }` は
  `ChunkStopsETXSG`（`SR` が `consSRVF Fv`）。`enumr_each_cons_stopsETXSGV`（`SR` が `consSRV`）はその系
-/

namespace SpinelSem

/-- **窓の中の値の番地**: ヒープ `H` の最後の番地が配列で、その中に番地 `p` の配列がある。 -/
def consWin (H : Heap) (p : Nat) : Prop := ∃ ws, H.getLast? = some (.arr ws) ∧ Value.ref "Array" p ∈ ws

/-- **窓の回の約束（値の関係を持ち越す形）**: 番地 `L` 以上で、`H` の最後の番地より前は、窓の中の値の配列（`consWin`）のほかは
`H'` でも変わらない。窓（`H` の最後の番地の配列 `ws`）の `t` 番目（`0 < t`）の値は、ヒープの先頭 `L'` 個で版 `j` の値の関係
`Rv j (j + t)` が成り立っていれば、`H'` の先頭 `L'` 個で版 `j + 1` の関係が成り立つ。 -/
def consSRV (Rv : Nat → Nat → Nat → Heap → Value → Prop) (L : Nat) (H H' : Heap) : Prop :=
  (∀ p, L ≤ p → p + 1 < H.length → ¬ consWin H p → H'[p]? = H[p]?) ∧
  ∀ j ws, H.getLast? = some (.arr ws) → ∀ t (ht : t < ws.length), 0 < t → ∀ M L', L ≤ M → M < L' → L' ≤ H.length →
    Rv j (j + t) M (H.take L') ws[t] → Rv (j + 1) (j + t) M (H'.take L') ws[t]

/-- **値が持つ番地で言う窓の中の番地**: ヒープ `H` の最後の番地が配列で、その中のある値 `v` について `Fv H v p`。`Fv` は値が持つ
（ブロックが書き換えてよい）配列の番地。`Fv H v p := v = .ref "Array" p` なら `consWin` と同じ。 -/
def consWinF (Fv : Heap → Value → Nat → Prop) (H : Heap) (p : Nat) : Prop :=
  ∃ ws, H.getLast? = some (.arr ws) ∧ ∃ v ∈ ws, Fv H v p

/-- **窓の回の約束（値が持つ番地を書き換えて持ち越す形）**: `consSRV` の前半の「窓の中の値の配列」を、値が持つ番地 `Fv`
（`consWinF`）に広げたもの。後半は `consSRV` と同じ。 -/
def consSRVF (Fv : Heap → Value → Nat → Prop) (Rv : Nat → Nat → Nat → Heap → Value → Prop) (L : Nat) (H H' : Heap) : Prop :=
  (∀ p, L ≤ p → p + 1 < H.length → ¬ consWinF Fv H p → H'[p]? = H[p]?) ∧
  ∀ j ws, H.getLast? = some (.arr ws) → ∀ t (ht : t < ws.length), 0 < t → ∀ M L', L ≤ M → M < L' → L' ≤ H.length →
    Rv j (j + t) M (H.take L') ws[t] → Rv (j + 1) (j + t) M (H'.take L') ws[t]

/-- `consSRV` は、値が持つ番地を値の配列そのものにした `consSRVF`。 -/
theorem consSRV_eq_F (Rv : Nat → Nat → Nat → Heap → Value → Prop) :
    consSRV Rv = consSRVF (fun _ v p => v = .ref "Array" p) Rv := by
  funext L H H'
  simp only [consSRV, consSRVF, consWin, consWinF, exists_eq_right]

theorem consSRVF_of_le {Fv : Heap → Value → Nat → Prop} {Rv : Nat → Nat → Nat → Heap → Value → Prop} {L : Nat} {H H' : Heap}
    (hl : H.length ≤ L) : consSRVF Fv Rv L H H' :=
  ⟨fun _ hp hp' _ => by omega, fun _ _ _ _ _ _ _ _ h1 h2 h3 _ => by omega⟩

theorem heapUpd_of_consSRVF {Fv : Heap → Value → Nat → Prop} {Rv : Nat → Nat → Nat → Heap → Value → Prop} {W : Nat → Prop}
    {L : Nat} {H H' : Heap} (hu : HeapUpd W H H') (hs : consSRVF Fv Rv L H H') :
    HeapUpd (fun p => (W p ∧ p < L) ∨ H.length ≤ p + 1 ∨ consWinF Fv H p) H H' := by
  refine ⟨hu.1, fun p hp hx => ?_⟩
  by_cases hpL : p < L
  · exact hu.2 p hp fun hw => hx (.inl ⟨hw, hpL⟩)
  · exact hs.1 p (by omega) (Decidable.byContradiction fun h => hx (.inr (.inl (by omega)))) (fun hc => hx (.inr (.inr hc)))

/-- **版つきの値の関係で言う窓**: `j` 番目の窓は番地 `L` 以上の配列で、そのときのヒープの最後の番地にあり、要素の数は `n`、`t` 番目の
値は、ある `L` 以上の `M` について版 `j` の関係 `Rv j (j + t) M`。 -/
def heldConsLRV (Rv : Nat → Nat → Nat → Heap → Value → Prop) (n L : Nat) : Nat → Heap → Value → Prop :=
  fun j H v => (∃ q ps, v = .ref "Array" q ∧ L ≤ q ∧ arrGet H q = some ps ∧ ps.length = n ∧
    ∀ t (ht : t < ps.length), ∃ M, L ≤ M ∧ Rv j (j + t) M H ps[t]) ∧ ∀ q, v = .ref "Array" q → q + 1 = H.length

theorem consSRV_of_le {Rv : Nat → Nat → Nat → Heap → Value → Prop} {L : Nat} {H H' : Heap} (hl : H.length ≤ L) :
    consSRV Rv L H H' :=
  ⟨fun _ hp hp' _ => by omega, fun _ _ _ _ _ _ _ _ h1 h2 h3 _ => by omega⟩

theorem heapUpd_of_consSRV {Rv : Nat → Nat → Nat → Heap → Value → Prop} {W : Nat → Prop} {L : Nat} {H H' : Heap}
    (hu : HeapUpd W H H') (hs : consSRV Rv L H H') :
    HeapUpd (fun p => (W p ∧ p < L) ∨ H.length ≤ p + 1 ∨ consWin H p) H H' := by
  refine ⟨hu.1, fun p hp hx => ?_⟩
  by_cases hpL : p < L
  · exact hu.2 p hp fun hw => hx (.inl ⟨hw, hpL⟩)
  · exact hs.1 p (by omega) (Decidable.byContradiction fun h => hx (.inr (.inl (by omega)))) (fun hc => hx (.inr (.inr hc)))

/-- 窓の配列が最後の番地 `q` にあれば、`H.getLast?` はその配列。 -/
theorem getLast_of_arrGet {H : Heap} {q : Nat} {ws : List Value} (hq : q + 1 = H.length) (hg : arrGet H q = some ws) :
    H.getLast? = some (.arr ws) := by
  rw [List.getLast?_eq_getElem?, show H.length - 1 = q by omega]
  unfold arrGet at hg
  split at hg <;> simp_all

/-- 窓の配列が最後の番地にあれば、窓の中の値の番地（`consWin`）は窓のどこかの値。 -/
theorem consWin_win {H : Heap} {q j n p : Nat} {ys : List Value}
    (hg : arrGet H q = some ((ys.drop j).take n)) (hq : q + 1 = H.length) (hc : consWin H p) :
    ∃ t, t < n ∧ ys[j + t]? = some (.ref "Array" p) := by
  obtain ⟨ws, hl, hm⟩ := hc
  rw [getLast_of_arrGet hq hg] at hl
  cases hl
  obtain ⟨t, ht, he⟩ := List.getElem_of_mem hm
  refine ⟨t, by simp at ht; omega, ?_⟩
  rw [← he]
  simp [List.getElem_take, List.getElem_drop]

/-- 窓の配列が最後の番地にあれば、`consWinF Fv` の番地は窓のどこかの値が持つ番地。 -/
theorem consWinF_win {Fv : Heap → Value → Nat → Prop} {H : Heap} {q j n p : Nat} {ys : List Value}
    (hg : arrGet H q = some ((ys.drop j).take n)) (hq : q + 1 = H.length) (hc : consWinF Fv H p) :
    ∃ t, t < n ∧ ∃ v, ys[j + t]? = some v ∧ Fv H v p := by
  obtain ⟨ws, hl, v, hm, hf⟩ := hc
  rw [getLast_of_arrGet hq hg] at hl
  cases hl
  obtain ⟨t, ht, he⟩ := List.getElem_of_mem hm
  refine ⟨t, by simp at ht; omega, v, ?_, hf⟩
  rw [← he]
  simp [List.getElem_take, List.getElem_drop]

theorem ConsInvV.mono {J J' : Nat → St → Prop} {ys : List Value} {n : Nat} {sv : Value} {h : Heap} {Wq : Nat → Prop} {i : Nat}
    {s : St} (hs : ConsInvV J ys n sv h Wq i s) (hJ : ∀ s, J (i + 1 - n) s → J' (i + 1 - n) s) :
    ConsInvV J' ys n sv h Wq i s := by
  obtain ⟨E, F, E2, H1, t, q, hF, h1, h2, h3, h4, h5, h6, h7, hH, hq1, hq2, hWq, hg, hi, hJ0⟩ := hs
  exact ⟨E, F, E2, H1, t, q, hF, h1, h2, h3, h4, h5, h6, h7, hH, hq1, hq2, hWq, hg, hi, hJ _ hJ0⟩

theorem ConsInvV.prefix {J : Nat → St → Prop} {ys : List Value} {n : Nat} {sv : Value} {h : Heap} {Wq : Nat → Prop} {i : Nat}
    {s : St} (hs : ConsInvV J ys n sv h Wq i s) :
    ∃ E2 H1 t F, s.heap = H1 ++ t ∧ J (i + 1 - n) { env := E2, out := s.out, heap := H1, frames := F } := by
  obtain ⟨E, F, E2, H1, t, q, -, -, -, -, -, -, -, -, hH, -, -, -, -, -, hJ0⟩ := hs
  exact ⟨E2, H1, t, F, hH, hJ0⟩

/-- **Enumerator の `each_cons(n) { ... }`（ブロックが窓の中の値の配列を書き換えてよい形）**: `enumr_each_cons_stopsETXSG` の値の
関係を版つきにしたもの。中の Enumerator は `i` 回目に版 `i + 1 - n`（その値が最初に入る窓の番号）の値を渡す。利用者のブロックは、`j` 番目の
窓で、`W` の番地のほか、窓の配列とそれより後ろ、窓の中の値の配列を書き換えてよく、窓の2番目より後ろの値の関係を版 `j` から
版 `j + 1` に進める（`consSRV`）。`Rv j i M H v` は、ヒープの `M` 以上 `H` の長さ未満の番地だけで決まり（`hloc`）、値は `M` 以上の
番地の配列（`hpos`）。中の Enumerator が回しているあいだだけ書き換える番地 `T` は、呼び出しより前の番地。 -/
theorem enumr_each_cons_stopsETXSGVF {B X : Prop} {W T : Nat → Prop} {Rv : Nat → Nat → Nat → Heap → Value → Prop}
    {Fv : Heap → Value → Nat → Prop}
    {ms : Methods} {k a n N : Nat} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Enumerator#each_cons&") (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : min n N < c.fuel)
    (hTt : ∀ j, T j → j < h.length)
    (hloc : ∀ j i M H H' v, Rv j i M H v → H.length ≤ H'.length → (∀ p, M ≤ p → p < H.length → H'[p]? = H[p]?) →
      Rv j i M H' v)
    (hpos : ∀ j i M H v, Rv j i M H v → ∃ p, v = .ref "Array" p ∧ M ≤ p ∧ p < H.length)
    (hfp : ∀ j i M H L v p, Rv j i M (H.take L) v → Fv H v p → M ≤ p ∧ p < L)
    (hin : ChunkStopsETXM B X (fun j => W j ∨ h.length ≤ j) T
      (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun s => h.length ≤ s.heap.length) h N (fun i M H v => Rv (i + 1 - n) i M H v)) :
    ChunkStopsETXSG B X W T (consSRVF Fv Rv h.length) (fun _ _ => True) (fun _ _ => True)
      (fun y s => table ms (k + 3) (blockName "Enumerator#each_cons") [.ref "Enumerator" a, .int n]
      { c with blk := some y } s) (fun _ => True) h (N + 1 - n) (heldConsLRV Rv n h.length) := by
  intro Y st J Q _ hst _ hJe hJT hQT _ hJ0 hY
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : enumrEachConsBody.hasProcRet = false := by decide
  have hpr2 : consBlkE.hasProcRet = false := by decide
  have hlt : ¬ ((4611686018427387904 : Int) ≤ (n : Int)) := by omega
  have hn0 : n ≠ 0 := by omega
  have hsr : ∀ H', consSRVF Fv Rv h.length h H' := fun _ => consSRVF_of_le (by omega)
  dsimp only
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrEachCons]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod]
  simp [enumrEachConsBody, enumSizeArgE, numNotIntE, argErrE, enumrNewE, denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, arrLit, allocO,
    Methods.find?, Expr.hasProcRet, Expr.hasProcRetList, hpr2, cmpA, isAVH, isAV, Value.className, classAncestors, objectTail,
    reservedClassNames, evalBinOp_le, evalBinOp_ge, hlt, hn0,
    withHomeO, selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, Env.lookup, catchRetO, enumR, outOfModelE, bindO]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  let q0 := st.heap.length
  let E1 : Env := [("%r", .ref "Array" q0), ("%mixed", .nil), ("%block", .bool true), ("self", .ref "Enumerator" a), ("%a", .int n)]
  let Bk := yieldBlkO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) consBlkE
    { mode := c.mode, fuel := c.fuel, blk := some Y })
  let W' : Nat → Prop := fun j => W j ∨ h.length ≤ j
  let Wu : Nat → Prop := fun j => W j ∧ j < h.length
  let Wi : Nat → Prop := fun j => (W j ∨ T j) ∨ h.length ≤ j
  let Wq : Nat → Prop := fun j => h.length ≤ j
  let I : Nat → St → Prop := fun i s => ∃ zs : List Value, zs.length = i ∧
    ConsInvV J zs n (.ref "Enumerator" a) h Wq i s ∧ HeapUpd Wi h s.heap ∧
    ∀ E F q, s.frames = E :: F → List.lookup "%r" E = some (.ref "Array" q) →
      ∀ t (ht : t < zs.length), i + 1 - n ≤ t → ∃ M L, h.length ≤ M ∧ (i < n → q < M) ∧ L ≤ s.heap.length ∧
        Rv (i + 1 - n) t M (s.heap.take L) zs[t]
  let Q' : Error → St → Prop := fun e s =>
    (∃ d w, e = .brkOut d w ∧ d < st.frames.length ∧ ∀ E : Env, Q e { s with env := E, frames := s.frames.tail }) ∨
    (∃ cl m rv, e = .exc cl m rv ∧ ∀ E : Env, Q e { s with env := E, frames := s.frames.tail })
  have hqT : ∀ j, Wq j → ¬ T j := fun j hj hT => by have := hTt j hT; simp only [Wq] at hj; omega
  have hI0 : I 0 (St.mk E1 st.out (st.heap ++ [.arr []]) (E1 :: st.frames)) := by
    refine ⟨[], rfl, ⟨E1, st.frames, st.env, st.heap, [.arr []], q0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ => Nat.le_refl _, hst.1, hst.1, ?_, Nat.zero_le _, ?_⟩, ((hst.mono fun _ h => .inl (.inl h)).trans (HeapUpd.append _ _ _)),
      fun _ _ _ _ _ t ht => absurd ht (Nat.not_lt_zero _)⟩
    · rw [consPart_zero]; simp [arrGet, q0]
    · rw [show 0 + 1 - n = 0 by omega]; simpa using hJ0
  obtain ⟨r, s', hrun, hcase⟩ := hin Bk (St.mk E1 st.out (st.heap ++ [.arr []]) (E1 :: st.frames)) I Q'
    (by simp; have := hst.1; omega) ((hst.mono fun _ h => .inl h).trans (HeapUpd.append _ _ _))
    (fun _ _ _ hs => hs)
    (fun i s H ⟨zs, hzl, hsl, hu, htr⟩ hT => ⟨zs, hzl, by simpa using hsl.updT (fun i s H hJ hu => hJT i s H hJ hu trivial) hqT hT s.env,
      hu.trans (hT.mono fun _ h => .inl (.inr h)), fun E F q hF hr t ht hle =>
        (htr E F q hF hr t ht hle).imp fun M ⟨L, hM1, hM2, hL, hM3⟩ =>
          ⟨L, hM1, hM2, Nat.le_trans hL hT.1,
            (rin_take_upd (hloc _) hM3 hL hT (fun p hp _ hx => by have := hTt p hx; omega)).2⟩⟩)
    (fun e s H hQ hT hl => by
      rcases hQ with ⟨d, w, rfl, hd, hQ⟩ | ⟨cl, m, rv, rfl, hQ⟩
      · exact .inl ⟨d, w, rfl, hd, fun E => by simpa using hQT _ _ H (hQ E) hT trivial hl⟩
      · exact .inr ⟨cl, m, rv, rfl, fun E => by simpa using hQT _ _ H (hQ E) hT trivial hl⟩)
    hI0
    (fun i hi s0 e H v ⟨zs, hzl, hsl, hu0, htr⟩ hT hu hR => by
      obtain ⟨E, F, q, hF, hr, hqlt, hqW⟩ : ∃ E F q, s0.frames = E :: F ∧ List.lookup "%r" E = some (.ref "Array" q) ∧
          q < s0.heap.length ∧ Wq q := by
        obtain ⟨E, F, _, _, _, q, hF, hr, -, -, -, -, -, -, -, -, -, hWq, hg, -⟩ := hsl
        exact ⟨E, F, q, hF, hr, arrGet_lt hg, hWq⟩
      let s : St := { s0 with env := e, heap := H }
      let zs' := zs ++ [v]
      have hz : zs'.length = i + 1 := by simp [zs', hzl]
      have hsl1 : ConsInvV J zs' n (.ref "Enumerator" a) h Wq i s :=
        (hsl.updT (fun i s H hJ hu => hJT i s H hJ hu trivial) hqT hT e).snoc hzl v
      have hu1 : HeapUpd Wi h H := hu.mono fun j hj => by
        rcases hj with (hj | hj) | hj
        · exact .inl (.inl hj)
        · exact .inr hj
        · exact .inl (.inr hj)
      have htr1 : ∀ t (ht : t < zs'.length), i + 1 - n ≤ t →
          ∃ M L, h.length ≤ M ∧ (i < n → q < M) ∧ L ≤ H.length ∧ Rv (i + 1 - n) t M (H.take L) zs'[t] := by
        intro t ht hle
        by_cases htl : t < zs.length
        · obtain ⟨M, L, hM1, hM2, hL, hM3⟩ := htr E F q hF hr t htl hle
          refine ⟨M, L, hM1, hM2, Nat.le_trans hL hT.1, ?_⟩
          simp only [zs']
          rw [List.getElem_append_left htl]
          exact (rin_take_upd (hloc _) hM3 hL hT (fun p hp _ hx => by have := hTt p hx; omega)).2
        · have hte : t = zs.length := by simp [zs'] at ht; omega
          subst hte
          refine ⟨s0.heap.length, H.length, hu0.1, fun _ => hqlt, Nat.le_refl _, ?_⟩
          simp only [zs']
          rw [List.getElem_append_right (Nat.le_refl _)]
          simp only [Nat.sub_self, List.getElem_singleton]
          rw [List.take_length]; exact hzl ▸ hR
      let Xb : Nat → Prop := fun p => n ≤ i + 1 ∧ h.length ≤ p ∧ p < H.length ∧ (i < n → q < p)
      have hXb : ∀ p, Xb p → h.length ≤ p ∧ p < H.length ∧ (i < n → q < p) := fun _ hp => hp.2
      have hil : i < zs'.length := by simp [zs', hzl]
      have hyi : zs'[i] = v := by simp [zs', hzl]
      have hiN : i + 1 ≤ N := hi
      have hfuel' : min n zs'.length < c.fuel := by simp [zs', hzl]; omega
      let Extra : St → Prop := fun s2 => ∀ t (ht : t < zs'.length), i + 2 - n ≤ t → ∀ M L, h.length ≤ M → (i < n → q < M) →
        L ≤ H.length → Rv (i + 1 - n) t M (H.take L) zs'[t] → L ≤ s2.heap.length ∧ Rv (i + 2 - n) t M (s2.heap.take L) zs'[t]
      let J' : Nat → St → Prop := fun j s2 => J j s2 ∧ (j = i + 2 - n → n ≤ i + 1 → Extra s2)
      have hsl1' : ConsInvV J' zs' n (.ref "Enumerator" a) h Wq i s :=
        hsl1.mono fun _ hJ => ⟨hJ, fun he hni => absurd he (by omega)⟩
      let Qs : Error → St → Prop := fun e s2 => Q e s2 ∧
        (B → (∃ d w, e = .brkOut d w) → HeapUpd W' H s2.heap) ∧ (X → (∃ cl m rv, e = .exc cl m rv) → HeapUpd W' H s2.heap)
      have hrelW : ∀ s1 s3 : St,
          HeapUpd (fun j => (i < n ∧ List.lookup "%r" E = some (.ref "Array" j)) ∨ H.length ≤ j) H s1.heap →
          HeapUpd W s1.heap s3.heap → HeapUpd W' H s3.heap := fun s1 s3 hrel hw =>
        (hrel.mono fun p hp => hp.elim (fun hx => .inr (by rw [hr] at hx; cases hx.2; exact hqW))
          (fun hx => .inr (Nat.le_trans hu1.1 hx))).trans (hw.mono fun _ h => .inl h)
      rcases cons_blk_stepEQH (W := fun j => Wu j ∨ T j) (Wu := fun p => Wu p ∨ Xb p) (Wi := Wi) (Wq := Wq) (ms := ms) (k := k) (a := a) (c := c)
          (Y := Y) (J := J') (Q := Qs) (Fl := st.frames.length) hn hn' hfuel'
          (fun j hj => by
            rcases hj with (hj | hj) | hj
            · by_cases hjl : j < h.length
              · exact .inl (.inl ⟨hj, hjl⟩)
              · exact .inr (by omega)
            · exact .inl (.inr hj)
            · exact .inr hj)
          (fun j hj => .inr hj)
          (fun i s e hJ => ⟨hJe i s e hJ.1, hJ.2⟩)
          (fun i0 s2 t2 hJ => ⟨hJT i0 s2 _ hJ.1 (HeapUpd.append _ _ _) trivial, fun he hni t' ht hle M L h1 h2 h3 hr' => by
            obtain ⟨x, y⟩ := hJ.2 he hni t' ht hle M L h1 h2 h3 hr'
            refine ⟨by simp; omega, ?_⟩
            show Rv (i + 2 - n) t' M ((s2.heap ++ t2).take L) zs'[t']
            rw [List.take_append_of_le_length x]; exact y⟩)
          i hil s E F hF hsl1' hu1
          (fun j hj => Nat.le_trans hu1.1 hj)
          (fun p hp => hp.elim (fun hw => ⟨Nat.lt_of_lt_of_le hw.2 hu1.1, fun _ q' hq' p_eq => by
              rw [hr] at hq'; cases hq'; subst p_eq; have := hw.2; simp only [Wq] at hqW; omega⟩)
            (fun hx => ⟨(hXb p hx).2.1, fun hlt' q' hq' p_eq => by
              rw [hr] at hq'; cases hq'; subst p_eq; have := (hXb _ hx).2.2 hlt'; omega⟩))
          (by
            intro j hj s1 vv hJ hu' hEach hq hrel hji
            have hjN : j < N + 1 - n := by simp [zs', hzl] at hj; omega
            have hjn : j + n = zs.length + 1 := by simp [zs', hzl] at hj; omega
            obtain ⟨q1, hv1, hg1⟩ := hEach
            obtain ⟨q2, hv2, hq2, hql⟩ := hq
            rw [hv1] at hv2; cases hv2
            have hfrz : ∀ t (ht : t < zs'.length) M L, h.length ≤ M → (i < n → q < M) → L ≤ H.length →
                Rv (i + 1 - n) t M (H.take L) zs'[t] →
                Rv (i + 1 - n) t M s1.heap zs'[t] ∧ Rv (i + 1 - n) t M (s1.heap.take L) zs'[t] :=
              fun t ht M L hM1 hM2 hL hM3 => rin_take_upd (hloc _) hM3 hL hrel (fun p hp hpL hx => hx.elim
                (fun hx => by rw [hr] at hx; cases hx.2; have := hM2 hx.1; omega)
                (fun hx => absurd (Nat.lt_of_lt_of_le hpL hL) (Nat.not_lt.2 hx)))
            have hR' : heldConsLRV Rv n h.length j s1.heap vv := by
              refine ⟨?_, fun q' hq' => by rw [hv1] at hq'; cases hq'; exact hql⟩
              refine ⟨q1, _, hv1, hq2, hg1, by simp [zs', hzl]; omega, fun t ht => ?_⟩
              have ht' : t < n := by simp at ht; omega
              have heq : ((zs'.drop j).take n)[t] = zs'[j + t]'(by simp [zs', hzl]; omega) := by
                simp [List.getElem_take, List.getElem_drop]
              rw [heq]
              obtain ⟨M, L, hM1, hM2, hL, hM3⟩ := htr1 (j + t) (by simp [zs', hzl]; omega) (by omega)
              exact ⟨M, hM1, hji ▸ (hfrz _ _ M L hM1 hM2 hL hM3).1⟩
            rcases hY j hjN s1 vv hJ.1 (hu'.mono fun p hp => hp.imp_left And.left) hR' with
                ⟨v', s3, hY2, he3, hu3, hsr3, hJ3⟩ | ⟨d, w, s3, hY2, hd, hB, hQ⟩ | ⟨cl, m, rv, s3, hY2, hX, hQ⟩
            · refine .inl ⟨v', s3, hY2, he3, (heapUpd_of_consSRVF hu3 hsr3).mono fun p hp => ?_, hJ3, fun _ hni => ?_⟩
              · rcases hp with hp | hp | hp
                · exact .inl (.inl hp)
                · exact .inr hp
                · obtain ⟨t, ht, v0, hpt, hfv⟩ := consWinF_win hg1 hql hp
                  have hjt : j + t < zs'.length := (List.getElem?_eq_some_iff.1 hpt).1
                  have hv0 : zs'[j + t] = v0 := (List.getElem?_eq_some_iff.1 hpt).2
                  obtain ⟨M, L, hM1, hM2, hL, hM3⟩ := htr1 (j + t) hjt (by omega)
                  have hb := hfp _ _ _ _ _ _ _ (hv0 ▸ (hfrz _ _ M L hM1 hM2 hL hM3).2) hfv
                  exact .inl (.inr ⟨by omega, by omega, by omega, fun hlt' => by have := hM2 hlt'; omega⟩)
              · intro t ht hle M L hM1 hM2 hL hM3
                have hjt : j + 1 ≤ t := by omega
                obtain ⟨d, rfl⟩ : ∃ d, t = j + d := ⟨t - j, by omega⟩
                have hfr := (hfrz _ ht M L hM1 hM2 hL hM3).2
                have hlast := getLast_of_arrGet hql hg1
                have hdl : d < ((zs'.drop j).take n).length := by simp only [List.length_take, List.length_drop]; omega
                have heq : ((zs'.drop j).take n)[d] = zs'[j + d] := by simp [List.getElem_take, List.getElem_drop]
                obtain ⟨p', hp', hMp, hpL⟩ := hpos _ _ _ _ _ hM3
                have hLl : (H.take L).length ≤ L := by rw [List.length_take]; omega
                have hs1 : H.length ≤ s1.heap.length := hrel.1
                have key := hsr3.2 j _ hlast d hdl (by omega) M L hM1 (by omega) (by omega)
                  (by rw [heq]; have e : i + 1 - n = j := hji.symm; rw [e] at hfr; exact hfr)
                rw [heq] at key
                refine ⟨by have := hu3.1; omega, ?_⟩
                rw [show i + 2 - n = j + 1 by omega]
                exact key
            · exact .inr (.inl ⟨d, w, s3, hY2, hd, fun E => ⟨hQ E, fun hb _ => hrelW s1 s3 hrel (hB hb).1,
                (fun _ ⟨_, _, _, h⟩ => by cases h)⟩⟩)
            · exact .inr (.inr ⟨cl, m, rv, s3, hY2, fun E => ⟨hQ E, (fun _ ⟨_, _, h⟩ => by cases h),
                fun hx _ => hrelW s1 s3 hrel (hX hx).1⟩⟩)) with
        ⟨v', s'', e1, he1, hu'', hsl'', hsame⟩ | ⟨d, w, s'', e1, hd, hQ⟩ | ⟨cl, m, rv, s'', e1, hQ⟩
      · rw [hyi] at e1
        obtain ⟨E2', H1', t'', F', hH', hJ'⟩ := hsl''.prefix
        refine .inl ⟨v', s'', e1, he1, hu''.mono fun j hj => ?_, zs', by simp [zs', hzl], hsl''.mono fun _ h => h.1,
          hu1.trans (hu''.mono fun j hj => ?_), ?_⟩
        · rcases hj with (hj | hj) | hj | hj
          · exact .inl hj.1
          · exact .inr (hXb j hj).1
          · rw [hr] at hj; cases hj.2; exact .inr hqW
          · exact .inr (Nat.le_trans hu1.1 hj)
        · rcases hj with (hj | hj) | hj | hj
          · exact .inl (.inl hj.1)
          · exact .inr (hXb j hj).1
          · rw [hr] at hj; cases hj.2; exact .inr hqW
          · exact .inr (Nat.le_trans hu1.1 hj)
        · intro E' F' q' hF' hr' t ht hle
          obtain ⟨M, L, hM1, hM2, hL, hM3⟩ := htr1 t ht (by omega)
          by_cases hni : n ≤ i + 1
          · obtain ⟨hL', hR'⟩ := hJ'.2 (by omega) hni t ht (by omega) M L hM1 hM2 hL hM3
            have hL2 : L ≤ H1'.length := hL'
            refine ⟨M, L, hM1, fun hlt' => by omega, by rw [hH', List.length_append]; omega, ?_⟩
            rw [show i + 1 + 1 - n = i + 2 - n by omega, hH', List.take_append_of_le_length hL']
            exact hR'
          · refine ⟨M, L, hM1, fun hlt' => ?_, Nat.le_trans hL hu''.1, ?_⟩
            · have hqq : q' = q := by
                have := hsame (by omega) E' F' hF'
                rw [hr', hr] at this; cases this; rfl
              subst hqq
              exact hM2 (by omega)
            · rw [show i + 1 + 1 - n = i + 1 - n by omega]
              refine (rin_take_upd (hloc _) hM3 hL hu'' (fun p hp hpL hx => hx.elim
                (fun hW => hW.elim (fun hW => by have := hW.2; omega) (fun hX => absurd hX.1 hni))
                (fun hx => hx.elim (fun hx => by rw [hr] at hx; cases hx.2; have := hM2 hx.1; omega)
                  (fun hx => absurd (Nat.lt_of_lt_of_le hpL hL) (Nat.not_lt.2 hx))))).2
      · rw [hyi] at e1
        exact .inr (.inl ⟨d, w, s'', e1, by simp; omega, fun hb => by simpa using (hQ s''.env).2.1 hb ⟨d, w, rfl⟩,
          fun E => .inl ⟨d, w, rfl, hd, fun E' => by simpa using (hQ E').1⟩⟩)
      · rw [hyi] at e1
        exact .inr (.inr ⟨cl, m, rv, s'', e1, fun hx => by simpa using (hQ s''.env).2.2 hx ⟨cl, m, rv, rfl⟩,
          fun E => .inr ⟨cl, m, rv, rfl, fun E' => by simpa using (hQ E').1⟩⟩))
  dsimp only at hrun
  rcases hcase with ⟨x, rfl, he', hu', hIn⟩ | ⟨e, rfl, ⟨d, w, rfl, hd, hQ⟩ | ⟨cl, m, rv, rfl, hQ⟩, hBr, hXr⟩
  · obtain ⟨zs, hzl, ⟨E, F, E2, H1, t, q, hF, hr, hm, hx, hy, hc, ha, hself, hH, hq1, hq2, hWq, hg, hil, hJ⟩, -, -⟩ := hIn
    have hcb := callBlockO_ok (st := St.mk E1 st.out (st.heap ++ [.arr []]) st.frames) hrun hF
    erw [hcb]
    simp [hself]
    refine ⟨_, _, ⟨rfl, rfl⟩, .inl ⟨⟨_, rfl⟩, rfl, heapUpd_tail_iff.1 hu', hsr _, ?_⟩⟩
    have := hJe _ _ st.env (hJT _ _ _ hJ (HeapUpd.append _ _ t) trivial)
    rw [hH]; simpa using this
  · have hcb : callBlockO (table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
        { c with blk := some Bk }) (St.mk E1 st.out (st.heap ++ [.arr []]) st.frames) =
        (.error (.brkOut d w), popFrameSt (St.mk E1 st.out (st.heap ++ [.arr []]) st.frames) s') := by
      simp only [callBlockO]
      erw [hrun]
      simp [Nat.ne_of_lt hd]
    erw [hcb]
    exact ⟨_, _, rfl, .inr ⟨_, rfl, by simpa [popFrameSt] using hQ (s'.frames.headD E1),
      fun hb _ _ _ => ⟨by simpa [popFrameSt] using heapUpd_tail_iff.1 (hBr hb d w rfl), hsr _⟩, (fun _ _ _ _ h => by cases h)⟩⟩
  · have hcb := callBlockO_exc (st := St.mk E1 st.out (st.heap ++ [.arr []]) st.frames) hrun
    erw [hcb]
    exact ⟨_, _, rfl, .inr ⟨_, rfl, by simpa [popFrameSt] using hQ _, (fun _ _ _ h => by cases h),
      fun hx _ _ _ _ => ⟨by simpa [popFrameSt] using heapUpd_tail_iff.1 (hXr hx cl m rv rfl), hsr _⟩⟩⟩

/-- **Enumerator の `each_cons(n) { ... }`（ブロックが窓の中の値の配列を書き換えてよい形）**: `enumr_each_cons_stopsETXSGVF` の、値が持つ
番地を値の配列そのものにした系。 -/
theorem enumr_each_cons_stopsETXSGV {B X : Prop} {W T : Nat → Prop} {Rv : Nat → Nat → Nat → Heap → Value → Prop}
    {ms : Methods} {k a n N : Nat} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Enumerator#each_cons&") (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : min n N < c.fuel)
    (hTt : ∀ j, T j → j < h.length)
    (hloc : ∀ j i M H H' v, Rv j i M H v → H.length ≤ H'.length → (∀ p, M ≤ p → p < H.length → H'[p]? = H[p]?) →
      Rv j i M H' v)
    (hpos : ∀ j i M H v, Rv j i M H v → ∃ p, v = .ref "Array" p ∧ M ≤ p ∧ p < H.length)
    (hin : ChunkStopsETXM B X (fun j => W j ∨ h.length ≤ j) T
      (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun s => h.length ≤ s.heap.length) h N (fun i M H v => Rv (i + 1 - n) i M H v)) :
    ChunkStopsETXSG B X W T (consSRV Rv h.length) (fun _ _ => True) (fun _ _ => True)
      (fun y s => table ms (k + 3) (blockName "Enumerator#each_cons") [.ref "Enumerator" a, .int n]
      { c with blk := some y } s) (fun _ => True) h (N + 1 - n) (heldConsLRV Rv n h.length) := by
  rw [consSRV_eq_F]
  exact enumr_each_cons_stopsETXSGVF hms hn hn' hfuel hTt hloc hpos (fun _ _ _ _ _ _ _ hr hf => by
    subst hf
    obtain ⟨p', hp', hM, hl⟩ := hpos _ _ _ _ _ hr
    cases hp'
    exact ⟨hM, by simp at hl; omega⟩) hin

end SpinelSem
