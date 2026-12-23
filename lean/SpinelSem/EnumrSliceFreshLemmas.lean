import SpinelSem.SliceConsStopsELemmas
import SpinelSem.HashSliceConsWiRevLemmas
import SpinelSem.HashEwoLemmas

/-!
# 値が新しい配列の Enumerator を受け手にした `each_slice`

docs/decisions/2026-12-12-enumr-slice-fresh.md。これまでの Enumerator の `each_slice(n) { ... }` の約束（`enumr_each_slice_stopsGEF`）は、
中の `%each_pack` が渡す値が前もって決まった列（`seqR ys`）の場合だけだった。`h.each_with_object(memo).each_slice(2)` のように、
中の Enumerator が回すたびに新しい配列（`[組の配列, memo]`）を作って渡す場合は、区切りの配列にためた値が指す配列の中身を、
そのあとの書き換え（組み立てかけの区切りの配列への `<<`、利用者のブロックの書き換え、中の Enumerator が回しているあいだだけ
書き換える番地）を越えて追う必要がある。中の約束を、値がその回の始まりより後ろに作られる形（`ChunkStopsETXM`）で受け取ると、
組み立てかけの区切りの配列はその回より前に作ったものなので、値が指す配列と重ならない。

- `SliceInvV.updT`: 組み立てかけの区切りの不変条件は、`T` の番地の書き換えで崩れない
- `slice_blk_stepEQH`: `each_slice` の `%each_pack` に渡すブロックの1回ぶん（`slice_blk_runEQH` の `yieldBlkO` 版）
- `heldSliceR`: `j` 番目の区切りは呼び出しより後ろの新しい配列で、`t` 番目の値は `Rin (j * n + t) M` を満たす
- `enumr_each_slice_stopsETXM`: 中の `%each_pack` が `ChunkStopsETXM` なら、`each_slice(n) { ... }` は `ChunkStopsETX`
- `enumr_slice_enumr_chunkStopsETX`: それを Enumerator にした `%each_pack`
- `hash_ewo_slice_chunkStopsETX`: `h.each_with_object(g).each_slice(n)` の Enumerator の `%each_pack`。`heldEwo_at` はその区切りの中身
-/

namespace SpinelSem

/-- **組み立てかけの区切りの不変条件と `T` の書き換え**: 利用者の不変条件 `J` が `T` の番地の書き換えで崩れず、組み立てかけの区切りの
配列の番地が `T` でなければ、`SliceInvV` はヒープの `T` の番地の書き換え（と末尾への追加）とローカル変数の取り替えで崩れない。 -/
theorem SliceInvV.updT {J : Nat → St → Prop} {ys : List Value} {n : Nat} {sv : Value} {Wq T : Nat → Prop} {i : Nat} {s : St}
    (hs : SliceInvV J ys n sv Wq i s) (hJT : ∀ i s (H : Heap), J i s → HeapUpd T s.heap H → J i { s with heap := H })
    (hqT : ∀ j, Wq j → ¬ T j) {H : Heap} (hu : HeapUpd T s.heap H) (e : Env) :
    SliceInvV J ys n sv Wq i { s with env := e, heap := H } := by
  obtain ⟨E, F, E2, H1, t, q, hF, h1, h2, h3, h4, h5, h6, h7, hH, hq1, hq2, hg, hi, hJ⟩ := hs
  have hl : H1.length ≤ H.length := by have := hu.1; rw [hH] at this; simp at this; omega
  have hu1 : HeapUpd T H1 (H.take H1.length) := by
    refine ⟨by simp; omega, fun j hj hT => ?_⟩
    rw [List.getElem?_take_of_lt hj, hu.2 j (by rw [hH]; simp; omega) hT, hH, List.getElem?_append_left hj]
  refine ⟨E, F, E2, H.take H1.length, H.drop H1.length, q, hF, h1, h2, h3, h4, h5, h6, h7, (List.take_append_drop _ _).symm,
    by simp; omega, hq2, hu.arrGet (hqT q hq2) hg, hi, ?_⟩
  simpa using hJT _ _ _ hJ hu1

/-- **`each_slice` の `%each_pack` に渡すブロックの1回ぶん（ヒープの関係を受け渡す形）**: `slice_blk_stepEQ` の、`slice_blk_runEQH` の
前提と結論のヒープの関係をそのまま受け渡す形。区切りが満ちなかった回は、組み立てかけの区切りの配列（`%r`）が変わらず、
ヒープで書き換えるのもその配列だけ。 -/
theorem slice_blk_stepEQH {W Wu Wi Wq : Nat → Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {Y : Blk} {h : Heap}
    {ys : List Value} {J : Nat → St → Prop} {Q : Error → St → Prop} {Fl : Nat} (hn : 0 < n)
    (hWin : ∀ j, Wi j → W j ∨ h.length ≤ j) (hWq : ∀ j, Wq j → Wi j)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (i : Nat) (hi : i < ys.length) (s : St) (E : Env) (F : List Env) (hF : s.frames = E :: F)
    (hs : SliceInvV J ys n (.ref "Enumerator" a) Wq i s)
    (hu : HeapUpd Wi h s.heap) (hfresh : ∀ j, s.heap.length ≤ j → Wq j)
    (hY : ∀ j, j < sliceLen ys.length n → ∀ s1 v, J j s1 → HeapUpd W h s1.heap →
      eachSliceR ys n j s1.heap v → (∃ q, v = .ref "Array" q ∧ Wq q) →
      HeapUpd (fun j => List.lookup "%r" E = some (.ref "Array" j) ∨ s.heap.length ≤ j) s.heap s1.heap → j * n + n ≤ i + 1 →
      j = i / n →
      (∃ v' s', Y [v] s1 = (.ok v', s') ∧ s'.env = s1.env ∧ HeapUpd Wu s1.heap s'.heap ∧ J (j + 1) s') ∨
      (∃ d w s', Y [v] s1 = (.error (.brkOut d w), s') ∧ d < Fl ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v] s1 = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    (∃ v' s', yieldBlkO [enumX] [enumX, enumY, cmpVar] (sliceBlkM (table ms (k + 2)) { mode := c.mode, fuel := c.fuel, blk := some Y })
        [ys[i]] s = (.ok v', s') ∧ s'.env = s.env ∧
        HeapUpd (fun j => Wu j ∨ List.lookup "%r" E = some (.ref "Array" j) ∨ s.heap.length ≤ j) s.heap s'.heap ∧
        SliceInvV J ys n (.ref "Enumerator" a) Wq (i + 1) s' ∧
        (i % n + 1 < n → (∀ E' F', s'.frames = E' :: F' → List.lookup "%r" E' = List.lookup "%r" E) ∧
          HeapUpd (fun j => List.lookup "%r" E = some (.ref "Array" j)) s.heap s'.heap)) ∨
    (∃ d w s', yieldBlkO [enumX] [enumX, enumY, cmpVar] (sliceBlkM (table ms (k + 2)) { mode := c.mode, fuel := c.fuel, blk := some Y })
        [ys[i]] s = (.error (.brkOut d w), s') ∧ d < Fl ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E, frames := s'.frames.tail }) ∨
    (∃ cl m rv s', yieldBlkO [enumX] [enumX, enumY, cmpVar] (sliceBlkM (table ms (k + 2))
        { mode := c.mode, fuel := c.fuel, blk := some Y }) [ys[i]] s = (.error (.exc cl m rv), s') ∧
        ∀ E : Env, Q (.exc cl m rv) { s' with env := E, frames := s'.frames.tail }) := by
  rw [yieldBlkO_cons hF, show bindParams E [enumX] (yieldArgs [enumX] [ys[i]] s.heap) = E.set "%x" ys[i] by
    simp [bindParams, yieldArgs_one, enumX]]
  rcases slice_blk_runEQH (sv := .ref "Enumerator" a) (ms := ms) (k := k) (c := c) (Q := Q) (Fl := Fl) hn hWin hWq hJe hJh
      i hi s hs hu hfresh E F hF hY with ⟨v', s', h1, h2, h3, h4⟩ | ⟨d, w, s', h1, h2, h3⟩ | ⟨cl, m, rv, s', h1, h2⟩
  · left
    refine ⟨v', { s' with env := s.env, frames := restoreVars E [enumX, enumY, cmpVar] s'.env :: s'.frames },
      by rw [h1]; rfl, rfl, h2, h3, fun hlt => ⟨fun E' F' hF' => ?_, (h4 hlt).2⟩⟩
    simp only [List.cons.injEq] at hF'
    obtain ⟨rfl, -⟩ := hF'
    exact (h4 hlt).1
  · right; left
    exact ⟨d, w, { s' with env := s.env, frames := restoreVars E [enumX, enumY, cmpVar] s'.env :: s'.frames },
      by rw [h1]; rfl, h2, fun E' => h3 E'⟩
  · right; right
    exact ⟨cl, m, rv, { s' with env := s.env, frames := restoreVars E [enumX, enumY, cmpVar] s'.env :: s'.frames },
      by rw [h1]; rfl, fun E' => h2 E'⟩

/-- **値をためた区切り**: `j` 番目の区切りは番地 `L0` 以上の配列で、要素の数は `min n (N - j * n)`、`t` 番目の値は、ある `L0` 以上の
`M` について `Rin (j * n + t) M`（中の Enumerator が `j * n + t` 回目に渡した値。`M` はその回の始まりのヒープの長さ）。 -/
def heldSliceR (Rin : Nat → Nat → Heap → Value → Prop) (N n L0 : Nat) : Nat → Heap → Value → Prop :=
  fun j H v => ∃ q ps, v = .ref "Array" q ∧ L0 ≤ q ∧ arrGet H q = some ps ∧ ps.length = min n (N - j * n) ∧
    ∀ t (ht : t < ps.length), ∃ M, L0 ≤ M ∧ Rin (j * n + t) M H ps[t]

/-- **Enumerator の `each_slice(n) { ... }`（中の値がその回ごとに新しい配列の形）**: 番地 `a` の Enumerator の `%each_pack` が、`i` 回目に
その回の始まりより後ろの値（`Rin i M`。`M` はその回の始まりのヒープの長さ）を `N` 個渡す（`ChunkStopsETXM`。中の約束では、
呼び出しより後ろの番地も書き換えてよい）なら、`a` の `each_slice(n)`（`0 < n < 2^62`）は、`N` 個の値を `n` 個ずつに区切った、呼び出しより
後ろの新しい配列を順に渡す（`heldSliceR`）。`Rin i M H v` は、ヒープの `M` より前の番地だけの書き換えで崩れないこと（`hstab`）。
中の Enumerator が回しているあいだだけ書き換える番地 `T` は、呼び出しより前の番地。利用者のブロックが書き換えてよい番地 `W` には
呼び出しより後ろの番地も入れてよい（渡した区切りの配列とその中の値の配列を書き換えてよい）。区切りを渡すのは、それまでにためた値が
みなその区切りに入ったときだけで、次の区切りの値はブロックのあとで作るので、ブロックの書き換えは前にためた値に届かない。 -/
theorem enumr_each_slice_stopsETXM {B X : Prop} {W T : Nat → Prop} {Rin : Nat → Nat → Heap → Value → Prop}
    {ms : Methods} {k a n N : Nat} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Enumerator#each_slice&") (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hTt : ∀ j, T j → j < h.length)
    (hstab : ∀ i M H H' v (Xw : Nat → Prop), Rin i M H v → HeapUpd Xw H H' → (∀ p, p < H.length → Xw p → p < M) →
      Rin i M H' v)
    (hin : ChunkStopsETXM B X (fun j => W j ∨ h.length ≤ j) T
      (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun s => h.length ≤ s.heap.length) h N Rin) :
    ChunkStopsETX B X W T (fun y s => table ms (k + 3) (blockName "Enumerator#each_slice") [.ref "Enumerator" a, .int n]
      { c with blk := some y } s) (fun _ => True) h (sliceLen N n) (heldSliceR Rin N n h.length) := by
  intro Y st J Q _ hst hJe hJT hQT hJ0 hY
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : enumrEachSliceBody.hasProcRet = false := by decide
  have hlt : ¬ ((4611686018427387904 : Int) ≤ (n : Int)) := by omega
  have hn0 : n ≠ 0 := by omega
  dsimp only
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrEachSlice]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod]
  simp [enumrEachSliceBody, enumSizeArgE, enumrNewE, denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, arrLit, allocO,
    enumPushE, Methods.find?, Expr.hasProcRet, Expr.hasProcRetList, cmpA, isAVH, isAV, Value.className, classAncestors, objectTail,
    reservedClassNames, evalBinOp_le, evalBinOp_ge, hlt, hn0,
    withHomeO, selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, Env.lookup, catchRetO, enumR, outOfModelE, bindO]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  let q0 := st.heap.length
  let E1 : Env := [("%r", .ref "Array" q0), ("%block", .bool true), ("self", .ref "Enumerator" a), ("%a", .int n)]
  let Bk := yieldBlkO [enumX] [enumX, enumY, cmpVar] (sliceBlkM (table ms (k + 2)) { mode := c.mode, fuel := c.fuel, blk := some Y })
  let W' : Nat → Prop := fun j => W j ∨ h.length ≤ j
  let Wi : Nat → Prop := fun j => (W j ∨ T j) ∨ h.length ≤ j
  let Wq : Nat → Prop := fun j => h.length ≤ j
  let I : Nat → St → Prop := fun i s => ∃ zs : List Value, zs.length = i ∧
    SliceInvV J zs n (.ref "Enumerator" a) Wq i s ∧ HeapUpd Wi h s.heap ∧
    ∀ E F q, s.frames = E :: F → List.lookup "%r" E = some (.ref "Array" q) →
      ∀ t (ht : t < zs.length), i / n * n ≤ t → ∃ M, h.length ≤ M ∧ q < M ∧ Rin t M s.heap zs[t]
  let Q' : Error → St → Prop := fun e s =>
    (∃ d w, e = .brkOut d w ∧ d < st.frames.length ∧ ∀ E : Env, Q e { s with env := E, frames := s.frames.tail }) ∨
    (∃ cl m rv, e = .exc cl m rv ∧ ∀ E : Env, Q e { s with env := E, frames := s.frames.tail })
  have hqT : ∀ j, Wq j → ¬ T j := fun j hj hT => by have := hTt j hT; simp only [Wq] at hj; omega
  have hI0 : I 0 (St.mk E1 st.out (st.heap ++ [.arr []]) (E1 :: st.frames)) := by
    refine ⟨[], rfl, ⟨E1, st.frames, st.env, st.heap, [.arr []], q0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _,
      hst.1, ?_, Nat.zero_le _, by simpa using hJ0⟩, ((hst.mono fun _ h => .inl (.inl h)).trans (HeapUpd.append _ _ _)),
      fun _ _ _ _ _ t ht => absurd ht (Nat.not_lt_zero _)⟩
    rw [slicePart_zero]; simp [arrGet, q0]
  obtain ⟨r, s', hrun, hcase⟩ := hin Bk (St.mk E1 st.out (st.heap ++ [.arr []]) (E1 :: st.frames)) I Q'
    (by simp; have := hst.1; omega) ((hst.mono fun _ h => .inl h).trans (HeapUpd.append _ _ _))
    (fun _ _ _ hs => hs)
    (fun i s H ⟨zs, hzl, hsl, hu, htr⟩ hT => ⟨zs, hzl, by simpa using hsl.updT hJT hqT hT s.env,
      hu.trans (hT.mono fun _ h => .inl (.inr h)), fun E F q hF hr t ht hle =>
        (htr E F q hF hr t ht hle).imp fun M ⟨hM1, hM2, hM3⟩ =>
          ⟨hM1, hM2, hstab _ _ _ _ _ _ hM3 hT (fun p _ hp => by have := hTt p hp; omega)⟩⟩)
    (fun e s H hQ hT hl => by
      rcases hQ with ⟨d, w, rfl, hd, hQ⟩ | ⟨cl, m, rv, rfl, hQ⟩
      · exact .inl ⟨d, w, rfl, hd, fun E => by simpa using hQT _ _ H (hQ E) hT hl⟩
      · exact .inr ⟨cl, m, rv, rfl, fun E => by simpa using hQT _ _ H (hQ E) hT hl⟩)
    hI0
    (fun i hi s0 e H v ⟨zs, hzl, hsl, hu0, htr⟩ hT hu hR => by
      obtain ⟨E, F, q, hF, hr, hqlt, hqW⟩ : ∃ E F q, s0.frames = E :: F ∧ List.lookup "%r" E = some (.ref "Array" q) ∧
          q < s0.heap.length ∧ Wq q := by
        obtain ⟨E, F, _, _, _, q, hF, hr, -, -, -, -, -, -, -, -, hq2, hg, -⟩ := hsl
        exact ⟨E, F, q, hF, hr, arrGet_lt hg, hq2⟩
      let s : St := { s0 with env := e, heap := H }
      have hsl1 : SliceInvV J (zs ++ [v]) n (.ref "Enumerator" a) Wq i s := (hsl.updT hJT hqT hT e).snoc hzl v
      have hu1 : HeapUpd Wi h H := hu.mono fun j hj => by
        rcases hj with (hj | hj) | hj
        · exact .inl (.inl hj)
        · exact .inr hj
        · exact .inl (.inr hj)
      have htr1 : ∀ t (ht : t < (zs ++ [v]).length), i / n * n ≤ t →
          ∃ M, h.length ≤ M ∧ q < M ∧ Rin t M H (zs ++ [v])[t] := by
        intro t ht hle
        by_cases htl : t < zs.length
        · rw [List.getElem_append_left htl]
          obtain ⟨M, hM1, hM2, hM3⟩ := htr E F q hF hr t htl hle
          exact ⟨M, hM1, hM2, hstab _ _ _ _ _ _ hM3 hT (fun p _ hp => by have := hTt p hp; omega)⟩
        · have hte : t = zs.length := by simp at ht; omega
          subst hte
          rw [List.getElem_append_right (Nat.le_refl _)]
          simp only [Nat.sub_self, List.getElem_singleton]
          exact ⟨s0.heap.length, hu0.1, hqlt, hzl ▸ hR⟩
      have hil : i < (zs ++ [v]).length := by simp [hzl]
      have hyi : (zs ++ [v])[i] = v := by simp [hzl]
      have hiN : i + 1 ≤ N := hi
      let Qs : Error → St → Prop := fun e s2 => Q e s2 ∧
        (B → (∃ d w, e = .brkOut d w) → HeapUpd W' H s2.heap) ∧ (X → (∃ cl m rv, e = .exc cl m rv) → HeapUpd W' H s2.heap)
      have hrelW : ∀ s1 s3 : St, HeapUpd (fun j => List.lookup "%r" E = some (.ref "Array" j) ∨ H.length ≤ j) H s1.heap →
          HeapUpd W s1.heap s3.heap → HeapUpd W' H s3.heap := fun s1 s3 hrel hw =>
        (hrel.mono fun p hp => hp.elim (fun hx => .inr (by rw [hr] at hx; cases hx; exact hqW))
          (fun hx => .inr (Nat.le_trans hu1.1 hx))).trans (hw.mono fun _ h => .inl h)
      rcases slice_blk_stepEQH (W := fun j => W j ∨ T j) (Wu := W) (Wi := Wi) (Wq := Wq) (ms := ms) (k := k) (a := a) (c := c)
          (Y := Y) (J := J) (Q := Qs) (Fl := st.frames.length) hn (fun j hj => hj) (fun j hj => .inr hj) hJe
          (fun i s t hJ => hJT i s _ hJ (HeapUpd.append _ _ _)) i hil s E F hF hsl1 hu1 (fun j hj => Nat.le_trans hu1.1 hj)
          (by
            intro j hj s1 vv hJ hu' hEach hq hrel hfull hji
            have hjN : j < sliceLen N n := Nat.lt_of_lt_of_le hj (sliceLen_mono (by simp [hzl]; omega))
            have hR' : heldSliceR Rin N n h.length j s1.heap vv := by
              obtain ⟨q1, hv1, hg1⟩ := hEach
              obtain ⟨q2, hv2, hq2⟩ := hq
              rw [hv1] at hv2; cases hv2
              have hjn : j * n + n ≤ zs.length + 1 := by rw [hzl]; exact hfull
              refine ⟨q1, _, hv1, hq2, hg1, by simp [sliceAt, hzl]; omega, fun t ht => ?_⟩
              have ht' : t < n := by simp [sliceAt] at ht; omega
              have heq : (sliceAt (zs ++ [v]) n j)[t] = (zs ++ [v])[j * n + t]'(by simp [hzl]; omega) := by
                simp [sliceAt]
              rw [heq]
              obtain ⟨M, hM1, hM2, hM3⟩ := htr1 (j * n + t) (by simp [hzl]; omega) (by subst hji; omega)
              exact ⟨M, hM1, hstab _ _ _ _ _ _ hM3 hrel (fun p hp hx => hx.elim
                (fun hx => by rw [hr] at hx; cases hx; exact hM2) (fun hx => absurd hx (Nat.not_le.2 hp)))⟩
            rcases hY j hjN s1 vv hJ hu' hR' with ⟨v', s3, hY2, he3, hu3, hJ3⟩ | ⟨d, w, s3, hY2, hd, hB, hQ⟩ |
                ⟨cl, m, rv, s3, hY2, hX, hQ⟩
            · exact .inl ⟨v', s3, hY2, he3, hu3, hJ3⟩
            · exact .inr (.inl ⟨d, w, s3, hY2, hd, fun E => ⟨hQ E, fun hb _ => hrelW s1 s3 hrel (hB hb),
                (fun _ ⟨_, _, _, h⟩ => by cases h)⟩⟩)
            · exact .inr (.inr ⟨cl, m, rv, s3, hY2, fun E => ⟨hQ E, (fun _ ⟨_, _, h⟩ => by cases h),
                fun hx _ => hrelW s1 s3 hrel (hX hx)⟩⟩)) with
        ⟨v', s'', e1, he1, hu'', hsl'', hsame⟩ | ⟨d, w, s'', e1, hd, hQ⟩ | ⟨cl, m, rv, s'', e1, hQ⟩
      · rw [hyi] at e1
        refine .inl ⟨v', s'', e1, he1, hu''.mono fun j hj => ?_, zs ++ [v], by simp [hzl], hsl'', hu1.trans (hu''.mono fun j hj => ?_), ?_⟩
        · rcases hj with hj | hj | hj
          · exact .inl hj
          · rw [hr] at hj; cases hj; exact .inr hqW
          · exact .inr (Nat.le_trans hu1.1 hj)
        · rcases hj with hj | hj | hj
          · exact .inl (.inl hj)
          · rw [hr] at hj; cases hj; exact .inr hqW
          · exact .inr (Nat.le_trans hu1.1 hj)
        · intro E' F' q' hF' hr' t ht hle
          by_cases hfull : i % n + 1 = n
          · have h1 := Nat.div_add_mod i n
            rw [div_succ_eq hfull] at hle
            simp [hzl] at ht
            rw [Nat.succ_mul] at hle
            rw [Nat.mul_comm] at h1
            omega
          · have hlt' : i % n + 1 < n := by have := Nat.mod_lt i hn; omega
            have hqq : q' = q := by
              have := (hsame hlt').1 E' F' hF'
              rw [hr', hr] at this; cases this; rfl
            subst hqq
            rw [div_succ_lt hlt'] at hle
            obtain ⟨M, hM1, hM2, hM3⟩ := htr1 t ht hle
            exact ⟨M, hM1, hM2, hstab _ _ _ _ _ _ hM3 (hsame hlt').2 (fun p _ hx => by rw [hr] at hx; cases hx; exact hM2)⟩
      · rw [hyi] at e1
        exact .inr (.inl ⟨d, w, s'', e1, by simp; omega, fun hb => by simpa using (hQ s''.env).2.1 hb ⟨d, w, rfl⟩,
          fun E => .inl ⟨d, w, rfl, hd, fun E' => by simpa using (hQ E').1⟩⟩)
      · rw [hyi] at e1
        exact .inr (.inr ⟨cl, m, rv, s'', e1, fun hx => by simpa using (hQ s''.env).2.2 hx ⟨cl, m, rv, rfl⟩,
          fun E => .inr ⟨cl, m, rv, rfl, fun E' => by simpa using (hQ E').1⟩⟩))
  dsimp only at hrun
  rcases hcase with ⟨x, rfl, he', hu', hIn⟩ | ⟨e, rfl, ⟨d, w, rfl, hd, hQ⟩ | ⟨cl, m, rv, rfl, hQ⟩, hBr, hXr⟩
  · obtain ⟨zs, hzl, ⟨E, F, E2, H1, t, q, hF, hr, hm, hx, hy, hc, ha, hself, hH, hq1, hq2, hg, hil, hJ⟩, -, htr⟩ := hIn
    have hcb := callBlockO_ok (st := St.mk E1 st.out (st.heap ++ [.arr []]) st.frames) hrun hF
    erw [hcb]
    have hlen : (slicePart zs n N).length = N % n := by rw [← hzl]; exact slicePart_length (Nat.le_refl _)
    have hr0 : List.lookup "%r" E = some (.ref "Array" q) := hr
    have hJs : J (N / n) { env := E, out := s'.out, heap := s'.heap, frames := F } := by
      have := hJe _ _ E (hJT _ _ _ hJ (HeapUpd.append _ _ t)); rw [hH]; simpa using this
    have hUs : HeapUpd W h s'.heap := heapUpd_tail_iff.1 hu'
    simp [hr0, dispatch_array, arraySendO, hg, hlen, evalBinOp, liftE, intBinOp]
    by_cases hz : N % n = 0
    · have hJs' : J (sliceLen N n) { env := st.env, out := s'.out, heap := s'.heap, frames := F } := by
        rw [sliceLen_of_dvd hn hz]; simpa using hJe _ _ st.env hJs
      have hzz : ¬ (0 : Int) < (N : Int) % (n : Int) := by rw [← Int.natCast_emod]; omega
      simp [hzz, hself]
      exact ⟨_, _, ⟨rfl, rfl⟩, .inl ⟨⟨_, rfl⟩, rfl, hUs, hJs'⟩⟩
    · have hpos : 0 < N % n := Nat.pos_of_ne_zero hz
      have hlt : N / n < sliceLen N n := by rw [sliceLen_of_ndvd hn hz]; omega
      have hR : heldSliceR Rin N n h.length (N / n) s'.heap (.ref "Array" q) := by
        have hsl : slicePart zs n N = sliceAt zs n (N / n) := by rw [← hzl]; exact slicePart_end hn
        have hg' : arrGet s'.heap q = some (sliceAt zs n (N / n)) := by rw [hg, hsl]
        refine ⟨q, _, rfl, hq2, hg', by simp [sliceAt, hzl], fun t ht => ?_⟩
        have ht' : N / n * n + t < zs.length := by simp [sliceAt] at ht; omega
        have heq : (sliceAt zs n (N / n))[t] = zs[N / n * n + t] := by simp [sliceAt]
        rw [heq]
        obtain ⟨M, hM1, -, hM3⟩ := htr E F q hF hr _ ht' (by omega)
        exact ⟨M, hM1, hM3⟩
      have hyl : yieldM [Value.ref "Array" q] { mode := c.mode, fuel := c.fuel, blk := some Y }
          { env := E, out := s'.out, heap := s'.heap, frames := F } =
          Y [Value.ref "Array" q] { env := E, out := s'.out, heap := s'.heap, frames := F } :=
        yieldM_run rfl hm _
      have hzz : (0 : Int) < (N : Int) % (n : Int) := by rw [← Int.natCast_emod]; omega
      simp [hzz, denoteArgs_cons, denoteArgs_nil, denote, rubym, var, Env.lookup_of_lookup hr0, hyl]
      rcases hY (N / n) hlt _ _ hJs (hUs.mono fun _ h => .inl h) hR with ⟨v', s3, hY2, he3, hu3, hJ3⟩ | ⟨d, w, s3, hY2, hd, hB, hQ⟩ |
          ⟨cl, m, rv, s3, hY2, hX, hQ⟩
      · simp at he3
        simp [hY2, he3, hself]
        refine ⟨_, _, ⟨rfl, rfl⟩, .inl ⟨⟨_, rfl⟩, rfl, hUs.trans hu3, ?_⟩⟩
        rw [sliceLen_of_ndvd hn hz]; simpa using hJe _ _ st.env hJ3
      · simp [hY2]
        exact ⟨_, _, ⟨rfl, rfl⟩, .inr ⟨_, rfl, by simpa using hQ s3.env, fun hb _ _ _ => hUs.trans (hB hb),
          (fun _ _ _ _ h => by cases h)⟩⟩
      · simp [hY2]
        exact ⟨_, _, ⟨rfl, rfl⟩, .inr ⟨_, rfl, by simpa using hQ _, (fun _ _ _ h => by cases h),
          fun hx _ _ _ _ => hUs.trans (hX hx)⟩⟩
  · have hcb : callBlockO (table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
        { c with blk := some Bk }) (St.mk E1 st.out (st.heap ++ [.arr []]) st.frames) =
        (.error (.brkOut d w), popFrameSt (St.mk E1 st.out (st.heap ++ [.arr []]) st.frames) s') := by
      simp only [callBlockO]
      erw [hrun]
      simp [Nat.ne_of_lt hd]
    erw [hcb]
    exact ⟨_, _, rfl, .inr ⟨_, rfl, by simpa [popFrameSt] using hQ (s'.frames.headD E1),
      fun hb _ _ _ => by simpa [popFrameSt] using heapUpd_tail_iff.1 (hBr hb d w rfl), (fun _ _ _ _ h => by cases h)⟩⟩
  · have hcb := callBlockO_exc (st := St.mk E1 st.out (st.heap ++ [.arr []]) st.frames) hrun
    erw [hcb]
    exact ⟨_, _, rfl, .inr ⟨_, rfl, by simpa [popFrameSt] using hQ _, (fun _ _ _ h => by cases h),
      fun hx _ _ _ _ => by simpa [popFrameSt] using heapUpd_tail_iff.1 (hXr hx cl m rv rfl)⟩⟩

/-- **Enumerator を受け手にした `each_slice(n)` の Enumerator の `%each_pack`（回しているあいだだけ書き換える番地つき）**:
`enumr_slice_enumr_chunkStopsE` の `ChunkStopsETX` 版。 -/
theorem enumr_slice_enumr_chunkStopsETX {B X : Prop} {W T : Nat → Prop} {ms : Methods} {k a b n : Nat}
    {fs : List (String × Value)} {c : Ctx} {h : Heap} {N : Nat} {R : Nat → Heap → Value → Prop}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hbW : ¬ W b)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" a)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_slice") (harg : Env.lookup fs enumrArg = .int n)
    (hin : ChunkStopsETX B X W T (fun y s => table ms (k + 3) (blockName "Enumerator#each_slice") [.ref "Enumerator" a, .int n]
      { c with blk := some y } s) (fun _ => True) h N R) :
    ChunkStopsETX B X W T (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
      { c with blk := some y } s) (fun _ => True) h N R :=
  chunkStopsETX_layer (ls := [enumX, enumY]) (table ms (k + 3)) c
    (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v) hin
    (fun Y st _ hst => enumr_slice_pack_unfold hms0 (hst.fieldsGet hbW hf) hrecv hmeth harg) ⟨rfl, rfl, by simp [enumX, enumY]⟩

/-! ## `h.each_with_object(g).each_slice(n)` -/

/-- `hashEwoR es g M` は、ヒープの `M` より前の番地だけの書き換えで崩れない（渡す2つの配列は `M` 以上）。 -/
theorem hashEwoR_stab {es : List (Value × Value)} {g : Value} {M i : Nat} {H H' : Heap} {v : Value} {Xw : Nat → Prop}
    (hr : hashEwoR es g M i H v) (hu : HeapUpd Xw H H') (hX : ∀ p, p < H.length → Xw p → p < M) :
    hashEwoR es g M i H' v := by
  obtain ⟨p, q, kv, he, hv, hp, hq, hg1, hg2⟩ := hr
  have hp' : ¬ Xw p := fun hx => by have := hX p (arrGet_lt hg1) hx; omega
  have hq' : ¬ Xw q := fun hx => by have := hX q (arrGet_lt hg2) hx; omega
  exact ⟨p, q, kv, he, hv, hp, hq, hu.arrGet hp' hg1, hu.arrGet hq' hg2⟩

/-- **`h.each_with_object(g).each_slice(n)` の Enumerator の `%each_pack`**: 番地 `b` の Enumerator が番地 `ha` の Hash（組の列 `es`）の
`each_with_object(g)` を覚え、番地 `a` の Enumerator が `b` の `each_slice(n)`（`0 < n < 2^62`）を覚えていれば、`a` の `%each_pack` は、
`[組の配列, g]` を `n` 個ずつに区切った、呼び出しより後ろの新しい配列を順に渡す（`heldSliceR`。`j` 番目の区切りの `t` 番目の値は
`hashEwoR es g M (j * n + t)`）。回しているあいだだけ Hash の番地を書き換え、`break`・例外で抜けても戻す。利用者のブロックは、
Enumerator と Hash のほかの番地 `W` を書き換えてよい（呼び出しより後ろの番地を入れてもよい。渡した区切りの配列とその中の配列も書き換えてよい）。 -/
theorem hash_ewo_slice_chunkStopsETX {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a b ha n : Nat} {g : Value}
    {fs : List (String × Value)} {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Hash#each_with_object&")
    (hms2 : NoDef ms "Enumerator#each_slice&") (haW : ¬ W a) (hbW : ¬ W b) (hhW : ¬ W ha)
    (hO : EnumObj h b (.ref "Hash" ha) (.sym "each_with_object") g)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_slice") (harg : Env.lookup fs enumrArg = .int n)
    (hh : hashGet h ha = some (es, d, m)) (hfuel : es.length < c.fuel) (hn : 0 < n) (hn' : n < 2 ^ 62) :
    ChunkStopsETX B X W (· = ha) (fun y s => table ms (k + 6) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (sliceLen es.length n)
      (heldSliceR (fun i M H v => hashEwoR es g M i H v ∧ h.length ≤ M) es.length n h.length) := by
  have hbl : b < h.length := by obtain ⟨_, hfb, -⟩ := hO; exact fieldsGet_lt hfb
  have hal : ha < h.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  exact enumr_slice_enumr_chunkStopsETX (k := k + 2) hms0 haW hf hrecv hmeth harg
    (enumr_each_slice_stopsETXM (k := k + 2) hms2 hn hn' (fun j hj => hj ▸ hal)
      (fun _ _ _ _ _ _ ⟨hr, hM⟩ hu hX => ⟨hashEwoR_stab hr hu hX, hM⟩)
      (chunkStopsETXM_mono_R (fun _ _ _ _ hr => hr.1)
        (hash_ewo_pack_stopsETXIM (k := k) (L0 := h.length) hms0 hms1 (fun hx => hx.elim hbW (fun h => by omega))
          (fun hx => hx.elim hhW (fun h => by omega)) hO hh hfuel)))

/-- **区切りの `t` 番目の `[組の配列, g]`**: `hash_ewo_slice_chunkStopsETX` が渡す `j` 番目の区切り `v` は番地 `L` 以上の配列 `q` で、
その `t` 番目（`t` は区切りの長さより前）は番地 `L` 以上の配列 `p` の `[組の配列, g]`、組の配列 `qq` も番地 `L` 以上で、中身は `es` の
`j * n + t` 番目の組 `[k, v]`。 -/
theorem heldEwo_at {es : List (Value × Value)} {g : Value} {N n L j : Nat} {H : Heap} {v : Value}
    (hr : heldSliceR (fun i M H v => hashEwoR es g M i H v ∧ L ≤ M) N n L j H v) {t : Nat} (ht : t < min n (N - j * n)) :
    ∃ q ps p qq, v = .ref "Array" q ∧ L ≤ q ∧ arrGet H q = some ps ∧ arrIndex ps t = .ref "Array" p ∧ L ≤ p ∧ L ≤ qq ∧
      arrGet H p = some [.ref "Array" qq, g] ∧
      ∃ hjt : j * n + t < es.length, arrGet H qq = some [es[j * n + t].1, es[j * n + t].2] := by
  obtain ⟨q, ps, hv, hq, hg, hl, hp⟩ := hr
  have htl : t < ps.length := by rw [hl]; exact ht
  obtain ⟨M, -, ⟨p, qq, kv, he, hv', hpM, hqM, hg1, hg2⟩, hLM⟩ := hp t htl
  have hjt : j * n + t < es.length := (List.getElem?_eq_some_iff.1 he).1
  have hkv : kv = es[j * n + t] := by
    rw [List.getElem?_eq_getElem hjt] at he
    exact (Option.some.inj he).symm
  subst hkv
  exact ⟨q, ps, p, qq, hv, hq, hg, by rw [arrIndex_of_lt ps htl]; exact hv', by omega, by omega, hg1, hjt, hg2⟩

end SpinelSem
