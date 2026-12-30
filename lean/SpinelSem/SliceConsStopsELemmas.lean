import SpinelSem.EnumrConsNextLemmas
import SpinelSem.EnumrRevSrcLemmas

/-!
# Enumerator の `each_slice`・`each_cons` を例外で抜けてよい形に広げる

docs/decisions/2026-12-07-slice-cons-raise.md。これまでの Enumerator の `each_slice(n) { ... }`・`each_cons(n) { ... }` の約束
（`enumr_each_slice_stopsG`・`enumr_each_cons_stopsG`）は、利用者のブロックが `break` だけで抜ける形（`PackStopsW`）だった。
`each_slice`・`each_cons` は利用者のブロックを中の `%each_pack` に渡すブロックの中から呼ぶので、利用者のブロックが例外で
抜けると、その例外は中の `%each_pack` を通って出てくる。そこで中の約束も `ChunkStopsE` で受け取る。

- `enumr_each_slice_stopsGE`・`enumr_each_cons_stopsGE`: 一般形の、例外で抜けてよい形（約束は `ChunkStopsE`）。
  渡す配列が呼び出しより後ろにあることも言う形が `enumr_each_slice_stopsGEF`・`enumr_each_cons_stopsGEF`
- `enumr_slice_enumr_chunkStopsE`・`enumr_cons_enumr_chunkStopsE`: それを Enumerator にした `%each_pack`
  （`with_index`・`each_with_index` の一般の仕様にそのまま渡せる）
- `revChainS_each_slice_stopsE`・`revChainS_each_cons_stopsE`: 一番内側（`n.times`・Range・配列の `each`）を `reverse_each` で
  `m` 段包んだ Enumerator（`m = 0` なら包まない）の `each_slice(n) { ... }`・`each_cons(n) { ... }`。ブロックが Enumerator より
  後ろで呼び出しより前の番地を書き換えてよい形が `revChainS_each_slice_stopsEW`・`revChainS_each_cons_stopsEW`
-/

namespace SpinelSem

/-! ## `each_slice` -/

/-- **Enumerator の `each_slice(n) { ... }` の一般形（例外で抜けてよい形・区切りの配列が新しいことつき）**: `enumr_each_slice_stopsGE` の、
渡す区切りの配列の番地が呼び出しの前のヒープ `h` より後ろにあることも言う形（区切りの配列は呼び出しのあとに作るので、もとからある
番地を書き換えるブロックでも崩れない）。 -/
theorem enumr_each_slice_stopsGEF {W : Nat → Prop} {Win : Nat → Nat → Prop} {Rin : Nat → Nat → Heap → Value → Prop}
    {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {ys : List Value}
    (hms : NoDef ms "Enumerator#each_slice&") (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hWin : ∀ L j, Win L j → W j ∨ h.length ≤ j) (hWW : ∀ L j, W j → Win L j)
    (hfirst : ∀ q, h.length ≤ q → Win (q + 1) q)
    (hfresh : ∀ L i H v j, h.length ≤ H.length → Rin L i H v → H.length ≤ j → Win L j)
    (hRin : ∀ L i H v, Rin L i H v → seqR ys i H v)
    (hin : ∀ L, ChunkStopsE (Win L)
      (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun s => s.heap.length = L) h ys.length (Rin L)) :
    ChunkStopsE W (fun y s => table ms (k + 3) (blockName "Enumerator#each_slice") [.ref "Enumerator" a, .int n]
      { c with blk := some y } s) (fun _ => True) h (sliceLen ys.length n)
      (fun i H v => eachSliceR ys n i H v ∧ ∃ q, v = .ref "Array" q ∧ h.length ≤ q) := by
  intro Y st J Q _ hst hJe hJh hJ0 hY
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : enumrEachSliceBody.hasProcRet = false := by decide
  have hlt : ¬ ((4611686018427387904 : Int) ≤ (n : Int)) := by omega
  have hn0 : n ≠ 0 := by omega
  dsimp only
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrEachSlice]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod]
  simp [enumrEachSliceBody, enumSizeArgE, numNotIntE, argErrE, enumrNewE, denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, arrLit, allocO,
    enumPushE, Methods.find?, Expr.hasProcRet, Expr.hasProcRetList, cmpA, isAVH, isAV, Value.className, classAncestors, objectTail,
    reservedClassNames, evalBinOp_le, evalBinOp_ge, hlt, hn0,
    withHomeO, selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, Env.lookup, catchRetO, enumR, outOfModelE, bindO]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  let q0 := st.heap.length
  let E1 : Env := [("%r", .ref "Array" q0), ("%mixed", .nil), ("%block", .bool true), ("self", .ref "Enumerator" a), ("%a", .int n)]
  let B := yieldBlkO [enumX] [enumX, enumY, cmpVar] (sliceBlkM (table ms (k + 2)) { mode := c.mode, fuel := c.fuel, blk := some Y })
  let Q' : Error → St → Prop := fun e s =>
    (∃ d w, e = .brkOut d w ∧ d < st.frames.length ∧ ∀ E : Env, Q e { s with env := E, frames := s.frames.tail }) ∨
    (∃ cl m rv, e = .exc cl m rv ∧ ∀ E : Env, Q e { s with env := E, frames := s.frames.tail })
  let L := q0 + 1
  have hJ'0 : SliceInv J ys n a (fun j => Win L j ∧ h.length ≤ j) 0 (St.mk E1 st.out (st.heap ++ [.arr []]) (E1 :: st.frames)) := by
    refine ⟨E1, st.frames, st.env, st.heap, [.arr []], q0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _,
      ⟨hfirst _ hst.1, hst.1⟩, ?_, Nat.zero_le _, by simpa using hJ0⟩
    rw [slicePart_zero]; simp [arrGet, q0]
  obtain ⟨r, s', hrun, hcase⟩ := hin L B (St.mk E1 st.out (st.heap ++ [.arr []]) (E1 :: st.frames)) (SliceInv J ys n a (fun j => Win L j ∧ h.length ≤ j)) Q'
    (by simp [L, q0]) ((hst.mono (hWW L)).trans (HeapUpd.append _ _ _)) (fun _ _ e hs => hs.env e) (fun _ _ t hs => hs.append t)
    hJ'0
    (fun i hi s v hs hu hR => by
      have hfr : ∀ j, s.heap.length ≤ j → Win L j ∧ h.length ≤ j :=
        fun j hj => ⟨hfresh L i s.heap v j hu.1 hR hj, by have := hu.1; omega⟩
      obtain ⟨_, hv⟩ := hRin L i s.heap v hR
      subst hv
      rcases slice_blk_stepEQ (Fl := st.frames.length) hn (hWin L) (hWW L) (fun _ h => h.1) hJe hJh
          (fun j hj s v hJ hu hR ⟨q, hq, hwq⟩ => hY j hj s v hJ hu ⟨hR, q, hq, hwq.2⟩) i hi s hs hu hfr with
        hok | ⟨d, w, s', h1, hd, hQ⟩ | ⟨cl, m, rv, s', h1, hQ⟩
      · exact .inl hok
      · exact .inr (.inl ⟨d, w, s', h1, by simp; omega, fun _ => .inl ⟨d, w, rfl, hd, hQ⟩⟩)
      · exact .inr (.inr ⟨cl, m, rv, s', h1, fun E => .inr ⟨cl, m, rv, rfl, fun E' => by simpa using hQ E'⟩⟩))
  dsimp only at hrun
  rcases hcase with ⟨x, rfl, he', hu', hJL⟩ | ⟨e, rfl, ⟨d, w, rfl, hd, hQ⟩ | ⟨cl, m, rv, rfl, hQ⟩⟩
  · obtain ⟨E, F, E2, H1, t, q, hF, hr, hm, hx, hy, hc, ha, hself, hH, hq1, hq2, hg, hil, hJ⟩ := hJL
    have hcb := callBlockO_ok (st := St.mk E1 st.out (st.heap ++ [.arr []]) st.frames) hrun hF
    erw [hcb]
    have hlen : (slicePart ys n ys.length).length = ys.length % n := slicePart_length (Nat.le_refl _)
    have hr0 : List.lookup "%r" E = some (.ref "Array" q) := hr
    have hJs : J (ys.length / n) { env := E, out := s'.out, heap := s'.heap, frames := F } := by
      have := hJe _ _ E (hJh _ _ t hJ); rw [hH]; simpa using this
    have hUs : HeapUpd W h s'.heap := heapUpd_tail_iff.1 (hu'.mono (hWin L))
    simp [hr0, dispatch_array, arraySendO, hg, hlen, evalBinOp, liftE, intBinOp]
    by_cases hz : ys.length % n = 0
    · have hJs' : J (sliceLen ys.length n) { env := st.env, out := s'.out, heap := s'.heap, frames := F } := by
        rw [sliceLen_of_dvd hn hz]; simpa using hJe _ _ st.env hJs
      have hzz : ¬ (0 : Int) < (ys.length : Int) % (n : Int) := by rw [← Int.natCast_emod]; omega
      simp [hzz, hself]
      exact ⟨_, _, ⟨rfl, rfl⟩, .inl ⟨⟨_, rfl⟩, rfl, hUs, hJs'⟩⟩
    · have hpos : 0 < ys.length % n := Nat.pos_of_ne_zero hz
      have hlt : ys.length / n < sliceLen ys.length n := by rw [sliceLen_of_ndvd hn hz]; omega
      have hR : eachSliceR ys n (ys.length / n) s'.heap (.ref "Array" q) := ⟨q, rfl, by rw [hg, slicePart_end hn]⟩
      have hyl : yieldM [Value.ref "Array" q] { mode := c.mode, fuel := c.fuel, blk := some Y }
          { env := E, out := s'.out, heap := s'.heap, frames := F } =
          Y [Value.ref "Array" q] { env := E, out := s'.out, heap := s'.heap, frames := F } :=
        yieldM_run rfl hm _
      have hzz : (0 : Int) < (ys.length : Int) % (n : Int) := by rw [← Int.natCast_emod]; omega
      simp [hzz, denoteArgs_cons, denoteArgs_nil, denote, rubym, var, Env.lookup_of_lookup hr0, hyl]
      rcases hY (ys.length / n) hlt _ _ hJs hUs ⟨hR, q, rfl, hq2.2⟩ with ⟨v', s3, hY2, he3, hu3, hJ3⟩ | ⟨d, w, s3, hY2, hd, hQ⟩ |
          ⟨cl, m, rv, s3, hY2, hQ⟩
      · simp at he3
        simp [hY2, he3, hself]
        refine ⟨_, _, ⟨rfl, rfl⟩, .inl ⟨⟨_, rfl⟩, rfl, hUs.trans hu3, ?_⟩⟩
        rw [sliceLen_of_ndvd hn hz]; simpa using hJe _ _ st.env hJ3
      · simp [hY2]
        exact ⟨_, _, ⟨rfl, rfl⟩, .inr ⟨_, rfl, by simpa using hQ s3.env⟩⟩
      · simp [hY2]
        exact ⟨_, _, ⟨rfl, rfl⟩, .inr ⟨_, rfl, by simpa using hQ _⟩⟩
  · have hcb : callBlockO (table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
        { c with blk := some B }) (St.mk E1 st.out (st.heap ++ [.arr []]) st.frames) =
        (.error (.brkOut d w), popFrameSt (St.mk E1 st.out (st.heap ++ [.arr []]) st.frames) s') := by
      simp only [callBlockO]
      erw [hrun]
      simp [Nat.ne_of_lt hd]
    erw [hcb]
    exact ⟨_, _, rfl, .inr ⟨_, rfl, by simpa [popFrameSt] using hQ (s'.frames.headD E1)⟩⟩
  · have hcb := callBlockO_exc (st := St.mk E1 st.out (st.heap ++ [.arr []]) st.frames) hrun
    erw [hcb]
    exact ⟨_, _, rfl, .inr ⟨_, rfl, by simpa [popFrameSt] using hQ _⟩⟩

/-- **Enumerator の `each_slice(n) { ... }` の一般形（例外で抜けてよい形）**: `enumr_each_slice_stopsG` の、利用者のブロックが
成功して進むか、`break` か例外で抜けてよい形。利用者のブロックは中の `%each_pack` に渡すブロックの中から呼ぶので、中の約束も
例外で抜けてよい形（`ChunkStopsE`）で受け取る。`enumr_each_slice_stopsGEF` の系。 -/
theorem enumr_each_slice_stopsGE {W : Nat → Prop} {Win : Nat → Nat → Prop} {Rin : Nat → Nat → Heap → Value → Prop}
    {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {ys : List Value}
    (hms : NoDef ms "Enumerator#each_slice&") (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hWin : ∀ L j, Win L j → W j ∨ h.length ≤ j) (hWW : ∀ L j, W j → Win L j)
    (hfirst : ∀ q, h.length ≤ q → Win (q + 1) q)
    (hfresh : ∀ L i H v j, h.length ≤ H.length → Rin L i H v → H.length ≤ j → Win L j)
    (hRin : ∀ L i H v, Rin L i H v → seqR ys i H v)
    (hin : ∀ L, ChunkStopsE (Win L)
      (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun s => s.heap.length = L) h ys.length (Rin L)) :
    ChunkStopsE W (fun y s => table ms (k + 3) (blockName "Enumerator#each_slice") [.ref "Enumerator" a, .int n]
      { c with blk := some y } s) (fun _ => True) h (sliceLen ys.length n) (eachSliceR ys n) :=
  chunkStopsE_weakenR (fun _ _ _ h => h.1) (enumr_each_slice_stopsGEF hms hn hn' hWin hWW hfirst hfresh hRin hin)

/-- **Enumerator の `each_slice(n) { ... }`（中の `%each_pack` が呼び出しの時点のヒープの末尾を守る形・例外で抜けてよい形）**:
`enumr_each_slice_stopsL` の `ChunkStopsE` 版。中の `%each_pack` が `reverse_each` の Enumerator のときに使う。 -/
theorem enumr_each_slice_stopsLE {W : Nat → Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {ys : List Value}
    (hms : NoDef ms "Enumerator#each_slice&") (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hin : ∀ L, ChunkStopsE (fun j => W j ∨ (h.length ≤ j ∧ j ≠ L))
      (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun s => s.heap.length = L) h ys.length (fun i H v => seqR ys i H v ∧ L < H.length)) :
    ChunkStopsE W (fun y s => table ms (k + 3) (blockName "Enumerator#each_slice") [.ref "Enumerator" a, .int n]
      { c with blk := some y } s) (fun _ => True) h (sliceLen ys.length n) (eachSliceR ys n) :=
  enumr_each_slice_stopsGE hms hn hn' (fun _ _ h => h.imp id And.left) (fun _ _ h => .inl h)
    (fun _ hq => .inr ⟨hq, by omega⟩) (fun _ _ _ _ _ hH ⟨_, hL⟩ hj => .inr ⟨by omega, by omega⟩) (fun _ _ _ _ h => h.1) hin

/-- **Enumerator を受け手にした `each_slice(n)` の Enumerator の `%each_pack`（例外で抜けてよい形）**: 番地 `b` の Enumerator が
Enumerator（番地 `a`）の `each_slice(n)` を覚えていて、`a` の `each_slice(n) { ... }` が区切りを順に渡す（`ChunkStopsE`）なら、
`b` の `%each_pack` も同じ区切りを順に渡す。 -/
theorem enumr_slice_enumr_chunkStopsE {W : Nat → Prop} {ms : Methods} {k a b n : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {N : Nat} {R : Nat → Heap → Value → Prop}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hbW : ¬ W b)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" a)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_slice") (harg : Env.lookup fs enumrArg = .int n)
    (hin : ChunkStopsE W (fun y s => table ms (k + 3) (blockName "Enumerator#each_slice") [.ref "Enumerator" a, .int n]
      { c with blk := some y } s) (fun _ => True) h N R) :
    ChunkStopsE W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b] { c with blk := some y } s)
      (fun _ => True) h N R :=
  chunkStopsE_layer (ls := [enumX, enumY]) (table ms (k + 3)) c
    (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v) hin
    (fun Y st _ hst => enumr_slice_pack_unfold hms0 (hst.fieldsGet hbW hf) hrecv hmeth harg) ⟨rfl, rfl, by simp [enumX, enumY]⟩

/-- **`reverse_each` で `m` 段包んだ Enumerator の `each_slice(n) { ... }`（例外で抜けてよい形・ブロックが前の番地を書き換えてよい形）**:
`revChainS_each_slice_stopsE` の、ブロックが番地 `a`（Enumerator）より後ろで呼び出しより前の番地 `W` を書き換えてよい形。渡す区切りの
配列は呼び出しより後ろにある。`with_index(o).reverse_each` の中で使う（外の `reverse_each` が値を集める配列は、`each_slice` を呼ぶ
ときのヒープの中にある）。 -/
theorem revChainS_each_slice_stopsEW {W : Nat → Prop} {ms : Methods} {s : RevSrc} {ys : List Value} {c : Ctx} {h : Heap}
    {m a n k : Nat}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#each_slice&") (hms3 : NoDef ms "Enumerator#reverse_each&")
    (hc : RevChainS h s ys m a) (hW : ∀ j, W j → a < j ∧ j < h.length) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : ys.length < c.fuel) (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807) :
    ChunkStopsE W (fun y s => table ms (k + 2 * m + 3) (blockName "Enumerator#each_slice")
      [.ref "Enumerator" a, .int n] { c with blk := some y } s) (fun _ => True) h (sliceLen ys.length n)
      (fun i H v => eachSliceR (revIter m ys) n i H v ∧ ∃ q, v = .ref "Array" q ∧ h.length ≤ q) := by
  have hlen : (revIter m ys).length = ys.length := by simp
  have hal := hc.lt
  rw [← hlen]
  refine enumr_each_slice_stopsGEF (W := W) (Win := fun L j => W j ∨ (h.length ≤ j ∧ ∀ i, i < m → j ≠ L + i))
    (Rin := fun L i H v => seqR (revIter m ys) i H v ∧ (0 < m → L + m ≤ H.length)) (k := k + 2 * m) hms1 hn hn'
    (fun _ _ h => h.imp id And.left) (fun _ _ h => .inl h) (fun _ hq => .inr ⟨hq, fun _ _ => by omega⟩)
    (fun _ _ _ _ _ hH ⟨_, hL⟩ hj => .inr ⟨by omega, fun i hi => by have := hL (by omega); omega⟩) (fun _ _ _ _ h => h.1) ?_
  intro L y st J Q hP hst
  have hP' : st.heap.length = L := hP
  have hhL : h.length ≤ L := by have := hst.1; omega
  rw [hlen]
  refine revChainS_chunkStopsEMd hms hms3 hfuel hmode m a _ L k hc
    (fun j hj => hj.elim (fun hw => (hW j hw).1) (fun hj => by omega)) hhL
    (fun i hi hw => hw.elim (fun hw => by have := (hW _ hw).2; omega) (fun hw => hw.2 i hi rfl)) y st J Q hP hst

/-- **`reverse_each` で `m` 段包んだ Enumerator の `each_slice(n) { ... }`（例外で抜けてよい形）**: 番地 `a` の
Enumerator が一番内側の Enumerator（`n.times`・Range・配列の `each`）を `reverse_each` で `m` 段包んだものなら、`each_slice(n)`
（`0 < n < 2^62`）は `revIter m ys` を `n` 個ずつに区切った新しい配列を順にブロックに渡す。ブロックはヒープのもとからある番地を
書き換えず、成功して進むか、`break` か例外で抜けてよい。`each_slice` が作る配列は、値を受けるときのヒープの末尾より後ろに
できるので、それぞれの段が値を集める配列（番地 `L` から `L + m - 1`。`revChainS_chunkStopsEM`）とは重ならない。
`revChainS_each_slice_stopsEW` の系。 -/
theorem revChainS_each_slice_stopsE {ms : Methods} {s : RevSrc} {ys : List Value} {c : Ctx} {h : Heap} {m a n k : Nat}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#each_slice&") (hms3 : NoDef ms "Enumerator#reverse_each&")
    (hc : RevChainS h s ys m a) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : ys.length < c.fuel) (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807) :
    ChunkStopsE (fun _ => False) (fun y s => table ms (k + 2 * m + 3) (blockName "Enumerator#each_slice")
      [.ref "Enumerator" a, .int n] { c with blk := some y } s) (fun _ => True) h (sliceLen ys.length n)
      (eachSliceR (revIter m ys) n) :=
  chunkStopsE_weakenR (fun _ _ _ h => h.1)
    (revChainS_each_slice_stopsEW (k := k) hms hms1 hms3 hc (fun _ h => h.elim) hn hn' hfuel hmode)

/-! ## `each_cons` -/

/-- **Enumerator の `each_cons(n) { ... }` の一般形（例外で抜けてよい形・窓の配列が新しいことつき）**: `enumr_each_cons_stopsGE` の、
渡す窓の配列の番地が呼び出しの前のヒープ `h` より後ろにあることも言う形。 -/
theorem enumr_each_cons_stopsGEF {W : Nat → Prop} {Win : Nat → Nat → Prop} {Rin : Nat → Nat → Heap → Value → Prop}
    {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {ys : List Value}
    (hms : NoDef ms "Enumerator#each_cons&") (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel)
    (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (hWin : ∀ L j, Win L j → W j ∨ h.length ≤ j) (hWW : ∀ L j, W j → Win L j)
    (hfirst : ∀ q, h.length ≤ q → Win (q + 1) q)
    (hfresh : ∀ L i H v j, h.length ≤ H.length → Rin L i H v → H.length ≤ j → Win L j)
    (hRin : ∀ L i H v, Rin L i H v → seqR ys i H v)
    (hin : ∀ L, ChunkStopsE (Win L)
      (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun s => s.heap.length = L) h ys.length (Rin L)) :
    ChunkStopsE W (fun y s => table ms (k + 3) (blockName "Enumerator#each_cons") [.ref "Enumerator" a, .int n]
      { c with blk := some y } s) (fun _ => True) h (ys.length + 1 - n)
      (fun i H v => eachConsR ys n i H v ∧ ∃ q, v = .ref "Array" q ∧ h.length ≤ q) := by
  intro Y st J Q _ hst hJe hJh hJ0 hY
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : enumrEachConsBody.hasProcRet = false := by decide
  have hpr2 : consBlkE.hasProcRet = false := by decide
  have hlt : ¬ ((4611686018427387904 : Int) ≤ (n : Int)) := by omega
  have hn0 : n ≠ 0 := by omega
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
  let B := yieldBlkO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) consBlkE
    { mode := c.mode, fuel := c.fuel, blk := some Y })
  let Q' : Error → St → Prop := fun e s =>
    (∃ d w, e = .brkOut d w ∧ d < st.frames.length ∧ ∀ E : Env, Q e { s with env := E, frames := s.frames.tail }) ∨
    (∃ cl m rv, e = .exc cl m rv ∧ ∀ E : Env, Q e { s with env := E, frames := s.frames.tail })
  let L := q0 + 1
  have hJ'0 : ConsInv J ys n a h (Win L) 0 (St.mk E1 st.out (st.heap ++ [.arr []]) (E1 :: st.frames)) := by
    refine ⟨E1, st.frames, st.env, st.heap, [.arr []], q0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => Nat.le_refl _,
      hst.1, hfirst _ hst.1, ?_, Nat.zero_le _, ?_⟩
    · rw [consPart_zero]; simp [arrGet, q0]
    · rw [show 0 + 1 - n = 0 by omega]; simpa using hJ0
  obtain ⟨r, s', hrun, hcase⟩ := hin L B (St.mk E1 st.out (st.heap ++ [.arr []]) (E1 :: st.frames)) (ConsInv J ys n a h (Win L)) Q'
    (by simp [L, q0]) ((hst.mono (hWW L)).trans (HeapUpd.append _ _ _)) (fun _ _ e hs => hs.env e) (fun _ _ t hs => hs.append t)
    hJ'0
    (fun i hi s v hs hu hR => by
      have hfr : ∀ j, s.heap.length ≤ j → Win L j := fun j hj => hfresh L i s.heap v j hu.1 hR hj
      obtain ⟨_, hv⟩ := hRin L i s.heap v hR
      subst hv
      rcases cons_blk_stepEF (Fl := st.frames.length) hn hn' hfuel hWt (hWin L) (hWW L) hJe hJh
          (fun j hj s v hJ hu hR hq => hY j hj s v hJ hu ⟨hR, hq⟩) i hi s hs hu hfr with
        hok | ⟨d, w, s', h1, hd, hQ⟩ | ⟨cl, m, rv, s', h1, hQ⟩
      · exact .inl hok
      · exact .inr (.inl ⟨d, w, s', h1, by simp; omega, fun _ => .inl ⟨d, w, rfl, hd, hQ⟩⟩)
      · exact .inr (.inr ⟨cl, m, rv, s', h1, fun E => .inr ⟨cl, m, rv, rfl, fun E' => by simpa using hQ E'⟩⟩))
  dsimp only at hrun
  rcases hcase with ⟨x, rfl, he', hu', hJL⟩ | ⟨e, rfl, ⟨d, w, rfl, hd, hQ⟩ | ⟨cl, m, rv, rfl, hQ⟩⟩
  · obtain ⟨E, F, E2, H1, t, q, hF, hr, hm, hx, hy, hc, ha, hself, hH, hq1, hq2, hWq, hg, hil, hJ⟩ := hJL
    have hcb := callBlockO_ok (st := St.mk E1 st.out (st.heap ++ [.arr []]) st.frames) hrun hF
    erw [hcb]
    simp [hself]
    refine ⟨_, _, ⟨rfl, rfl⟩, .inl ⟨⟨_, rfl⟩, rfl, heapUpd_tail_iff.1 (hu'.mono (hWin L)), ?_⟩⟩
    have := hJe _ _ st.env (hJh _ _ t hJ)
    rw [hH]; simpa using this
  · have hcb : callBlockO (table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
        { c with blk := some B }) (St.mk E1 st.out (st.heap ++ [.arr []]) st.frames) =
        (.error (.brkOut d w), popFrameSt (St.mk E1 st.out (st.heap ++ [.arr []]) st.frames) s') := by
      simp only [callBlockO]
      erw [hrun]
      simp [Nat.ne_of_lt hd]
    erw [hcb]
    exact ⟨_, _, rfl, .inr ⟨_, rfl, by simpa [popFrameSt] using hQ (s'.frames.headD E1)⟩⟩
  · have hcb := callBlockO_exc (st := St.mk E1 st.out (st.heap ++ [.arr []]) st.frames) hrun
    erw [hcb]
    exact ⟨_, _, rfl, .inr ⟨_, rfl, by simpa [popFrameSt] using hQ _⟩⟩

/-- **Enumerator の `each_cons(n) { ... }` の一般形（例外で抜けてよい形）**: `enumr_each_cons_stopsG` の、利用者のブロックが
成功して進むか、`break` か例外で抜けてよい形。中の約束も例外で抜けてよい形（`ChunkStopsE`）で受け取る。`enumr_each_cons_stopsGEF` の系。 -/
theorem enumr_each_cons_stopsGE {W : Nat → Prop} {Win : Nat → Nat → Prop} {Rin : Nat → Nat → Heap → Value → Prop}
    {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {ys : List Value}
    (hms : NoDef ms "Enumerator#each_cons&") (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel)
    (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (hWin : ∀ L j, Win L j → W j ∨ h.length ≤ j) (hWW : ∀ L j, W j → Win L j)
    (hfirst : ∀ q, h.length ≤ q → Win (q + 1) q)
    (hfresh : ∀ L i H v j, h.length ≤ H.length → Rin L i H v → H.length ≤ j → Win L j)
    (hRin : ∀ L i H v, Rin L i H v → seqR ys i H v)
    (hin : ∀ L, ChunkStopsE (Win L)
      (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun s => s.heap.length = L) h ys.length (Rin L)) :
    ChunkStopsE W (fun y s => table ms (k + 3) (blockName "Enumerator#each_cons") [.ref "Enumerator" a, .int n]
      { c with blk := some y } s) (fun _ => True) h (ys.length + 1 - n) (eachConsR ys n) :=
  chunkStopsE_weakenR (fun _ _ _ h => h.1) (enumr_each_cons_stopsGEF hms hn hn' hfuel hWt hWin hWW hfirst hfresh hRin hin)

/-- **Enumerator を受け手にした `each_cons(n)` の Enumerator の `%each_pack`（例外で抜けてよい形）**: 番地 `b` の Enumerator が
Enumerator（番地 `a`）の `each_cons(n)` を覚えていて、`a` の `each_cons(n) { ... }` が窓を順に渡す（`ChunkStopsE`）なら、
`b` の `%each_pack` も同じ窓を順に渡す。 -/
theorem enumr_cons_enumr_chunkStopsE {W : Nat → Prop} {ms : Methods} {k a b n : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {N : Nat} {R : Nat → Heap → Value → Prop}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hbW : ¬ W b)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" a)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hin : ChunkStopsE W (fun y s => table ms (k + 3) (blockName "Enumerator#each_cons") [.ref "Enumerator" a, .int n]
      { c with blk := some y } s) (fun _ => True) h N R) :
    ChunkStopsE W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b] { c with blk := some y } s)
      (fun _ => True) h N R :=
  chunkStopsE_layer (ls := [enumX, enumY]) (table ms (k + 3)) c
    (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v) hin
    (fun Y st _ hst => enumr_cons_pack_unfold hms0 (hst.fieldsGet hbW hf) hrecv hmeth harg) ⟨rfl, rfl, by simp [enumX, enumY]⟩

/-- **`reverse_each` で `m` 段包んだ Enumerator の `each_cons(n) { ... }`（例外で抜けてよい形・ブロックが前の番地を書き換えてよい形）**:
`revChainS_each_slice_stopsEW` の `each_cons` 版。渡す窓の配列は呼び出しより後ろにある。 -/
theorem revChainS_each_cons_stopsEW {W : Nat → Prop} {ms : Methods} {s : RevSrc} {ys : List Value} {c : Ctx} {h : Heap}
    {m a n k : Nat}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#each_cons&") (hms3 : NoDef ms "Enumerator#reverse_each&")
    (hc : RevChainS h s ys m a) (hW : ∀ j, W j → a < j ∧ j < h.length) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : ys.length < c.fuel) (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807) :
    ChunkStopsE W (fun y s => table ms (k + 2 * m + 3) (blockName "Enumerator#each_cons")
      [.ref "Enumerator" a, .int n] { c with blk := some y } s) (fun _ => True) h (ys.length + 1 - n)
      (fun i H v => eachConsR (revIter m ys) n i H v ∧ ∃ q, v = .ref "Array" q ∧ h.length ≤ q) := by
  have hlen : (revIter m ys).length = ys.length := by simp
  have hal := hc.lt
  rw [← hlen]
  refine enumr_each_cons_stopsGEF (W := W) (Win := fun L j => W j ∨ (h.length ≤ j ∧ ∀ i, i < m → j ≠ L + i))
    (Rin := fun L i H v => seqR (revIter m ys) i H v ∧ (0 < m → L + m ≤ H.length)) (k := k + 2 * m) hms1 hn hn'
    (by rw [hlen]; exact hfuel) (fun j hj hw => by have := (hW j hw).2; omega)
    (fun _ _ h => h.imp id And.left) (fun _ _ h => .inl h) (fun _ hq => .inr ⟨hq, fun _ _ => by omega⟩)
    (fun _ _ _ _ _ hH ⟨_, hL⟩ hj => .inr ⟨by omega, fun i hi => by have := hL (by omega); omega⟩) (fun _ _ _ _ h => h.1) ?_
  intro L y st J Q hP hst
  have hP' : st.heap.length = L := hP
  have hhL : h.length ≤ L := by have := hst.1; omega
  rw [hlen]
  refine revChainS_chunkStopsEMd hms hms3 hfuel hmode m a _ L k hc
    (fun j hj => hj.elim (fun hw => (hW j hw).1) (fun hj => by omega)) hhL
    (fun i hi hw => hw.elim (fun hw => by have := (hW _ hw).2; omega) (fun hw => hw.2 i hi rfl)) y st J Q hP hst

/-- **`reverse_each` で `m` 段包んだ Enumerator の `each_cons(n) { ... }`（例外で抜けてよい形）**:
`revChainS_each_slice_stopsE` の `each_cons` 版。`revIter m ys` の長さ `n` の窓を新しい配列にして順にブロックに渡す。
`revChainS_each_cons_stopsEW` の系。 -/
theorem revChainS_each_cons_stopsE {ms : Methods} {s : RevSrc} {ys : List Value} {c : Ctx} {h : Heap} {m a n k : Nat}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#each_cons&") (hms3 : NoDef ms "Enumerator#reverse_each&")
    (hc : RevChainS h s ys m a) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : ys.length < c.fuel) (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807) :
    ChunkStopsE (fun _ => False) (fun y s => table ms (k + 2 * m + 3) (blockName "Enumerator#each_cons")
      [.ref "Enumerator" a, .int n] { c with blk := some y } s) (fun _ => True) h (ys.length + 1 - n)
      (eachConsR (revIter m ys) n) :=
  chunkStopsE_weakenR (fun _ _ _ h => h.1)
    (revChainS_each_cons_stopsEW (k := k) hms hms1 hms3 hc (fun _ h => h.elim) hn hn' hfuel hmode)

end SpinelSem
