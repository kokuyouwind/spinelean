import SpinelSem.EnumrRevNextLemmas

/-!
# `reverse_each` の Enumerator を包んだ Enumerator の `next`

docs/decisions/2026-12-07-enumerator-rev-chain-next.md。`n.times.reverse_each.each_slice(m)` のように、Enumerator の
`reverse_each` の Enumerator をさらに `each_slice` で包んだ Enumerator を `next` で回す。

`reverse_each` は、受け手の値を集めた配列 `%r` を呼び出しの時点のヒープの末尾（番地 `L`）に作り、利用者のブロックを呼ぶあいだも
読み続ける。外側の `each_slice` が渡すブロックは自分の作業用の配列（`reverse_each` を呼ぶ前と、ブロックを呼んだあとに作る配列）を
書き換えるので、「呼び出しより後ろの番地はどこでも書き換えてよい」という以前の約束（`PackStopsW` の `W` に `h.length ≤ j` を
含める形）では、`%r` が守られることを言えない。そこで、呼び出しの時点のヒープの長さ `L` を前提（`ChunkStopsW` の `P`）にとり、
書き換えてよい番地から `L` だけを除く形にした。

- `chunkStopsW_fwdH`・`chunkStopsW_layerH`: 受け渡しの段で、ヒープについての前提 `Ph` を中の呼び出しへ渡す（`chunkStopsW_fwd`・
  `chunkStopsW_layer` は `Ph` のない形）
- `enumr_rev_enumr_chunkStopsL`: `reverse_each` の Enumerator の `%each_pack`（長さ `L` ごとの形。`enumr_reverse_each_stopsL` を受け渡す）
- `restartable_enumr`: 受け手が Enumerator の Enumerator の `%restartable` は、受け手の `%restartable` を返す
- `times_rev_slice_next`・`times_rev_slice_next_end`: `n.times.reverse_each.each_slice(m)` の `next`
-/

namespace SpinelSem

/-! ## ヒープについての前提を渡す受け渡しの段 -/

/-- **受け渡しの段（ヒープについての前提を渡す形）**: `chunkStopsW_fwd` の、中の `%each_pack` が呼び出しの時点のヒープについての
前提 `Ph` をとる形。受け渡しの呼び出し（`callBlockO`）はヒープを変えずに中を呼ぶので、前提はそのまま渡る。 -/
theorem chunkStopsW_fwdH {W : Nat → Prop} {inner : Blk → St → Outcome Value} {Ph : Heap → Prop} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop}
    {ls : List String} (hrs : ∀ (E : Env) (v : Value), List.lookup "%x" E = none → (∀ z ∈ ls, List.lookup z E = none) →
      restoreVars E ls (E.set "%x" v) = E)
    (hin : ChunkStopsW W inner (fun s => Ph s.heap) h n R) (call : Callee) (c0 : Ctx) :
    ChunkStopsW W (fun Y s => callBlockO (inner (yieldBlkO [enumX] ls (denote call (.yield [.var enumX]) { c0 with blk := some Y }))) s)
      (fun s => Ph s.heap ∧ List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "%x" s.env = none ∧
        ∀ z ∈ ls, List.lookup z s.env = none) h n R := by
  intro Y st J Q ⟨hPh, hm, hx, hls⟩ hst hJe hJh hJ0 hY
  let E0 := st.env
  let J' : Nat → St → Prop := fun i s => ∃ F, s.frames = E0 :: F ∧ J i { s with frames := F }
  let Q' : Error → St → Prop := fun e s => ∃ d w, e = .brkOut d w ∧ d < st.frames.length ∧
    ∀ E : Env, Q e { s with env := E, frames := s.frames.tail }
  obtain ⟨r, s', hrun, hcase⟩ := hin
    (yieldBlkO [enumX] ls (denote call (.yield [.var enumX]) { c0 with blk := some Y }))
    { st with frames := E0 :: st.frames } J' Q' hPh hst
    (fun i s e ⟨F, hF, hJ⟩ => ⟨F, hF, hJe _ _ e hJ⟩)
    (fun i s t ⟨F, hF, hJ⟩ => ⟨F, hF, hJh _ _ t hJ⟩)
    ⟨st.frames, rfl, by simpa using hJ0⟩ (by
      intro i hi s v ⟨F, hF, hJs⟩ hext hR
      have hJ1 : J i { env := E0.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ hJs
      rcases hY i hi _ v hJ1 hext hR with ⟨v', s2, hY2, he2, ht2, hJ2⟩ | ⟨d, w, s2, hY2, hd, hQ⟩
      · left
        refine ⟨v', { s2 with env := s.env, frames := E0 :: s2.frames }, ?_, rfl, ht2, s2.frames, rfl, ?_⟩
        · exact fwdBlk_ok hrs hm hx hls hF hY2 (by simpa using he2)
        · simpa using hJe _ _ s.env hJ2
      · right
        exact ⟨d, w, _, fwdBlk_brk hm hF hY2, by simp; omega, fun E => ⟨d, w, rfl, hd, fun E' => by simpa using hQ E'⟩⟩)
  rcases hcase with ⟨v', rfl, he', hh', F, hF, hJn⟩ | ⟨e, rfl, d, w, rfl, hd, hQ⟩
  · exact ⟨_, _, callBlockO_ok hrun hF, .inl ⟨_, rfl, rfl, hh', by simpa using hJe _ _ E0 hJn⟩⟩
  · refine ⟨_, popFrameSt st s', ?_, .inr ⟨_, rfl, by simpa [popFrameSt] using hQ (s'.frames.headD st.env)⟩⟩
    simp only [callBlockO]
    erw [hrun]
    simp [Nat.ne_of_lt hd]

/-- **メソッドをはさむ受け渡しの段（ヒープについての前提を渡す形）**: `chunkStopsW_layer` の、中の約束がヒープについての前提 `Ph`
をとる形。 -/
theorem chunkStopsW_layerH {W : Nat → Prop} {run inner : Blk → St → Outcome Value} {Ph : Heap → Prop} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop} {ls : List String} {E0 : Env} (call : Callee) (c0 : Ctx)
    (hrs : ∀ (E : Env) (v : Value), List.lookup "%x" E = none → (∀ z ∈ ls, List.lookup z E = none) →
      restoreVars E ls (E.set "%x" v) = E)
    (hin : ChunkStopsW W inner (fun s => Ph s.heap) h n R)
    (hrun : ∀ Y st, Ph st.heap → HeapUpd W h st.heap →
      run Y st = blockCallEnd st.env (callBlockO (inner (fwdBlk call c0 ls Y)) { st with env := E0 }))
    (hE0 : List.lookup blockMarker E0 = some (.bool true) ∧ List.lookup "%x" E0 = none ∧ ∀ z ∈ ls, List.lookup z E0 = none) :
    ChunkStopsW W run (fun s => Ph s.heap) h n R := by
  intro Y st J Q hP hst hJe hJh hJ0 hY
  obtain ⟨r, s', hr, hcase⟩ := chunkStopsW_fwdH hrs hin call c0 Y { st with env := E0 } J
    (fun e s => (∃ d w, e = .brkOut d w) ∧ Q e s) ⟨hP, hE0⟩ hst hJe hJh (hJe _ _ _ hJ0)
    (fun i hi s v hJ hu hR => (hY i hi s v hJ hu hR).imp id
      (fun ⟨d, w, s', h1, h2, h3⟩ => ⟨d, w, s', h1, h2, fun E => ⟨⟨d, w, rfl⟩, h3 E⟩⟩))
  dsimp only at hr
  rw [hrun Y st hP hst, hr]
  rcases hcase with ⟨v', rfl, he', hh', hJn⟩ | ⟨e, rfl, ⟨d, w, rfl⟩, hQ⟩
  · exact ⟨_, _, rfl, .inl ⟨_, rfl, rfl, hh', hJe _ _ st.env hJn⟩⟩
  · exact ⟨_, _, rfl, .inr ⟨_, rfl, hQ⟩⟩

/-! ## `reverse_each` の Enumerator の `%each_pack`（呼び出しの時点のヒープの長さごと） -/

/-- **Enumerator を受け手にした `reverse_each` の Enumerator の `%each_pack`（長さ `L` ごとの形）**: `enumr_rev_enumr_packStopsW`
の、ヒープの長さが `L` の状態から呼び、ブロックが番地 `L`（`reverse_each` が集めた値の配列を作る番地）を書き換えない形。
値を渡すときのヒープは `L` より長い。 -/
theorem enumr_rev_enumr_chunkStopsL {W : Nat → Prop} {ms : Methods} {k a b L : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys : List Value}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Enumerator#reverse_each&") (hbW : ¬ W b) (hWL : ¬ W L)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" a)
    (hmeth : Env.lookup fs enumrMeth = .sym "reverse_each")
    (hfuel : ys.length < c.fuel) (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807)
    (hin : PackStopsW (fun j => W j ∨ h.length ≤ j)
      (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      h ys.length (seqR ys)) :
    ChunkStopsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b] { c with blk := some y } s)
      (fun s => s.heap.length = L) h ys.length (fun i H v => seqR ys.reverse i H v ∧ L < H.length) :=
  chunkStopsW_layerH (Ph := fun H => H.length = L) (ls := [enumX, enumY]) (table ms (k + 3)) c
    (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v) (enumr_reverse_each_stopsL hms1 hfuel hmode hWL hin)
    (fun Y st _ hst => enumr_rev_enumr_pack_unfold hms0 (hst.fieldsGet hbW hf) hrecv hmeth) ⟨rfl, rfl, by simp [enumX, enumY]⟩

/-! ## `%restartable` -/

/-- `%restartable` は、覚えた受け手が Enumerator なら、その Enumerator の `%restartable` を返す（受け手のそれが true で状態を
変えないなら、true を返し状態を変えない）。 -/
theorem restartable_enumr {ms : Methods} {k a b : Nat} {fs : List (String × Value)} {c : Ctx} {st : St}
    (hms : NoDef ms "Enumerator#%restartable") (hf : fieldsGet st.heap b = some fs)
    (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" a)
    (ha : ∀ (s : St), s.heap = st.heap →
      table ms k "Enumerator#%restartable" [.ref "Enumerator" a] c s = (.ok (.bool true), s)) :
    table ms (k + 1) "Enumerator#%restartable" [.ref "Enumerator" b] c st = (.ok (.bool true), st) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_restartable, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : enumrRestartableE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  have r1 : ("Enumerator" ∈ reservedClassNames) = True := by simp; decide
  have i1 : isAV (Value.ref "Enumerator" a) "Enumerator" = true := by rfl
  simp [enumrRestartableE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, List.lookup, isAM, isAVH, r1, i1,
    denoteArgs_nil]
  rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]
  simp only [methodKey, show ("Enumerator" ++ "#" ++ "%restartable") = "Enumerator#%restartable" from rfl]
  have hra := ha { env := [("self", Value.ref "Enumerator" b)], out := st.out, heap := st.heap, frames := st.frames } rfl
  erw [hra]
  simp [catchRetO]

/-! ## `n.times.reverse_each.each_slice(m)` の `next` -/

/-- 区切りの数は、要素の数を越えない。 -/
theorem sliceLen_le {n k : Nat} (hk : 0 < k) : sliceLen n k ≤ n := by
  unfold sliceLen
  have h1 : n ≤ n * k := Nat.le_mul_of_pos_right n hk
  have : (n + k - 1) / k < n + 1 := (Nat.div_lt_iff_lt_mul hk).2 (by rw [Nat.succ_mul]; omega)
  omega

/-- `n.times.reverse_each.each_slice(m)` の Enumerator（番地 `d`）の `%each_pack` と `%next_ok` は、`next`・`peek` の前提（深さ 4）を
満たす。値は `n - 1, n - 2, …, 0` を `m` 個ずつに分けた区切り。 -/
theorem times_rev_slice_src {ms : Methods} {a b d m : Nat} {N : Int} {fsa fsb : List (String × Value)} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#each_slice&") (hms2 : NoDef ms "Enumerator#%restartable")
    (hms3 : NoDef ms "Enumerator#reverse_each&")
    (hO : EnumObj h d (.ref "Enumerator" b) (.sym "each_slice") (.int m))
    (hfb : fieldsGet h b = some fsb) (hrb : Env.lookup fsb enumrRecv = .ref "Enumerator" a)
    (hmb : Env.lookup fsb enumrMeth = .sym "reverse_each")
    (hfa : fieldsGet h a = some fsa) (hra : Env.lookup fsa enumrRecv = .int N) (hma : Env.lookup fsa enumrMeth = .sym "times")
    (hm : 0 < m) (hm' : m < 2 ^ 62) (hfuel : N.toNat < c.fuel)
    (hmode : c.mode = .cruby ∨ N.toNat < 9223372036854775807) :
    PackSeqR ms c h d 4 (sliceLen N.toNat m) (eachSliceR (timesVals N).reverse m) ∧ NextOkNilD ms h d 4 := by
  obtain ⟨fs, hf, hrecv, hmeth, harg⟩ := hO
  have hal : a < h.length := fieldsGet_lt hfa
  have hbl : b < h.length := fieldsGet_lt hfb
  have hlen : (timesVals N).reverse.length = N.toNat := by simp [timesVals]
  refine ⟨?_, ?_⟩
  · rw [← hlen]
    refine packSeqR_of_stopsW (fun k => ?_)
    refine enumr_slice_enumr_packStopsL (W := fun _ => False) (k := k + 2) (hms _ (by decide)) hms1 (fun h => h) hf hrecv hmeth harg hm hm'
      (fun L => ?_)
    rw [List.length_reverse]
    refine enumr_rev_enumr_chunkStopsL (W := fun j => False ∨ (h.length ≤ j ∧ j ≠ L)) (k := k) (ys := timesVals N) (hms _ (by decide)) hms3 (fun h => h.elim id (fun h => by omega))
      (fun h => h.elim id (fun h => h.2 rfl)) hfb hrb hmb (by simpa [timesVals] using hfuel)
      (by simpa [timesVals] using hmode) ?_
    exact times_packStopsW hms (fun h => h.elim (fun h => h.elim id (fun h => by omega)) (by omega)) hfa hra hma
      (by simpa [timesVals] using hfuel)
  · have hb2 : NextOkNilD ms h b 2 :=
      chain_nextOkNil (.inr (.inr rfl)) hms hfb hrb hmb
        (nextOkNilD_mono (nextOkNilD_of (plain_nextOkNil hms hfa hra rfl rfl rfl rfl)) 1)
        (fun k c st hst => restartable_int (k := k + 1) hms2 (hst ▸ hfa) hra)
    exact chain_nextOkNil (.inl rfl) hms hf hrecv hmeth (nextOkNilD_mono hb2 1)
      (fun k c st hst => restartable_enumr (k := k + 3) hms2 (hst ▸ hfb) hrb
        (fun s hs => restartable_int (k := k + 2) hms2 (hs ▸ hst ▸ hfa) hra))

/-- **`n.times.reverse_each.each_slice(m)` の `next`**: 番地 `d` の Enumerator が、`n.times` の Enumerator（番地 `a`）の
`reverse_each` の Enumerator（番地 `b`）の `each_slice(m)` を覚え、次に返す位置が `i`（`peek` で覚えた値がない）で、`i` が区切りの数
より小さければ、`next` は `n - 1, n - 2, …, 0` の `i` 番目の区切りの新しい配列を返し、位置を `i + 1` に進める
（ほかの番地は、末尾に足すほかは変えない）。 -/
theorem times_rev_slice_next {ms : Methods} {k a b d m i : Nat} {N : Int} {fsa fsb : List (String × Value)} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#each_slice&") (hms2 : NoDef ms "Enumerator#%restartable")
    (hms3 : NoDef ms "Enumerator#reverse_each&")
    (hE : EnumSt st.heap d (.ref "Enumerator" b) (.sym "each_slice") (.int m) i none)
    (hfb : fieldsGet st.heap b = some fsb) (hrb : Env.lookup fsb enumrRecv = .ref "Enumerator" a)
    (hmb : Env.lookup fsb enumrMeth = .sym "reverse_each")
    (hfa : fieldsGet st.heap a = some fsa) (hra : Env.lookup fsa enumrRecv = .int N)
    (hma : Env.lookup fsa enumrMeth = .sym "times")
    (hm : 0 < m) (hm' : m < 2 ^ 62) (hil : i < sliceLen N.toNat m) (hfuel : N.toNat < c.fuel)
    (hmode : c.mode = .cruby ∨ N.toNat < 9223372036854775807) :
    ∃ q t st', table ms (k + 7) "Enumerator#next" [.ref "Enumerator" d] c st = (.ok (.ref "Array" q), st') ∧
      arrGet (st.heap ++ t) q = some (sliceAt (timesVals N).reverse m i) ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧
      EnumSt st'.heap d (.ref "Enumerator" b) (.sym "each_slice") (.int m) (i + 1) none ∧
      st'.heap.length = (st.heap ++ t).length ∧ ∀ p, p ≠ d → st'.heap[p]? = (st.heap ++ t)[p]? := by
  obtain ⟨hpack, hok⟩ := times_rev_slice_src hms hms1 hms2 hms3 hE.obj hfb hrb hmb hfa hra hma hm hm' hfuel hmode
  have hsl := sliceLen_le (n := N.toNat) hm
  obtain ⟨v, t, st', h1, ⟨q, rfl, hq⟩, rest⟩ := enum_next_r (k := k) hms hE hpack hok hil
    (hmode.imp id (fun h => by omega))
  exact ⟨q, t, st', h1, hq, rest⟩

/-- **最後まで回った `n.times.reverse_each.each_slice(m)` の `next`**: 位置 `i` が区切りの数以上なら、`next` は StopIteration を
起こし、終わった印を立てる。 -/
theorem times_rev_slice_next_end {ms : Methods} {k a b d m i : Nat} {N : Int} {fsa fsb : List (String × Value)} {c : Ctx}
    {st : St}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#each_slice&") (hms2 : NoDef ms "Enumerator#%restartable")
    (hms3 : NoDef ms "Enumerator#reverse_each&")
    (hE : EnumSt st.heap d (.ref "Enumerator" b) (.sym "each_slice") (.int m) i none)
    (hfb : fieldsGet st.heap b = some fsb) (hrb : Env.lookup fsb enumrRecv = .ref "Enumerator" a)
    (hmb : Env.lookup fsb enumrMeth = .sym "reverse_each")
    (hfa : fieldsGet st.heap a = some fsa) (hra : Env.lookup fsa enumrRecv = .int N)
    (hma : Env.lookup fsa enumrMeth = .sym "times")
    (hm : 0 < m) (hm' : m < 2 ^ 62) (hil : sliceLen N.toNat m ≤ i) (hfuel : N.toNat < c.fuel)
    (hmode : c.mode = .cruby ∨ N.toNat < 9223372036854775807) :
    ∃ t res st', table ms (k + 7) "Enumerator#next" [.ref "Enumerator" d] c st =
        (.error (.exc "StopIteration" "iteration reached an end" res), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧
      EnumDone st'.heap d (.ref "Enumerator" b) (.sym "each_slice") (.int m) ∧ enumResultOf st'.heap d = res ∧
      st'.heap.length = (st.heap ++ t).length ∧ ∀ p, p ≠ d → st'.heap[p]? = (st.heap ++ t)[p]? := by
  obtain ⟨hpack, hok⟩ := times_rev_slice_src hms hms1 hms2 hms3 hE.obj hfb hrb hmb hfa hra hma hm hm' hfuel hmode
  have hsl := sliceLen_le (n := N.toNat) hm
  exact enum_next_end_r (k := k) hms hE hpack hok hil (hmode.imp id (fun h => by omega))

end SpinelSem
