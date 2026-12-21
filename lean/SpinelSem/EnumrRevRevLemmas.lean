import SpinelSem.EnumrRevChainLemmas

/-!
# `reverse_each` の Enumerator を `reverse_each` で包んだ Enumerator の `next`

docs/decisions/2026-12-07-enumerator-rev-rev-next.md。`n.times.reverse_each.reverse_each` のように、Enumerator の
`reverse_each` の Enumerator をさらに `reverse_each` で包んだ Enumerator を `next` で回す。

外側の `reverse_each` は、呼び出しの時点のヒープの末尾（番地 `L`）に値を集める配列 `%r` を作り、中の `%each_pack` に `%r` に値を
足すブロックを渡す。中の `reverse_each` は、自分の `%r` を番地 `L + 1` に作る。外側のブロックは番地 `L` を書き換え、中の `%r` は
書き換えないので、中の約束は「呼び出しより後ろの番地のうち `L + 1` だけを書き換えない」形（`enumr_rev_enumr_chunkStopsL`）で受け取る。

- `enumr_reverse_each_stopsWL`: Enumerator の `reverse_each { ... }` の、中の `%each_pack` の約束を呼び出しの時点のヒープの長さ
  ごとに受け取る形（`enumr_each_slice_stopsL` と同じ前提の形）
- `enumr_rev_enumr_packStopsWL`: その Enumerator の `%each_pack`
- `times_rev_rev_next`・`times_rev_rev_next_end`: `n.times.reverse_each.reverse_each` の `next`
-/

namespace SpinelSem

/-- **Enumerator の `reverse_each { ... }`（中の `%each_pack` が呼び出しの時点のヒープの末尾を守る形）**:
中の `%each_pack` を、ヒープの長さが `L` の状態から呼ぶとき、中のブロックに番地 `L` を書き換えさせなければよい。
`reverse_each` の Enumerator を `reverse_each` で包むときに使う。 -/
theorem enumr_reverse_each_stopsWL {W : Nat → Prop} {ms : Methods} {k a : Nat} {c : Ctx} {h : Heap} {ys : List Value}
    (hms : NoDef ms "Enumerator#reverse_each&") (hfuel : ys.length < c.fuel)
    (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807)
    (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (hin : ∀ L, ChunkStopsW (fun j => W j ∨ (h.length ≤ j ∧ j ≠ L))
      (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun s => s.heap.length = L) h ys.length (fun i H v => seqR ys i H v ∧ L < H.length)) :
    PackStopsW W (fun y s => table ms (k + 3) (blockName "Enumerator#reverse_each") [.ref "Enumerator" a]
      { c with blk := some y } s) h ys.length (seqR ys.reverse) := by
  intro Y st J Q hst hJe hJh hJ0 hY
  exact enumr_reverse_each_stopsG (L := st.heap.length) hms hfuel hmode (hWt _ hst.1) (fun _ h => h.imp id And.left)
    (fun _ h => .inl h) (.inr ⟨hst.1, by omega⟩) (fun _ _ _ h => h.1) (hin _) Y st J Q rfl hst hJe hJh hJ0
    (fun i hi s v hJ hu hR => hY i hi s v hJ hu hR.1)

/-- **Enumerator を受け手にした `reverse_each` の Enumerator の `%each_pack`（中の約束を長さごとに受け取る形）**:
`enumr_rev_enumr_packStopsW` の、`a` の `%each_pack` の約束を `enumr_reverse_each_stopsWL` の形で受け取るもの。 -/
theorem enumr_rev_enumr_packStopsWL {W : Nat → Prop} {ms : Methods} {k a b : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys : List Value}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Enumerator#reverse_each&") (hbW : ¬ W b)
    (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" a)
    (hmeth : Env.lookup fs enumrMeth = .sym "reverse_each")
    (hfuel : ys.length < c.fuel) (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807)
    (hin : ∀ L, ChunkStopsW (fun j => W j ∨ (h.length ≤ j ∧ j ≠ L))
      (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun s => s.heap.length = L) h ys.length (fun i H v => seqR ys i H v ∧ L < H.length)) :
    PackStopsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b] { c with blk := some y } s)
      h ys.length (seqR ys.reverse) :=
  packStopsW_layer (ls := [enumX, enumY]) (table ms (k + 3)) c
    (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v) (enumr_reverse_each_stopsWL hms1 hfuel hmode hWt hin)
    (fun Y st hst => enumr_rev_enumr_pack_unfold hms0 (hst.fieldsGet hbW hf) hrecv hmeth) ⟨rfl, rfl, by simp [enumX, enumY]⟩

/-! ## `n.times.reverse_each.reverse_each` の `next` -/

/-- `n.times.reverse_each.reverse_each` の Enumerator（番地 `d`）の `%each_pack` と `%next_ok` は、`next`・`peek` の前提（深さ 4）を
満たす。値は `0, 1, …, n - 1`（後ろから2回並べ直した列）。 -/
theorem times_rev_rev_src {ms : Methods} {a b d : Nat} {N : Int} {fsa fsb : List (String × Value)} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hms2 : NoDef ms "Enumerator#%restartable") (hms3 : NoDef ms "Enumerator#reverse_each&")
    (hO : EnumObj h d (.ref "Enumerator" b) (.sym "reverse_each") .nil)
    (hfb : fieldsGet h b = some fsb) (hrb : Env.lookup fsb enumrRecv = .ref "Enumerator" a)
    (hmb : Env.lookup fsb enumrMeth = .sym "reverse_each")
    (hfa : fieldsGet h a = some fsa) (hra : Env.lookup fsa enumrRecv = .int N) (hma : Env.lookup fsa enumrMeth = .sym "times")
    (hfuel : N.toNat < c.fuel) (hmode : c.mode = .cruby ∨ N.toNat < 9223372036854775807) :
    PackSeqR ms c h d 4 N.toNat (seqR (timesVals N)) ∧ NextOkNilD ms h d 4 := by
  obtain ⟨fs, hf, hrecv, hmeth, -⟩ := hO
  have hal : a < h.length := fieldsGet_lt hfa
  have hbl : b < h.length := fieldsGet_lt hfb
  have hlen : (timesVals N).reverse.length = N.toNat := by simp [timesVals]
  refine ⟨?_, ?_⟩
  · rw [← hlen]
    refine packSeqR_of_stopsW (fun k => ?_)
    have := enumr_rev_enumr_packStopsWL (W := fun _ => False) (k := k + 2) (ys := (timesVals N).reverse) (hms _ (by decide))
      hms3 (fun h => h) (fun _ _ h => h) hf hrecv hmeth (by simpa [timesVals] using hfuel) (by simpa [timesVals] using hmode)
      (fun L => by
        rw [List.length_reverse]
        refine enumr_rev_enumr_chunkStopsL (W := fun j => False ∨ (h.length ≤ j ∧ j ≠ L)) (k := k) (ys := timesVals N)
          (hms _ (by decide)) hms3 (fun h => h.elim id (fun h => by omega)) (fun h => h.elim id (fun h => h.2 rfl)) hfb hrb hmb
          (by simpa [timesVals] using hfuel) (by simpa [timesVals] using hmode) ?_
        exact times_packStopsW hms (fun h => h.elim (fun h => h.elim id (fun h => by omega)) (by omega)) hfa hra hma
          (by simpa [timesVals] using hfuel))
    rwa [List.reverse_reverse] at this
  · have hb2 : NextOkNilD ms h b 2 :=
      chain_nextOkNil (.inr (.inr rfl)) hms hfb hrb hmb
        (nextOkNilD_mono (nextOkNilD_of (plain_nextOkNil hms hfa hra rfl rfl rfl rfl)) 1)
        (fun k c st hst => restartable_int (k := k + 1) hms2 (hst ▸ hfa) hra)
    exact chain_nextOkNil (.inr (.inr rfl)) hms hf hrecv hmeth (nextOkNilD_mono hb2 1)
      (fun k c st hst => restartable_enumr (k := k + 3) hms2 (hst ▸ hfb) hrb
        (fun s hs => restartable_int (k := k + 2) hms2 (hs ▸ hst ▸ hfa) hra))

/-- **`n.times.reverse_each.reverse_each` の `next`**: 番地 `d` の Enumerator が、`n.times` の Enumerator（番地 `a`）の
`reverse_each` の Enumerator（番地 `b`）の `reverse_each` を覚え、次に返す位置が `i`（`peek` で覚えた値がない）で、`i < n` なら、
`next` は `i` を返し、位置を `i + 1` に進める（ほかの番地は、末尾に足すほかは変えない）。 -/
theorem times_rev_rev_next {ms : Methods} {k a b d i : Nat} {N : Int} {fsa fsb : List (String × Value)} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hms2 : NoDef ms "Enumerator#%restartable") (hms3 : NoDef ms "Enumerator#reverse_each&")
    (hE : EnumSt st.heap d (.ref "Enumerator" b) (.sym "reverse_each") .nil i none)
    (hfb : fieldsGet st.heap b = some fsb) (hrb : Env.lookup fsb enumrRecv = .ref "Enumerator" a)
    (hmb : Env.lookup fsb enumrMeth = .sym "reverse_each")
    (hfa : fieldsGet st.heap a = some fsa) (hra : Env.lookup fsa enumrRecv = .int N)
    (hma : Env.lookup fsa enumrMeth = .sym "times")
    (hil : i < N.toNat) (hfuel : N.toNat < c.fuel) (hmode : c.mode = .cruby ∨ N.toNat < 9223372036854775807) :
    ∃ t st', table ms (k + 7) "Enumerator#next" [.ref "Enumerator" d] c st = (.ok (.int (i : Int)), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧
      EnumSt st'.heap d (.ref "Enumerator" b) (.sym "reverse_each") .nil (i + 1) none ∧
      st'.heap.length = (st.heap ++ t).length ∧ ∀ p, p ≠ d → st'.heap[p]? = (st.heap ++ t)[p]? := by
  obtain ⟨hpack, hok⟩ := times_rev_rev_src hms hms2 hms3 hE.obj hfb hrb hmb hfa hra hma hfuel hmode
  obtain ⟨v, t, st', h1, ⟨hi2, rfl⟩, rest⟩ := enum_next_r (k := k) hms hE hpack hok hil hmode
  refine ⟨t, st', ?_, rest⟩
  rw [h1]
  simp [timesVals]

/-- **最後まで回った `n.times.reverse_each.reverse_each` の `next`**: 位置 `i` が `n` 以上なら、`next` は StopIteration を起こし、
終わった印を立てる。 -/
theorem times_rev_rev_next_end {ms : Methods} {k a b d i : Nat} {N : Int} {fsa fsb : List (String × Value)} {c : Ctx}
    {st : St}
    (hms : EnumrFree ms) (hms2 : NoDef ms "Enumerator#%restartable") (hms3 : NoDef ms "Enumerator#reverse_each&")
    (hE : EnumSt st.heap d (.ref "Enumerator" b) (.sym "reverse_each") .nil i none)
    (hfb : fieldsGet st.heap b = some fsb) (hrb : Env.lookup fsb enumrRecv = .ref "Enumerator" a)
    (hmb : Env.lookup fsb enumrMeth = .sym "reverse_each")
    (hfa : fieldsGet st.heap a = some fsa) (hra : Env.lookup fsa enumrRecv = .int N)
    (hma : Env.lookup fsa enumrMeth = .sym "times")
    (hil : N.toNat ≤ i) (hfuel : N.toNat < c.fuel) (hmode : c.mode = .cruby ∨ N.toNat < 9223372036854775807) :
    ∃ t res st', table ms (k + 7) "Enumerator#next" [.ref "Enumerator" d] c st =
        (.error (.exc "StopIteration" "iteration reached an end" res), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧
      EnumDone st'.heap d (.ref "Enumerator" b) (.sym "reverse_each") .nil ∧ enumResultOf st'.heap d = res ∧
      st'.heap.length = (st.heap ++ t).length ∧ ∀ p, p ≠ d → st'.heap[p]? = (st.heap ++ t)[p]? := by
  obtain ⟨hpack, hok⟩ := times_rev_rev_src hms hms2 hms3 hE.obj hfb hrb hmb hfa hra hma hfuel hmode
  exact enum_next_end_r (k := k) hms hE hpack hok hil hmode

end SpinelSem
