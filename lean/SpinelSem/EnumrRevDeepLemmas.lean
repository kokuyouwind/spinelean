import SpinelSem.EnumrRevChainLemmas

/-!
# `reverse_each` を何段でも重ねた Enumerator の `next`

docs/decisions/2026-12-07-enumerator-rev-deep-next.md。`n.times.reverse_each.reverse_each.reverse_each` のように、
`n.times` の Enumerator を `reverse_each` で `m` 段包んだ Enumerator を `next` で回す。

`reverse_each` の段は、呼び出しの時点のヒープの末尾に値を集める配列 `%r` を作る。`m` 段重ねると、外から順に番地
`L, L + 1, …, L + m - 1` に `%r` ができる。外の段のブロックは自分の `%r` を書き換え、中の段にはそのブロックを渡すので、
`m` 段の `%each_pack` の約束は「書き換えてよい番地 `W` が `L` から `m` 個の番地を含まない」形で述べ、段数についての帰納法で示す
（1段ぶんは `enumr_reverse_each_stopsG`）。

- `RevChain`: 番地 `d` の Enumerator が `n.times` の Enumerator を `reverse_each` で `m` 段包んだもの
- `revChain_chunkStopsL`・`revChain_packSeqR`: その `%each_pack` は `revIter m (timesVals n)` を順にブロックに渡す
- `revChain_restartable`・`revChain_nextOkNil`: `%restartable` は true、`%next_ok` は nil
- `times_revN_next`・`times_revN_next_end`: `next` は `i` 番目に、`m` が偶数なら `i`、奇数なら `n - 1 - i` を返し、最後まで回ったら
  StopIteration
-/

namespace SpinelSem

/-- 列を `m` 回並べ直したもの。 -/
def revIter : Nat → List Value → List Value
  | 0, ys => ys
  | m + 1, ys => (revIter m ys).reverse

@[simp] theorem revIter_length (m : Nat) (ys : List Value) : (revIter m ys).length = ys.length := by
  induction m with
  | zero => rfl
  | succ m ih => simp [revIter, ih]

/-- `m` 回並べ直した列は、`m` が偶数なら元の列、奇数なら逆順。 -/
theorem revIter_eq (m : Nat) (ys : List Value) : revIter m ys = if m % 2 = 0 then ys else ys.reverse := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [revIter, ih]
    by_cases h : m % 2 = 0
    · have : ¬ (m + 1) % 2 = 0 := by omega
      simp [h, this]
    · have : (m + 1) % 2 = 0 := by omega
      simp [h, this]

/-- `n.times` を `m` 回並べ直した列の `i` 番目は、`m` が偶数なら `i`、奇数なら `n - 1 - i`。 -/
theorem revIter_times_get (m : Nat) (N : Int) (i : Nat) (hi : i < (revIter m (timesVals N)).length) :
    (revIter m (timesVals N))[i] =
      .int (if m % 2 = 0 then (i : Int) else ((N.toNat - 1 - i : Nat) : Int)) := by
  have hi' : i < N.toNat := by simpa using hi
  simp only [revIter_eq]
  by_cases h : m % 2 = 0 <;> simp [h, timesVals, List.getElem_reverse]

/-- **`reverse_each` を `m` 段重ねた Enumerator**: ヒープ `h` の番地 `d` の Enumerator は、`n.times` の Enumerator を `reverse_each` で
`m` 段包んだもの。中の Enumerator の番地は外のものより小さい。 -/
def RevChain (h : Heap) (N : Int) : Nat → Nat → Prop
  | 0, d => ∃ fs, fieldsGet h d = some fs ∧ Env.lookup fs enumrRecv = .int N ∧ Env.lookup fs enumrMeth = .sym "times"
  | m + 1, d => ∃ fs b, b < d ∧ fieldsGet h d = some fs ∧ Env.lookup fs enumrRecv = .ref "Enumerator" b ∧
      Env.lookup fs enumrMeth = .sym "reverse_each" ∧ RevChain h N m b

theorem RevChain.lt {h : Heap} {N : Int} {m d : Nat} (hc : RevChain h N m d) : d < h.length := by
  cases m with
  | zero => obtain ⟨fs, hf, -⟩ := hc; exact fieldsGet_lt hf
  | succ m => obtain ⟨fs, b, -, hf, -⟩ := hc; exact fieldsGet_lt hf

/-- 番地 `d` 以下を変えないヒープでも、`RevChain` は変わらない。 -/
theorem RevChain.of_get {h h' : Heap} {N : Int} {m d : Nat} (hc : RevChain h N m d)
    (hg : ∀ p, p ≤ d → h'[p]? = h[p]?) : RevChain h' N m d := by
  induction m generalizing d with
  | zero =>
    obtain ⟨fs, hf, hr, hm⟩ := hc
    refine ⟨fs, ?_, hr, hm⟩
    unfold fieldsGet at hf ⊢; rw [hg d (Nat.le_refl _)]; exact hf
  | succ m ih =>
    obtain ⟨fs, b, hbd, hf, hr, hm, hb⟩ := hc
    refine ⟨fs, b, hbd, ?_, hr, hm, ih hb (fun p hp => hg p (by omega))⟩
    unfold fieldsGet at hf ⊢; rw [hg d (Nat.le_refl _)]; exact hf

/-- 末尾に足したヒープでも、`RevChain` は変わらない。 -/
theorem RevChain.append {h : Heap} {N : Int} {m d : Nat} (hc : RevChain h N m d) (t : Heap) : RevChain (h ++ t) N m d :=
  hc.of_get (fun p hp => List.getElem?_append_left (by have := hc.lt; omega))

/-- 値の関係を弱めても `ChunkStopsW` は保たれる。 -/
theorem chunkStopsW_weakenR {W : Nat → Prop} {run : Blk → St → Outcome Value} {P : St → Prop} {h : Heap} {n : Nat}
    {R R' : Nat → Heap → Value → Prop} (hRR : ∀ i H v, R i H v → R' i H v) (hc : ChunkStopsW W run P h n R) :
    ChunkStopsW W run P h n R' :=
  fun y st J Q hP hst hJe hJh hJ0 hy => hc y st J Q hP hst hJe hJh hJ0 (fun i hi s v hJ hu hR => hy i hi s v hJ hu (hRR i _ v hR))

/-- **`reverse_each` を `m` 段重ねた Enumerator の `%each_pack`（呼び出しの時点のヒープの長さ `L` ごと）**: ブロックが書き換えてよい
番地 `W` が、呼び出しより後ろにあり、`L` から `m` 個の番地（それぞれの段が値を集める配列の番地）を含まなければ、
`revIter m (timesVals n)` を順にブロックに渡す。 -/
theorem revChain_chunkStopsL {ms : Methods} {N : Int} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hms3 : NoDef ms "Enumerator#reverse_each&")
    (hfuel : N.toNat < c.fuel) (hmode : c.mode = .cruby ∨ N.toNat < 9223372036854775807) (m : Nat) :
    ∀ (d : Nat) (W : Nat → Prop) (L k : Nat), RevChain h N m d → (∀ j, W j → h.length ≤ j) → h.length ≤ L →
      (∀ i, i < m → ¬ W (L + i)) →
      ChunkStopsW W (fun y s => table ms (k + 2 * m + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" d]
        { c with blk := some y } s) (fun s => s.heap.length = L) h N.toNat (seqR (revIter m (timesVals N))) := by
  induction m with
  | zero =>
    intro d W L k hc hWt _ _
    obtain ⟨fs, hf, hr, hm⟩ := hc
    have := times_packStopsW (W := W) (k := k) hms (fun hw => by have := hWt _ hw; have := fieldsGet_lt hf; omega)
      hf hr hm (by simpa using hfuel)
    simp only [timesVals_length] at this
    exact fun y st J Q _ => this y st J Q
  | succ m ih =>
    intro d W L k hc hWt hL hWL
    obtain ⟨fs, b, hbd, hf, hr, hm, hb⟩ := hc
    have hdl := fieldsGet_lt hf
    have hlen : (revIter m (timesVals N)).length = N.toNat := by simp
    have hin := ih b (fun j => W j ∨ j = L) (L + 1) k hb (fun j hj => hj.elim (hWt j) (fun h => by omega)) (by omega)
      (fun i hi hw => hw.elim (fun hw => hWL (i + 1) (by omega) (by rwa [show L + (i + 1) = L + 1 + i by omega]))
        (fun h => by omega))
    rw [← hlen] at hin
    have hrev := enumr_reverse_each_stopsG (W := W) (Win := fun j => W j ∨ j = L) (Rin := seqR (revIter m (timesVals N)))
      (k := k + 2 * m) (a := b) (L := L) (c := c) (h := h) hms3 (by rw [hlen]; exact hfuel)
      (by rw [hlen]; exact hmode) (by simpa using hWL 0 (by omega))
      (fun j hj => hj.elim .inl (fun h => .inr (h ▸ hL))) (fun _ h => .inl h) (.inr rfl) (fun _ _ _ h => h)
      (by simpa only [show k + 2 * m + 2 = k + 2 * m + 2 from rfl] using hin)
    rw [hlen] at hrev
    have hlay := chunkStopsW_layerH (Ph := fun H => H.length = L) (ls := [enumX, enumY]) (table ms (k + 2 * m + 3)) c
      (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v) hrev
      (run := fun y s => table ms (k + 2 * m + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" d]
        { c with blk := some y } s)
      (fun Y st _ hst => enumr_rev_enumr_pack_unfold (hms _ (by decide))
        (hst.fieldsGet (fun hw => by have := hWt _ hw; omega) hf) hr hm) ⟨rfl, rfl, by simp [enumX, enumY]⟩
    rw [show k + 2 * (m + 1) + 2 = k + 2 * m + 4 by omega]
    exact chunkStopsW_weakenR (fun _ _ _ h => h.1) hlay

/-- **`reverse_each` を `m` 段重ねた Enumerator の `%each_pack`**: `next`・`peek` の前提（深さ `2m`）の形。 -/
theorem revChain_packSeqR {ms : Methods} {N : Int} {c : Ctx} {h : Heap} {m d : Nat}
    (hms : EnumrFree ms) (hms3 : NoDef ms "Enumerator#reverse_each&") (hc : RevChain h N m d)
    (hfuel : N.toNat < c.fuel) (hmode : c.mode = .cruby ∨ N.toNat < 9223372036854775807) :
    PackSeqR ms c h d (2 * m) N.toNat (seqR (revIter m (timesVals N))) := by
  refine packSeqR_of_stopsW (fun k => ?_)
  intro y st J Q hst
  rw [show k + 2 * m + 2 = k + 2 * m + 2 from rfl]
  exact revChain_chunkStopsL hms hms3 hfuel hmode m d (fun _ => False) st.heap.length k hc (fun _ h => h.elim) hst.1
    (fun _ _ h => h) y st J Q rfl hst

/-- `reverse_each` を `m` 段重ねた Enumerator の `%restartable` は true を返し、状態を変えない。 -/
theorem revChain_restartable {ms : Methods} {N : Int} {h : Heap} (hms2 : NoDef ms "Enumerator#%restartable") (m : Nat) :
    ∀ d, RevChain h N m d → ∀ k c (st : St), st.heap = h →
      table ms (k + m + 1) "Enumerator#%restartable" [.ref "Enumerator" d] c st = (.ok (.bool true), st) := by
  induction m with
  | zero =>
    intro d ⟨fs, hf, hr, _⟩ k c st hst
    exact restartable_int hms2 (hst ▸ hf) hr
  | succ m ih =>
    intro d ⟨fs, b, _, hf, hr, _, hb⟩ k c st hst
    rw [show k + (m + 1) + 1 = (k + m + 1) + 1 by omega]
    exact restartable_enumr hms2 (hst ▸ hf) hr (fun s hs => ih b hb k c s (hs.trans hst))

/-- `reverse_each` を `m` 段重ねた Enumerator の `%next_ok` は nil を返し、状態を変えない（深さ `2m`）。 -/
theorem revChain_nextOkNil {ms : Methods} {N : Int} {h : Heap} (hms : EnumrFree ms)
    (hms2 : NoDef ms "Enumerator#%restartable") (m : Nat) :
    ∀ d, RevChain h N m d → NextOkNilD ms h d (2 * m) := by
  induction m with
  | zero =>
    intro d ⟨fs, hf, hr, _⟩
    exact nextOkNilD_of (plain_nextOkNil hms hf hr rfl rfl rfl rfl)
  | succ m ih =>
    intro d ⟨fs, b, _, hf, hr, hm, hb⟩
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
    exact chain_nextOkNil (.inr (.inr rfl)) hms hf hr hm (nextOkNilD_mono (ih b hb) 1)
      (fun k c st hst => by
        have := revChain_restartable hms2 m b hb (k + m + 1) c st hst
        rwa [show k + m + 1 + m + 1 = k + (2 * m + 1) + 1 by omega] at this)

/-- **`reverse_each` を `m + 1` 段重ねた Enumerator の `next`**: 番地 `d` の Enumerator が、`reverse_each` を `m` 段重ねた
Enumerator（番地 `b`）の `reverse_each` を覚え、次に返す位置が `i`（`peek` で覚えた値がない）で、`i < n` なら、`next` は
`m + 1` が偶数なら `i`、奇数なら `n - 1 - i` を返し、位置を `i + 1` に進める（ほかの番地は、末尾に足すほかは変えない）。 -/
theorem times_revN_next {ms : Methods} {k m b d i : Nat} {N : Int} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hms2 : NoDef ms "Enumerator#%restartable") (hms3 : NoDef ms "Enumerator#reverse_each&")
    (hE : EnumSt st.heap d (.ref "Enumerator" b) (.sym "reverse_each") .nil i none) (hbd : b < d)
    (hb : RevChain st.heap N m b)
    (hil : i < N.toNat) (hfuel : N.toNat < c.fuel) (hmode : c.mode = .cruby ∨ N.toNat < 9223372036854775807) :
    ∃ t st', table ms (k + 2 * m + 5) "Enumerator#next" [.ref "Enumerator" d] c st =
        (.ok (.int (if (m + 1) % 2 = 0 then (i : Int) else ((N.toNat - 1 - i : Nat) : Int))), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧
      EnumSt st'.heap d (.ref "Enumerator" b) (.sym "reverse_each") .nil (i + 1) none ∧
      st'.heap.length = (st.heap ++ t).length ∧ ∀ p, p ≠ d → st'.heap[p]? = (st.heap ++ t)[p]? := by
  obtain ⟨fs, hf, hr, hm, -⟩ := hE.obj
  have hc : RevChain st.heap N (m + 1) d := ⟨fs, b, hbd, hf, hr, hm, hb⟩
  obtain ⟨v, t, st', h1, ⟨hi2, rfl⟩, rest⟩ := enum_next_r (k := k) hms hE (revChain_packSeqR hms hms3 hc hfuel hmode)
    (revChain_nextOkNil hms hms2 _ d hc) hil hmode
  refine ⟨t, st', ?_, rest⟩
  rw [show k + 2 * m + 5 = k + 2 * (m + 1) + 3 by omega, h1, revIter_times_get]

/-- **最後まで回った、`reverse_each` を `m + 1` 段重ねた Enumerator の `next`**: 位置 `i` が `n` 以上なら、`next` は StopIteration を
起こし、終わった印を立てる。 -/
theorem times_revN_next_end {ms : Methods} {k m b d i : Nat} {N : Int} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hms2 : NoDef ms "Enumerator#%restartable") (hms3 : NoDef ms "Enumerator#reverse_each&")
    (hE : EnumSt st.heap d (.ref "Enumerator" b) (.sym "reverse_each") .nil i none) (hbd : b < d)
    (hb : RevChain st.heap N m b)
    (hil : N.toNat ≤ i) (hfuel : N.toNat < c.fuel) (hmode : c.mode = .cruby ∨ N.toNat < 9223372036854775807) :
    ∃ t res st', table ms (k + 2 * m + 5) "Enumerator#next" [.ref "Enumerator" d] c st =
        (.error (.exc "StopIteration" "iteration reached an end" res), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧
      EnumDone st'.heap d (.ref "Enumerator" b) (.sym "reverse_each") .nil ∧ enumResultOf st'.heap d = res ∧
      st'.heap.length = (st.heap ++ t).length ∧ ∀ p, p ≠ d → st'.heap[p]? = (st.heap ++ t)[p]? := by
  obtain ⟨fs, hf, hr, hm, -⟩ := hE.obj
  have hc : RevChain st.heap N (m + 1) d := ⟨fs, b, hbd, hf, hr, hm, hb⟩
  rw [show k + 2 * m + 5 = k + 2 * (m + 1) + 3 by omega]
  exact enum_next_end_r (k := k) hms hE (revChain_packSeqR hms hms3 hc hfuel hmode) (revChain_nextOkNil hms hms2 _ d hc)
    hil hmode

end SpinelSem
