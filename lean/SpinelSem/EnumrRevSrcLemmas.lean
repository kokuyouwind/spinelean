import SpinelSem.EnumrRevDeepLemmas

/-!
# 一番内側を配列・Range にした `reverse_each` の重ね

docs/decisions/2026-12-07-enumerator-rev-src.md。`(lo..hi).each.reverse_each.reverse_each` や `a.each.reverse_each.reverse_each` のように、
`n.times` のほか Range・配列の `each` の Enumerator を `reverse_each` で `m` 段包んだ Enumerator を回す（`EnumrRevDeepLemmas.lean` の
`RevChain` は一番内側が `n.times` の場合）。

- `RevSrc`・`RevSrc.Holds`: 一番内側の Enumerator（`n.times`・Range の `each`・配列の `each`）と、それが渡す値の列
- `RevChainS`: 番地 `d` の Enumerator が、一番内側の Enumerator を `reverse_each` で `m` 段包んだもの
- `revChainS_chunkStopsE`・`revChainS_chunkStopsL`・`revChainS_packSeqR`: その `%each_pack` は `revIter m ys` を順にブロックに渡す
  （`revChainS_chunkStopsE` はブロックが例外で抜けてよい形で、ほかの2つはその系）
- `revChainS_nextOkNil`・`revChainS_restartable`: `%next_ok` は nil。`%restartable` は一番内側が配列でなければ true
  （配列の `each` を `reverse_each` で包んだ Enumerator の `next` は意味論の対象外。回すあいだに配列が変わりうるため）
- `revS_next`・`revS_next_end`: 一番内側が配列でない場合の `next` は `i` 番目に `revIter (m + 1) ys` の `i` 番目を返し、最後まで
  回ったら StopIteration
-/

namespace SpinelSem

/-- `reverse_each` の重ねの一番内側の Enumerator の種類。 -/
inductive RevSrc where
  | times (n : Int)
  | range (lo up : Int) (x : Bool)
  | arr (b : Nat)

/-- ヒープ `h` の番地 `d` の Enumerator が一番内側の Enumerator `s` で、値の列 `ys` を渡す。配列は Enumerator より先にある。 -/
def RevSrc.Holds (h : Heap) : RevSrc → Nat → List Value → Prop
  | .times N, d, ys => ∃ fs, fieldsGet h d = some fs ∧ Env.lookup fs enumrRecv = .int N ∧
      Env.lookup fs enumrMeth = .sym "times" ∧ ys = timesVals N
  | .range lo up x, d, ys => ∃ fs, fieldsGet h d = some fs ∧ Env.lookup fs enumrRecv = .range lo up x ∧
      Env.lookup fs enumrMeth = .sym "each" ∧ ys = rangeVals lo up x
  | .arr b, d, ys => ∃ fs, b < d ∧ fieldsGet h d = some fs ∧ Env.lookup fs enumrRecv = .ref "Array" b ∧
      Env.lookup fs enumrMeth = .sym "each" ∧ arrGet h b = some ys

/-- 一番内側が配列でない（回し直しても同じ値の列になる）。 -/
def RevSrc.Fixed : RevSrc → Prop
  | .arr _ => False
  | _ => True

/-- **一番内側の Enumerator を `reverse_each` で `m` 段重ねた Enumerator**。中の Enumerator の番地は外のものより小さい。 -/
def RevChainS (h : Heap) (s : RevSrc) (ys : List Value) : Nat → Nat → Prop
  | 0, d => s.Holds h d ys
  | m + 1, d => ∃ fs b, b < d ∧ fieldsGet h d = some fs ∧ Env.lookup fs enumrRecv = .ref "Enumerator" b ∧
      Env.lookup fs enumrMeth = .sym "reverse_each" ∧ RevChainS h s ys m b

theorem RevChainS.lt {h : Heap} {s : RevSrc} {ys : List Value} {m d : Nat} (hc : RevChainS h s ys m d) : d < h.length := by
  cases m with
  | zero =>
    cases s with
    | times => obtain ⟨fs, hf, -⟩ := hc; exact fieldsGet_lt hf
    | range => obtain ⟨fs, hf, -⟩ := hc; exact fieldsGet_lt hf
    | arr => obtain ⟨fs, -, hf, -⟩ := hc; exact fieldsGet_lt hf
  | succ m => obtain ⟨fs, b, -, hf, -⟩ := hc; exact fieldsGet_lt hf

/-- 番地 `d` 以下を変えないヒープでも、`RevChainS` は変わらない。 -/
theorem RevChainS.of_get {h h' : Heap} {s : RevSrc} {ys : List Value} {m d : Nat} (hc : RevChainS h s ys m d)
    (hg : ∀ p, p ≤ d → h'[p]? = h[p]?) : RevChainS h' s ys m d := by
  have hfg : ∀ {p fs}, p ≤ d → fieldsGet h p = some fs → fieldsGet h' p = some fs := by
    intro p fs hp hf; unfold fieldsGet at hf ⊢; rw [hg p hp]; exact hf
  induction m generalizing d with
  | zero =>
    cases s with
    | times => obtain ⟨fs, hf, h1⟩ := hc; exact ⟨fs, hfg (Nat.le_refl _) hf, h1⟩
    | range => obtain ⟨fs, hf, h1⟩ := hc; exact ⟨fs, hfg (Nat.le_refl _) hf, h1⟩
    | arr b =>
      obtain ⟨fs, hbd, hf, hr, hm, ha⟩ := hc
      refine ⟨fs, hbd, hfg (Nat.le_refl _) hf, hr, hm, ?_⟩
      unfold arrGet at ha ⊢; rw [hg b (by omega)]; exact ha
  | succ m ih =>
    obtain ⟨fs, b, hbd, hf, hr, hm, hb⟩ := hc
    exact ⟨fs, b, hbd, hfg (Nat.le_refl _) hf, hr, hm, ih hb (fun p hp => hg p (by omega)) (fun hp hf => hfg (by omega) hf)⟩

/-- 末尾に足したヒープでも、`RevChainS` は変わらない。 -/
theorem RevChainS.append {h : Heap} {s : RevSrc} {ys : List Value} {m d : Nat} (hc : RevChainS h s ys m d) (t : Heap) :
    RevChainS (h ++ t) s ys m d :=
  hc.of_get (fun p hp => List.getElem?_append_left (by have := hc.lt; omega))

/-- `RevChain`（一番内側が `n.times`）は `RevChainS` の `.times` の場合。 -/
theorem RevChain.toS {h : Heap} {N : Int} {m d : Nat} (hc : RevChain h N m d) : RevChainS h (.times N) (timesVals N) m d := by
  induction m generalizing d with
  | zero => obtain ⟨fs, hf, hr, hm⟩ := hc; exact ⟨fs, hf, hr, hm, rfl⟩
  | succ m ih => obtain ⟨fs, b, hbd, hf, hr, hm, hb⟩ := hc; exact ⟨fs, b, hbd, hf, hr, hm, ih hb⟩

/-- **一番内側の Enumerator の `%each_pack`（例外で抜けてよい形・書き換えてよい番地を Enumerator の番地で区切る形）**: `ys` を順に
ブロックに渡し、ブロックは成功して進むか、`break` か例外で抜けてよい。ブロックは Enumerator の番地 `d` より後ろの番地を書き換えてよい
（呼び出しより前の番地でもよい。`revSrc_chunkStopsE` の一般化）。 -/
theorem revSrc_chunkStopsEd {ms : Methods} {s : RevSrc} {ys : List Value} {c : Ctx} {h : Heap} {d k : Nat} {W : Nat → Prop}
    (hms : EnumrFree ms) (hs : s.Holds h d ys) (hWt : ∀ j, W j → d < j) (hfuel : ys.length < c.fuel) :
    ChunkStopsE W (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" d]
      { c with blk := some y } s) (fun _ => True) h ys.length (seqR ys) := by
  have hdW : ¬ W d := fun hw => by have := hWt _ hw; omega
  cases s with
  | times N =>
    obtain ⟨fs, hf, hr, hm, rfl⟩ := hs
    exact times_chunkStopsE hms hdW hf hr hm hfuel
  | range lo up x =>
    obtain ⟨fs, hf, hr, hm, rfl⟩ := hs
    intro y st J Q _ hst hJe _ hJ0 hy
    simpa using range_enum_chunkStopsE (k := k) (.inl rfl) (hms _ (by decide)) (by simpa using hfuel) y st J Q
      ⟨fs, hst.fieldsGet hdW hf, hr, hm⟩ hst hJe hJ0 (fun i hi s v hJ hu hR =>
        (hy i (by simpa using hi) s v hJ hu hR).imp id (Or.imp (fun ⟨d, w, s', h1, _, h3⟩ => ⟨d, w, s', h1, h3⟩) id))
  | arr b =>
    obtain ⟨fs, hbd, hf, hr, hm, ha⟩ := hs
    intro y st J Q _ hst hJe _ hJ0 hy
    exact arr_enum_chunkStopsE (k := k) (.inl rfl) (hms _ (by decide))
      (fun hw => by have := hWt _ hw; omega) ha hfuel y st J Q
      ⟨fs, hst.fieldsGet hdW hf, hr, hm⟩ hst hJe hJ0 (fun i hi s v hJ hu hR =>
        (hy i hi s v hJ hu hR).imp id (Or.imp (fun ⟨d, w, s', h1, _, h3⟩ => ⟨d, w, s', h1, h3⟩) id))

/-- **一番内側の Enumerator の `%each_pack`（例外で抜けてよい形）**: `ys` を順にブロックに渡し、ブロックは成功して進むか、`break` か
例外で抜けてよい（ブロックは呼び出しより後ろの番地を書き換えてよい。`revSrc_chunkStopsEd` の系）。 -/
theorem revSrc_chunkStopsE {ms : Methods} {s : RevSrc} {ys : List Value} {c : Ctx} {h : Heap} {d k : Nat} {W : Nat → Prop}
    (hms : EnumrFree ms) (hs : s.Holds h d ys) (hWt : ∀ j, W j → h.length ≤ j) (hfuel : ys.length < c.fuel) :
    ChunkStopsE W (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" d]
      { c with blk := some y } s) (fun _ => True) h ys.length (seqR ys) :=
  revSrc_chunkStopsEd hms hs (fun j hj => Nat.lt_of_lt_of_le (RevChainS.lt (m := 0) hs) (hWt j hj)) hfuel

/-- 一番内側の Enumerator の `%each_pack` は `ys` を順にブロックに渡す（ブロックは呼び出しより後ろの番地を書き換えてよい。
`revSrc_chunkStopsE` の系）。 -/
theorem revSrc_packStopsW {ms : Methods} {s : RevSrc} {ys : List Value} {c : Ctx} {h : Heap} {d k : Nat} {W : Nat → Prop}
    (hms : EnumrFree ms) (hs : s.Holds h d ys) (hWt : ∀ j, W j → h.length ≤ j) (hfuel : ys.length < c.fuel) :
    PackStopsW W (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" d]
      { c with blk := some y } s) h ys.length (seqR ys) :=
  packStopsW_of_chunkStopsE (revSrc_chunkStopsE hms hs hWt hfuel)

/-- **一番内側の Enumerator を `reverse_each` で `m` 段重ねた Enumerator の `%each_pack`（例外で抜けてよい形・値を渡すときのヒープの
長さつき）**: ブロックが書き換えてよい番地 `W` が、Enumerator の番地 `d` より後ろにあり（呼び出しより前の番地でもよい）、呼び出しの時点のヒープの長さ `L` から `m` 個の番地
（それぞれの段が値を集める配列の番地）を含まなければ、`revIter m ys` を順にブロックに渡す。ブロックは成功して進むか、`break` か
例外で抜けてよい。`1 ≤ m` なら、値を渡すときのヒープの長さは `L + m` 以上（番地 `L` から `L + m - 1` に、外の段から順に、それぞれの
段が集めた値の配列がある）。`revChainS_chunkStopsEM` の一般化。 -/
theorem revChainS_chunkStopsEMd {ms : Methods} {s : RevSrc} {ys : List Value} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hms3 : NoDef ms "Enumerator#reverse_each&")
    (hfuel : ys.length < c.fuel) (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807) (m : Nat) :
    ∀ (d : Nat) (W : Nat → Prop) (L k : Nat), RevChainS h s ys m d → (∀ j, W j → d < j) → h.length ≤ L →
      (∀ i, i < m → ¬ W (L + i)) →
      ChunkStopsE W (fun y s => table ms (k + 2 * m + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" d]
        { c with blk := some y } s) (fun s => s.heap.length = L) h ys.length
        (fun i H v => seqR (revIter m ys) i H v ∧ (0 < m → L + m ≤ H.length)) := by
  induction m with
  | zero =>
    intro d W L k hc hWt _ _
    have := chunkStopsE_weakenR (R' := fun i H v => seqR (revIter 0 ys) i H v ∧ (0 < 0 → L + 0 ≤ H.length))
      (fun _ _ _ h => ⟨h, fun h => absurd h (Nat.lt_irrefl _)⟩) (revSrc_chunkStopsEd (k := k) hms hc hWt hfuel)
    exact fun y st J Q _ => this y st J Q trivial
  | succ m ih =>
    intro d W L k hc hWt hL hWL
    obtain ⟨fs, b, hbd, hf, hr, hm, hb⟩ := hc
    have hdl := fieldsGet_lt hf
    have hlen : (revIter m ys).length = ys.length := by simp
    have hin := ih b (fun j => W j ∨ j = L) (L + 1) k hb (fun j hj => hj.elim (fun hw => by have := hWt j hw; omega) (fun h => by have := hb.lt; omega)) (by omega)
      (fun i hi hw => hw.elim (fun hw => hWL (i + 1) (by omega) (by rwa [show L + (i + 1) = L + 1 + i by omega]))
        (fun h => by omega))
    rw [← hlen] at hin
    have hrev := enumr_reverse_each_stopsGEM (W := W) (Win := fun j => W j ∨ j = L)
      (Rin := fun i H v => seqR (revIter m ys) i H v ∧ (0 < m → L + 1 + m ≤ H.length))
      (M := if 0 < m then L + 1 + m else 0)
      (k := k + 2 * m) (a := b) (L := L) (c := c) (h := h) hms3 (by rw [hlen]; exact hfuel)
      (by rw [hlen]; exact hmode) (by simpa using hWL 0 (by omega))
      (fun j hj => hj.elim .inl (fun h => .inr (h ▸ hL))) (fun _ h => .inl h) (.inr rfl) (fun _ _ _ h => h.1)
      (fun _ _ _ hr => by
        by_cases hm0 : 0 < m
        · simp only [hm0, ite_true]; exact hr.2 hm0
        · simp [hm0])
      (chunkStopsW_of_chunkStopsE hin)
    rw [hlen] at hrev
    have hlay := chunkStopsE_layerH (P := fun s => s.heap.length = L) (Ph := fun H => H.length = L) (ls := [enumX, enumY])
      (table ms (k + 2 * m + 3)) c
      (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v) hrev (fun _ h => h)
      (run := fun y s => table ms (k + 2 * m + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" d]
        { c with blk := some y } s)
      (fun Y st _ hst => enumr_rev_enumr_pack_unfold (hms _ (by decide))
        (hst.fieldsGet (fun hw => by have := hWt _ hw; omega) hf) hr hm) ⟨rfl, rfl, by simp [enumX, enumY]⟩
    rw [show k + 2 * (m + 1) + 2 = k + 2 * m + 4 by omega]
    refine chunkStopsE_weakenR (fun _ _ _ h => ⟨h.1, fun _ => ?_⟩) hlay
    obtain ⟨-, h2, h3⟩ := h
    by_cases hm0 : 0 < m
    · simp only [hm0, ite_true] at h3; omega
    · omega

/-- **一番内側の Enumerator を `reverse_each` で `m` 段重ねた Enumerator の `%each_pack`（例外で抜けてよい形・値を渡すときのヒープの
長さつき）**: ブロックが書き換えてよい番地 `W` が、呼び出しより後ろにあり、呼び出しの時点のヒープの長さ `L` から `m` 個の番地
（それぞれの段が値を集める配列の番地）を含まなければ、`revIter m ys` を順にブロックに渡す（`revChainS_chunkStopsEMd` の系）。 -/
theorem revChainS_chunkStopsEM {ms : Methods} {s : RevSrc} {ys : List Value} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hms3 : NoDef ms "Enumerator#reverse_each&")
    (hfuel : ys.length < c.fuel) (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807) (m : Nat) :
    ∀ (d : Nat) (W : Nat → Prop) (L k : Nat), RevChainS h s ys m d → (∀ j, W j → h.length ≤ j) → h.length ≤ L →
      (∀ i, i < m → ¬ W (L + i)) →
      ChunkStopsE W (fun y s => table ms (k + 2 * m + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" d]
        { c with blk := some y } s) (fun s => s.heap.length = L) h ys.length
        (fun i H v => seqR (revIter m ys) i H v ∧ (0 < m → L + m ≤ H.length)) :=
  fun d W L k hc hWt hL hWL => revChainS_chunkStopsEMd hms hms3 hfuel hmode m d W L k hc
    (fun j hj => Nat.lt_of_lt_of_le hc.lt (hWt j hj)) hL hWL

/-- **一番内側の Enumerator を `reverse_each` で `m` 段重ねた Enumerator の `%each_pack`（例外で抜けてよい形・値を渡すときのヒープの
長さつき）**: `revChainS_chunkStopsEM` の、`1 ≤ m` なら値を渡すときのヒープが `L` より長いことだけを言う形。 -/
theorem revChainS_chunkStopsEL {ms : Methods} {s : RevSrc} {ys : List Value} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hms3 : NoDef ms "Enumerator#reverse_each&")
    (hfuel : ys.length < c.fuel) (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807) (m : Nat) :
    ∀ (d : Nat) (W : Nat → Prop) (L k : Nat), RevChainS h s ys m d → (∀ j, W j → h.length ≤ j) → h.length ≤ L →
      (∀ i, i < m → ¬ W (L + i)) →
      ChunkStopsE W (fun y s => table ms (k + 2 * m + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" d]
        { c with blk := some y } s) (fun s => s.heap.length = L) h ys.length
        (fun i H v => seqR (revIter m ys) i H v ∧ (0 < m → L < H.length)) :=
  fun d W L k hc hWt hL hWL => chunkStopsE_weakenR (fun _ _ _ h => ⟨h.1, fun hm => by have := h.2 hm; omega⟩)
    (revChainS_chunkStopsEM hms hms3 hfuel hmode m d W L k hc hWt hL hWL)

/-- **一番内側の Enumerator を `reverse_each` で `m` 段重ねた Enumerator の `%each_pack`（例外で抜けてよい形）**:
`revChainS_chunkStopsEL` の、値を渡すときのヒープの長さを言わない形。 -/
theorem revChainS_chunkStopsE {ms : Methods} {s : RevSrc} {ys : List Value} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hms3 : NoDef ms "Enumerator#reverse_each&")
    (hfuel : ys.length < c.fuel) (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807) (m : Nat) :
    ∀ (d : Nat) (W : Nat → Prop) (L k : Nat), RevChainS h s ys m d → (∀ j, W j → h.length ≤ j) → h.length ≤ L →
      (∀ i, i < m → ¬ W (L + i)) →
      ChunkStopsE W (fun y s => table ms (k + 2 * m + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" d]
        { c with blk := some y } s) (fun s => s.heap.length = L) h ys.length (seqR (revIter m ys)) :=
  fun d W L k hc hWt hL hWL =>
    chunkStopsE_weakenR (fun _ _ _ h => h.1) (revChainS_chunkStopsEL hms hms3 hfuel hmode m d W L k hc hWt hL hWL)

/-- **一番内側の Enumerator を `reverse_each` で `m` 段重ねた Enumerator の `%each_pack`（呼び出しの時点のヒープの長さ `L` ごと）**:
ブロックが書き換えてよい番地 `W` が、呼び出しより後ろにあり、`L` から `m` 個の番地（それぞれの段が値を集める配列の番地）を
含まなければ、`revIter m ys` を順にブロックに渡す（`revChain_chunkStopsL` の一般化。`revChainS_chunkStopsE` の系）。 -/
theorem revChainS_chunkStopsL {ms : Methods} {s : RevSrc} {ys : List Value} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hms3 : NoDef ms "Enumerator#reverse_each&")
    (hfuel : ys.length < c.fuel) (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807) (m : Nat) :
    ∀ (d : Nat) (W : Nat → Prop) (L k : Nat), RevChainS h s ys m d → (∀ j, W j → h.length ≤ j) → h.length ≤ L →
      (∀ i, i < m → ¬ W (L + i)) →
      ChunkStopsW W (fun y s => table ms (k + 2 * m + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" d]
        { c with blk := some y } s) (fun s => s.heap.length = L) h ys.length (seqR (revIter m ys)) :=
  fun d W L k hc hWt hL hWL => chunkStopsW_of_chunkStopsE (revChainS_chunkStopsE hms hms3 hfuel hmode m d W L k hc hWt hL hWL)

/-- **一番内側の Enumerator を `reverse_each` で `m` 段重ねた Enumerator の `%each_pack`**（ブロックが呼び出しより後ろの番地を
書き換えない形）: `next`・`peek` の前提（深さ `2m`）の形。 -/
theorem revChainS_packSeqR {ms : Methods} {s : RevSrc} {ys : List Value} {c : Ctx} {h : Heap} {m d : Nat}
    (hms : EnumrFree ms) (hms3 : NoDef ms "Enumerator#reverse_each&") (hc : RevChainS h s ys m d)
    (hfuel : ys.length < c.fuel) (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807) :
    PackSeqR ms c h d (2 * m) ys.length (seqR (revIter m ys)) := by
  refine packSeqR_of_stopsW (fun k => ?_)
  intro y st J Q hst
  exact revChainS_chunkStopsL hms hms3 hfuel hmode m d (fun _ => False) st.heap.length k hc (fun _ h => h.elim) hst.1
    (fun _ _ h => h) y st J Q rfl hst

/-- `%restartable` は、覚えた受け手が Range なら true を返し、状態を変えない。 -/
theorem restartable_range {ms : Methods} {k a : Nat} {lo up : Int} {x : Bool} {fs : List (String × Value)} {c : Ctx}
    {st : St} (hms : NoDef ms "Enumerator#%restartable") (hf : fieldsGet st.heap a = some fs)
    (hrecv : Env.lookup fs enumrRecv = .range lo up x) :
    table ms (k + 1) "Enumerator#%restartable" [.ref "Enumerator" a] c st = (.ok (.bool true), st) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_restartable, invokeBuiltinO, invokeDefO, enumMethod]
  have hpr : enumrRestartableE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  have r1 : ("Enumerator" ∈ reservedClassNames) = True := by simp; decide
  have r2 : ("Integer" ∈ reservedClassNames) = True := by simp; decide
  have r3 : ("Range" ∈ reservedClassNames) = True := by simp; decide
  simp [enumrRestartableE, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, List.lookup, isAM, isAVH, r1, r2,
    r3, isAV, Value.className, classAncestors, objectTail, catchRetO]

/-- 一番内側が配列でなければ、`reverse_each` を `m` 段重ねた Enumerator の `%restartable` は true を返し、状態を変えない。 -/
theorem revChainS_restartable {ms : Methods} {s : RevSrc} {ys : List Value} {h : Heap} (hfix : s.Fixed)
    (hms2 : NoDef ms "Enumerator#%restartable") (m : Nat) :
    ∀ d, RevChainS h s ys m d → ∀ k c (st : St), st.heap = h →
      table ms (k + m + 1) "Enumerator#%restartable" [.ref "Enumerator" d] c st = (.ok (.bool true), st) := by
  induction m with
  | zero =>
    intro d hc k c st hst
    cases s with
    | times N => obtain ⟨fs, hf, hr, -⟩ := hc; exact restartable_int hms2 (hst ▸ hf) hr
    | range lo up x => obtain ⟨fs, hf, hr, -⟩ := hc; exact restartable_range hms2 (hst ▸ hf) hr
    | arr => exact hfix.elim
  | succ m ih =>
    intro d ⟨fs, b, _, hf, hr, _, hb⟩ k c st hst
    rw [show k + (m + 1) + 1 = (k + m + 1) + 1 by omega]
    exact restartable_enumr hms2 (hst ▸ hf) hr (fun s hs => ih b hb k c s (hs.trans hst))

/-- 一番内側の Enumerator の `%next_ok` は nil を返し、状態を変えない。 -/
theorem revSrc_nextOkNil {ms : Methods} {s : RevSrc} {ys : List Value} {h : Heap} {d : Nat} (hms : EnumrFree ms)
    (hs : s.Holds h d ys) : NextOkNil ms h d := by
  cases s with
  | times N => obtain ⟨fs, hf, hr, -⟩ := hs; exact plain_nextOkNil hms hf hr rfl rfl rfl rfl
  | range lo up x => obtain ⟨fs, hf, hr, -⟩ := hs; exact range_nextOkNil hms hf hr
  | arr b => obtain ⟨fs, -, hf, hr, hm, -⟩ := hs; exact arr_nextOkNil hms hf hr hm

/-- 一番内側が配列でなければ、`reverse_each` を `m` 段重ねた Enumerator の `%next_ok` は nil を返し、状態を変えない（深さ `2m`）。 -/
theorem revChainS_nextOkNil {ms : Methods} {s : RevSrc} {ys : List Value} {h : Heap} (hfix : s.Fixed) (hms : EnumrFree ms)
    (hms2 : NoDef ms "Enumerator#%restartable") (m : Nat) :
    ∀ d, RevChainS h s ys m d → NextOkNilD ms h d (2 * m) := by
  induction m with
  | zero => intro d hc; exact nextOkNilD_of (revSrc_nextOkNil hms hc)
  | succ m ih =>
    intro d ⟨fs, b, _, hf, hr, hm, hb⟩
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
    exact chain_nextOkNil (.inr (.inr rfl)) hms hf hr hm (nextOkNilD_mono (ih b hb) 1)
      (fun k c st hst => by
        have := revChainS_restartable hfix hms2 m b hb (k + m + 1) c st hst
        rwa [show k + m + 1 + m + 1 = k + (2 * m + 1) + 1 by omega] at this)

/-- **一番内側を `n.times`・Range にした、`reverse_each` を `m + 1` 段重ねた Enumerator の `next`**: 番地 `d` の Enumerator が、
`reverse_each` を `m` 段重ねた Enumerator（番地 `b`）の `reverse_each` を覚え、次に返す位置が `i`（`peek` で覚えた値がない）で、
`i < ys.length` なら、`next` は `revIter (m + 1) ys` の `i` 番目を返し、位置を `i + 1` に進める（ほかの番地は、末尾に足すほかは
変えない）。 -/
theorem revS_next {ms : Methods} {k m b d i : Nat} {s : RevSrc} {ys : List Value} {c : Ctx} {st : St} (hfix : s.Fixed)
    (hms : EnumrFree ms) (hms2 : NoDef ms "Enumerator#%restartable") (hms3 : NoDef ms "Enumerator#reverse_each&")
    (hE : EnumSt st.heap d (.ref "Enumerator" b) (.sym "reverse_each") .nil i none) (hbd : b < d)
    (hb : RevChainS st.heap s ys m b) (hil : i < ys.length) (hfuel : ys.length < c.fuel)
    (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807) :
    ∃ t st', table ms (k + 2 * m + 5) "Enumerator#next" [.ref "Enumerator" d] c st =
        (.ok ((revIter (m + 1) ys)[i]'(by simpa using hil)), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧
      EnumSt st'.heap d (.ref "Enumerator" b) (.sym "reverse_each") .nil (i + 1) none ∧
      st'.heap.length = (st.heap ++ t).length ∧ ∀ p, p ≠ d → st'.heap[p]? = (st.heap ++ t)[p]? := by
  obtain ⟨fs, hf, hr, hm, -⟩ := hE.obj
  have hc : RevChainS st.heap s ys (m + 1) d := ⟨fs, b, hbd, hf, hr, hm, hb⟩
  obtain ⟨v, t, st', h1, ⟨hi2, rfl⟩, rest⟩ := enum_next_r (k := k) hms hE (revChainS_packSeqR hms hms3 hc hfuel hmode)
    (revChainS_nextOkNil hfix hms hms2 _ d hc) hil hmode
  refine ⟨t, st', ?_, rest⟩
  rw [show k + 2 * m + 5 = k + 2 * (m + 1) + 3 by omega, h1]

/-- **最後まで回った、一番内側を `n.times`・Range にした `reverse_each` を `m + 1` 段重ねた Enumerator の `next`**: 位置 `i` が
`ys.length` 以上なら、`next` は StopIteration を起こし、終わった印を立てる。 -/
theorem revS_next_end {ms : Methods} {k m b d i : Nat} {s : RevSrc} {ys : List Value} {c : Ctx} {st : St} (hfix : s.Fixed)
    (hms : EnumrFree ms) (hms2 : NoDef ms "Enumerator#%restartable") (hms3 : NoDef ms "Enumerator#reverse_each&")
    (hE : EnumSt st.heap d (.ref "Enumerator" b) (.sym "reverse_each") .nil i none) (hbd : b < d)
    (hb : RevChainS st.heap s ys m b) (hil : ys.length ≤ i) (hfuel : ys.length < c.fuel)
    (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807) :
    ∃ t res st', table ms (k + 2 * m + 5) "Enumerator#next" [.ref "Enumerator" d] c st =
        (.error (.exc "StopIteration" "iteration reached an end" res), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧
      EnumDone st'.heap d (.ref "Enumerator" b) (.sym "reverse_each") .nil ∧ enumResultOf st'.heap d = res ∧
      st'.heap.length = (st.heap ++ t).length ∧ ∀ p, p ≠ d → st'.heap[p]? = (st.heap ++ t)[p]? := by
  obtain ⟨fs, hf, hr, hm, -⟩ := hE.obj
  have hc : RevChainS st.heap s ys (m + 1) d := ⟨fs, b, hbd, hf, hr, hm, hb⟩
  rw [show k + 2 * m + 5 = k + 2 * (m + 1) + 3 by omega]
  exact enum_next_end_r (k := k) hms hE (revChainS_packSeqR hms hms3 hc hfuel hmode)
    (revChainS_nextOkNil hfix hms hms2 _ d hc) hil hmode

end SpinelSem
