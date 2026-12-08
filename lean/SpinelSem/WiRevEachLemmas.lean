import SpinelSem.WiSelfLemmas
import SpinelSem.EnumrRevNextLemmas
import SpinelSem.EnumrSliceNextLemmas

/-!
# `with_index(o)` の Enumerator を `reverse_each` で包んで回す

docs/decisions/2026-12-08-wi-reverse-each.md。`xs.each.with_index(1).reverse_each { |x, i| ... }` の形。`reverse_each` は中の
Enumerator の `%each_pack` が渡す値を配列に集めてから後ろから渡す。`with_index(o)` の Enumerator は値を渡すたびに新しい組の配列
`[x, o + i]` をヒープに置くので、集めた値は組の配列の番地で、その中身はヒープの関係として言う（`enumr_reverse_each_stopsGH`）。

- `chunkStopsE_rebase`: 呼ぶときの状態ごとに、そのヒープを起点にした `ChunkStopsE` があれば、元のヒープを起点にした形が出る
- `wiPairR`: `i` 番目の値は、番地 `lo` 以上の配列 `[xs[i], o + i]`
- `wi_reverse_each_stopsE`: `with_index(o)` の Enumerator を `reverse_each { ... }` で回すと、中の Enumerator が渡す値の列 `ys` について
  `i` 回目に組 `[ys[n - 1 - i], o + (n - 1 - i)]` を渡す。ブロックは成功して進むか、`break` か例外で抜けてよい
- `arr_wi_reverse_each_stopsE`・`range_wi_reverse_each_stopsE`・`times_wi_reverse_each_stopsE`: 一番内側が配列の `each`・Range の
  `each`・`n.times` の場合（docs/decisions/2026-12-08-range-wi-reverse-each.md）
-/

namespace SpinelSem

/-- **起点のヒープを呼ぶときのヒープに取り直す**: 呼ぶときの状態 `st` ごとに、そのヒープを起点にした `ChunkStopsE` があれば、
元のヒープ `h` を起点にした `ChunkStopsE` が出る（ヒープの書き換えの関係 `HeapUpd` をつなぐだけ）。値の関係 `R` が呼ぶときの
ヒープの長さで決まる場合（新しい配列を置く `with_index` など）に、`P` でその長さを決めておいて使う。 -/
theorem chunkStopsE_rebase {W : Nat → Prop} {run : Blk → St → Outcome Value} {P : St → Prop} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop}
    (hr : ∀ st, P st → HeapUpd W h st.heap → ChunkStopsE W run (fun s => s = st) st.heap n R) :
    ChunkStopsE W run P h n R := by
  intro y st J Q hP hst hJe hJh hJ0 hy
  obtain ⟨r, s', h1, hc⟩ := hr st hP hst y st J Q rfl (HeapUpd.refl _ _) hJe hJh hJ0
    (fun i hi s v hJ hu hR => hy i hi s v hJ (hst.trans hu) hR)
  exact ⟨r, s', h1, hc.imp (fun ⟨v', h1, h2, h3, h4⟩ => ⟨v', h1, h2, hst.trans h3, h4⟩) id⟩

/-- `with_index(o)` の Enumerator が `i` 番目に渡す組: 番地 `lo` 以上の配列 `[xs[i], o + i]`（`wiR (seqR xs) o lo` の、値を
決めた形）。 -/
def wiPairR (xs : List Value) (o : Int) (lo : Nat) : Nat → Heap → Value → Prop :=
  fun i H v => ∃ (hi : i < xs.length) (q : Nat), v = .ref "Array" q ∧ lo ≤ q ∧ arrGet H q = some [xs[i], .int (o + i)]

theorem wiPairR_of_wiR {xs : List Value} {o : Int} {lo i : Nat} {H : Heap} {v : Value} (hr : wiR (seqR xs) o lo i H v) :
    wiPairR xs o lo i H v := by
  obtain ⟨q, x, rfl, hq, hg, hi, rfl⟩ := hr
  exact ⟨hi, q, rfl, hq, hg⟩

/-- 番地 `lo` より前しか書き換えないなら、`wiPairR` は崩れない。 -/
theorem wiPairR_stab {xs : List Value} {o : Int} {lo i : Nat} {H H' : Heap} {v : Value} {V : Nat → Prop}
    (hV : ∀ j, V j → j < lo) (hr : wiPairR xs o lo i H v) (hu : HeapUpd V H H') : wiPairR xs o lo i H' v := by
  obtain ⟨hi, q, rfl, hq, hg⟩ := hr
  exact ⟨hi, q, rfl, hq, hu.arrGet (fun hv => by have := hV q hv; omega) hg⟩

/-- 番地 `q` が呼ぶときのヒープの中にあれば、`L` までしか書き換えない `reverse_each` の書き換えで変わらない。 -/
private theorem not_win {W : Nat → Prop} {h : Heap} {L q : Nat} (hW : ∀ j, W j → h.length ≤ j ∧ j < L) (hL : h.length ≤ L)
    (hq : q < h.length) : ¬ (W q ∨ q = L) :=
  fun hw => hw.elim (fun hw => by have := (hW _ hw).1; omega) (fun h => by omega)

/-- **`with_index(o)` の Enumerator を `reverse_each { ... }` で回す（中が回しているあいだだけ番地を書き換える形）**:
`wi_reverse_each_stopsELR` の、中の Enumerator `b` の `%each_pack` の約束を `ChunkStopsET`（回しているあいだだけ番地 `T` を書き換えて
戻す）で受け取る形。`T` は呼び出しの前のヒープ `h` の中の番地で、`W` と重ならないこと（Hash の「動いている `each` の数」の番地）。
`T` が空の場合が `wi_reverse_each_stopsELR`。 -/
theorem wi_reverse_each_stopsELRT {W T : Nat → Prop} {ms : Methods} {k a b L n : Nat} {o : Int}
    {R0 : Nat → Heap → Value → Prop} {c : Ctx} {h : Heap} {Pb : Heap → Prop}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (hrev : NoDef ms "Enumerator#reverse_each&")
    (hW : ∀ j, W j → h.length ≤ j ∧ j < L) (hL : h.length ≤ L) (hwr : WiRecv h a b o)
    (hTW : ∀ j, T j → ¬ W j) (hTl : ∀ j, T j → j < h.length)
    (hb : ∀ H, HeapUpd (fun j => W j ∨ j = L) h H → H.length = L + 1 → Pb H ∧
      ChunkStopsET (fun j => W j ∨ j = L) T (fun y st => table ms (k + 2) (blockName "Enumerator#%each_pack")
        [.ref "Enumerator" b] { c with blk := some y } st) (fun st => Pb st.heap) H n R0)
    (hmono : RMono R0) (hstab : ∀ i H H' v, R0 i H v → HeapUpd (fun j => (W j ∨ j = L) ∨ T j) H H' → R0 i H' v)
    (hfuel : n < c.fuel) (hmode : c.mode = .cruby ∨ n < 9223372036854775807)
    (hfit : ∀ j : Nat, j ≤ n → Fits c.mode (o + j)) :
    ChunkStopsE W (fun y s => table ms (k + 5) (blockName "Enumerator#reverse_each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => s.heap.length = L) h n (revR n (wiR R0 o (L + 1))) := by
  let Win : Nat → Prop := fun j => W j ∨ j = L
  have hWin : ∀ j, Win j ∨ T j → j ≤ L := fun j hj => hj.elim
    (fun hj => hj.elim (fun hw => Nat.le_of_lt (hW j hw).2) Nat.le_of_eq) (fun ht => by have := hTl j ht; omega)
  obtain ⟨fa, hfa, hra, hma, hoa⟩ := hwr
  have hal := fieldsGet_lt hfa
  have hin : ChunkStopsWT Win T
      (fun y s => table ms ((k + 2) + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun s => s.heap.length = L + 1) h n (wiR R0 o (L + 1)) := by
    refine chunkStopsWT_of_ET (chunkStopsET_rebase fun st hst hu => ?_)
    obtain ⟨hPb, hcs⟩ := hb st.heap hu hst
    have := wi_chunkStopsET (k := k) (a := a) hms hwi hcs hmono hfit
    rw [hst] at this
    exact fun y s J Q hs => this y s J Q (hs ▸ ⟨⟨fa, hu.fieldsGet (not_win hW hL hal) hfa, hra, hma, hoa⟩, hPb⟩)
  have := enumr_reverse_each_stopsGHT (W := W) (Win := Win) (T := T) (Rout := wiR R0 o (L + 1)) (M := 0) (k := k + 2) (L := L)
    hrev hfuel hmode (fun hw => by have := (hW L hw).2; omega)
    (fun j hj => hj.elim .inl (fun h => .inr (h ▸ hL))) (fun _ h => .inl h) (.inr rfl)
    (fun j hj hw => hw.elim (hTW j hj) (fun h => by have := hTl j hj; omega)) hTl
    (fun _ _ _ h => h)
    (fun _ _ _ _ ⟨q, x, hv, hq, hg, hr⟩ hu => ⟨q, x, hv, hq,
      hu.arrGet (fun hw => by have := hWin q hw; omega) hg, hstab _ _ _ _ hr hu⟩)
    (fun _ _ _ _ => Nat.zero_le _) hin
  exact chunkStopsE_weakenR (fun _ _ _ h => h.1) this

/-- **`with_index(o)` の Enumerator を `reverse_each { ... }` で回す（例外で抜けてよい形の一般形・中の値をヒープの関係で言う形）**:
`wi_reverse_each_stopsEL` の、中の Enumerator が `i` 番目に渡す値を値の列ではなくヒープの関係 `R0` で言う形。`R0` はヒープの末尾に
足しても崩れず（`hmono`）、`reverse_each` が書き換える番地 `W`・`L` の書き換えでも崩れないこと（`hstab`。中が `each_slice` のように
新しい配列を渡すなら、その配列が番地 `L` より後ろにあることで言える）。`i` 回目に、番地 `L + 1` 以上の配列 `[x, o + (n - 1 - i)]`
（`x` は `R0` の `n - 1 - i` 番目の値）を渡す。 -/
theorem wi_reverse_each_stopsELR {W : Nat → Prop} {ms : Methods} {k a b L n : Nat} {o : Int}
    {R0 : Nat → Heap → Value → Prop} {c : Ctx} {h : Heap} {Pb : Heap → Prop}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (hrev : NoDef ms "Enumerator#reverse_each&")
    (hW : ∀ j, W j → h.length ≤ j ∧ j < L) (hL : h.length ≤ L) (hwr : WiRecv h a b o)
    (hb : ∀ H, HeapUpd (fun j => W j ∨ j = L) h H → H.length = L + 1 → Pb H ∧
      ChunkStopsE (fun j => W j ∨ j = L) (fun y st => table ms (k + 2) (blockName "Enumerator#%each_pack")
        [.ref "Enumerator" b] { c with blk := some y } st) (fun st => Pb st.heap) H n R0)
    (hmono : RMono R0) (hstab : ∀ i H H' v, R0 i H v → HeapUpd (fun j => W j ∨ j = L) H H' → R0 i H' v)
    (hfuel : n < c.fuel) (hmode : c.mode = .cruby ∨ n < 9223372036854775807)
    (hfit : ∀ j : Nat, j ≤ n → Fits c.mode (o + j)) :
    ChunkStopsE W (fun y s => table ms (k + 5) (blockName "Enumerator#reverse_each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => s.heap.length = L) h n (revR n (wiR R0 o (L + 1))) :=
  wi_reverse_each_stopsELRT (T := fun _ => False) hms hwi hrev hW hL hwr (fun _ h => h.elim) (fun _ h => h.elim)
    (fun H hu hl => (hb H hu hl).imp id chunkStopsET_of_E) hmono
    (fun i H H' v hr hu => hstab i H H' v hr (hu.mono fun _ h => h.elim id False.elim)) hfuel hmode hfit

/-- **`with_index(o)` の Enumerator を `reverse_each { ... }` で回す（例外で抜けてよい形の一般形・中の前提を呼ぶときのヒープの長さつき）**: 番地 `a` の Enumerator が
番地 `b` の Enumerator の `with_index(o)` を覚え、`b` の `%each_pack` が値の列 `ys` を順に渡す（`b` の前提 `Pb` はヒープだけで決まり、
`reverse_each` が書き換える番地 `W`・`L` の書き換えで崩れない）なら、ヒープの長さが `L` の状態から呼んだ `a` の `reverse_each { ... }`
は、`i` 回目に組 `[ys[n - 1 - i], o + (n - 1 - i)]`（`n` は `ys` の長さ。番地 `L + 1` 以上の配列）を渡す。ブロックは成功して進むか、
`break` か例外で抜けてよい。ブロックが書き換えてよい番地 `W` は、呼び出しより後ろで `L` より前にあること（集めた組の配列と、
それを集めた配列 `%r` の番地 `L` は書き換えない）。一番内側が配列・Range・`n.times` の場合が `arr_wi_reverse_each_stopsE`・
`range_wi_reverse_each_stopsE`・`times_wi_reverse_each_stopsE`。中の Enumerator の前提 `hb` は、ヒープの長さが `L + 1`（`reverse_each` が値を集める
配列を番地 `L` に置いたあと）のときだけでよい（中が `reverse_each` の重ねのように、呼ぶときのヒープの長さで書き換えない番地が決まる
場合に使う）。`wi_reverse_each_stopsELR` の系。 -/
theorem wi_reverse_each_stopsEL {W : Nat → Prop} {ms : Methods} {k a b L : Nat} {o : Int} {ys : List Value}
    {c : Ctx} {h : Heap} {Pb : Heap → Prop}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (hrev : NoDef ms "Enumerator#reverse_each&")
    (hW : ∀ j, W j → h.length ≤ j ∧ j < L) (hL : h.length ≤ L) (hwr : WiRecv h a b o)
    (hb : ∀ H, HeapUpd (fun j => W j ∨ j = L) h H → H.length = L + 1 → Pb H ∧
      ChunkStopsE (fun j => W j ∨ j = L) (fun y st => table ms (k + 2) (blockName "Enumerator#%each_pack")
        [.ref "Enumerator" b] { c with blk := some y } st) (fun st => Pb st.heap) H ys.length (seqR ys))
    (hfuel : ys.length < c.fuel) (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807)
    (hfit : ∀ j : Nat, j ≤ ys.length → Fits c.mode (o + j)) :
    ChunkStopsE W (fun y s => table ms (k + 5) (blockName "Enumerator#reverse_each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => s.heap.length = L) h ys.length
      (revR ys.length (wiPairR ys o (L + 1))) :=
  chunkStopsE_weakenR (fun _ _ _ ⟨hi, hr⟩ => ⟨hi, wiPairR_of_wiR hr⟩)
    (wi_reverse_each_stopsELR (R0 := seqR ys) hms hwi hrev hW hL hwr hb (seqR_mono ys) (fun _ _ _ _ h _ => h) hfuel hmode hfit)

/-- **`with_index(o)` の Enumerator を `reverse_each { ... }` で回す（例外で抜けてよい形の一般形）**: `wi_reverse_each_stopsEL` の、
中の Enumerator の前提 `hb` をどのヒープの長さでも言う形（系）。 -/
theorem wi_reverse_each_stopsE {W : Nat → Prop} {ms : Methods} {k a b L : Nat} {o : Int} {ys : List Value}
    {c : Ctx} {h : Heap} {Pb : Heap → Prop}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (hrev : NoDef ms "Enumerator#reverse_each&")
    (hW : ∀ j, W j → h.length ≤ j ∧ j < L) (hL : h.length ≤ L) (hwr : WiRecv h a b o)
    (hb : ∀ H, HeapUpd (fun j => W j ∨ j = L) h H → Pb H ∧
      ChunkStopsE (fun j => W j ∨ j = L) (fun y st => table ms (k + 2) (blockName "Enumerator#%each_pack")
        [.ref "Enumerator" b] { c with blk := some y } st) (fun st => Pb st.heap) H ys.length (seqR ys))
    (hfuel : ys.length < c.fuel) (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807)
    (hfit : ∀ j : Nat, j ≤ ys.length → Fits c.mode (o + j)) :
    ChunkStopsE W (fun y s => table ms (k + 5) (blockName "Enumerator#reverse_each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => s.heap.length = L) h ys.length
      (revR ys.length (wiPairR ys o (L + 1))) :=
  wi_reverse_each_stopsEL hms hwi hrev hW hL hwr (fun H hu _ => hb H hu) hfuel hmode hfit

/-- **配列の `each` の Enumerator の `with_index(o)` の Enumerator を `reverse_each { ... }` で回す（例外で抜けてよい形）**:
番地 `a` の Enumerator が番地 `b` の Enumerator の `with_index(o)` を覚え、`b` が番地 `p` の配列 `xs` の `each` を覚えていれば、
ヒープの長さが `L` の状態から呼んだ `a` の `reverse_each { ... }` は、`i` 回目に組 `[xs[n - 1 - i], o + (n - 1 - i)]`
（`n` は `xs` の長さ。番地 `L + 1` 以上の配列）を渡す。ブロックは成功して進むか、`break` か例外で抜けてよい。
ブロックが書き換えてよい番地 `W` は、呼び出しより後ろで `L` より前にあること（集めた組の配列と、それを集めた配列 `%r` の番地 `L` は
書き換えない）。 -/
theorem arr_wi_reverse_each_stopsE {W : Nat → Prop} {ms : Methods} {k a b p L : Nat} {o : Int} {xs : List Value}
    {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (hrev : NoDef ms "Enumerator#reverse_each&")
    (hW : ∀ j, W j → h.length ≤ j ∧ j < L) (hL : h.length ≤ L)
    (hwr : WiRecv h a b o) (hbr : ArrEnumRecv h b p) (hp : arrGet h p = some xs)
    (hfuel : xs.length < c.fuel) (hmode : c.mode = .cruby ∨ xs.length < 9223372036854775807)
    (hfit : ∀ j : Nat, j ≤ xs.length → Fits c.mode (o + j)) :
    ChunkStopsE W (fun y s => table ms (k + 5) (blockName "Enumerator#reverse_each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => s.heap.length = L) h xs.length
      (revR xs.length (wiPairR xs o (L + 1))) := by
  obtain ⟨fb, hfb, hrb, hmb⟩ := hbr
  have hlt : ∀ {q}, q < h.length → ¬ (W q ∨ q = L) := not_win hW hL
  refine wi_reverse_each_stopsE (Pb := fun H => ArrEnumRecv H b p) hms hwi hrev hW hL hwr (fun H hu => ⟨?_, ?_⟩)
    hfuel hmode hfit
  · exact ⟨fb, hu.fieldsGet (hlt (fieldsGet_lt hfb)) hfb, hrb, hmb⟩
  · exact fun y st J Q hP hst hJe _ hJ0 hy => arr_enum_chunkStopsE (.inl rfl) (hms _ (by decide)) (hlt (arrGet_lt hp))
      (hu.arrGet (hlt (arrGet_lt hp)) hp) hfuel y st J Q hP hst hJe hJ0
      (fun i hi s v hJs hu hR => (hy i hi s v hJs hu hR).imp id (Or.imp (fun ⟨d, w, s', h1, _, h3⟩ => ⟨d, w, s', h1, h3⟩) id))

/-- **Range の `each` の Enumerator の `with_index(o)` の Enumerator を `reverse_each { ... }` で回す（例外で抜けてよい形）**:
`b` が Range `lo..up`（`x` なら `lo...up`）の `each` を覚えていれば、`i` 回目に組 `[v, o + (n - 1 - i)]` を渡す（`v` は Range の
後ろから `i` 番目の要素、`n` は Range の要素の数）。`arr_wi_reverse_each_stopsE` の Range 版。 -/
theorem range_wi_reverse_each_stopsE {W : Nat → Prop} {ms : Methods} {k a b L : Nat} {o lo up : Int} {x : Bool}
    {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (hrev : NoDef ms "Enumerator#reverse_each&")
    (hW : ∀ j, W j → h.length ≤ j ∧ j < L) (hL : h.length ≤ L)
    (hwr : WiRecv h a b o) (hbr : EnumRecv h b (.range lo up x))
    (hfuel : rangeLen lo up x < c.fuel) (hmode : c.mode = .cruby ∨ rangeLen lo up x < 9223372036854775807)
    (hfit : ∀ j : Nat, j ≤ rangeLen lo up x → Fits c.mode (o + j)) :
    ChunkStopsE W (fun y s => table ms (k + 5) (blockName "Enumerator#reverse_each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => s.heap.length = L) h (rangeVals lo up x).length
      (revR (rangeVals lo up x).length (wiPairR (rangeVals lo up x) o (L + 1))) := by
  obtain ⟨fb, hfb, hrb, hmb⟩ := hbr
  have hlt : ∀ {q}, q < h.length → ¬ (W q ∨ q = L) := not_win hW hL
  refine wi_reverse_each_stopsE (Pb := fun H => EnumRecv H b (.range lo up x)) hms hwi hrev hW hL hwr
    (fun H hu => ⟨⟨fb, hu.fieldsGet (hlt (fieldsGet_lt hfb)) hfb, hrb, hmb⟩, ?_⟩)
    (by simpa using hfuel) (by simpa using hmode) (by simpa using hfit)
  intro y st J Q hP hst hJe _ hJ0 hy
  have := range_enum_chunkStopsE (k := k) (.inl rfl) (hms _ (by decide)) hfuel y st J Q hP hst hJe hJ0
    (fun i hi s v hJs hu hR => (hy i (by simpa using hi) s v hJs hu hR).imp id
      (Or.imp (fun ⟨d, w, s', h1, _, h3⟩ => ⟨d, w, s', h1, h3⟩) id))
  simpa using this

/-- **`n.times` の Enumerator の `with_index(o)` の Enumerator を `reverse_each { ... }` で回す（例外で抜けてよい形）**:
`b` が `n.times` を覚えていれば、`i` 回目に組 `[m - 1 - i, o + (m - 1 - i)]` を渡す（`m` は `n` を 0 で切った回数。値は
`timesVals n` の後ろから `i` 番目）。`arr_wi_reverse_each_stopsE` の `n.times` 版。 -/
theorem times_wi_reverse_each_stopsE {W : Nat → Prop} {ms : Methods} {k a b L : Nat} {o n : Int}
    {fs : List (String × Value)} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (hrev : NoDef ms "Enumerator#reverse_each&")
    (hW : ∀ j, W j → h.length ≤ j ∧ j < L) (hL : h.length ≤ L)
    (hwr : WiRecv h a b o) (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .int n)
    (hmeth : Env.lookup fs enumrMeth = .sym "times")
    (hfuel : (timesVals n).length < c.fuel) (hmode : c.mode = .cruby ∨ (timesVals n).length < 9223372036854775807)
    (hfit : ∀ j : Nat, j ≤ (timesVals n).length → Fits c.mode (o + j)) :
    ChunkStopsE W (fun y s => table ms (k + 5) (blockName "Enumerator#reverse_each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => s.heap.length = L) h (timesVals n).length
      (revR (timesVals n).length (wiPairR (timesVals n) o (L + 1))) := by
  have hlt := not_win hW hL (fieldsGet_lt hf)
  exact wi_reverse_each_stopsE (Pb := fun _ => True) hms hwi hrev hW hL hwr
    (fun H hu => ⟨trivial, times_chunkStopsE hms hlt (hu.fieldsGet hlt hf) hrecv hmeth hfuel⟩) hfuel hmode hfit

end SpinelSem
