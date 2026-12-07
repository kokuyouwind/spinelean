import SpinelSem.WiSelfLemmas
import SpinelSem.EnumrRevNextLemmas

/-!
# `with_index(o)` の Enumerator を `reverse_each` で包んで回す

docs/decisions/2026-12-08-wi-reverse-each.md。`xs.each.with_index(1).reverse_each { |x, i| ... }` の形。`reverse_each` は中の
Enumerator の `%each_pack` が渡す値を配列に集めてから後ろから渡す。`with_index(o)` の Enumerator は値を渡すたびに新しい組の配列
`[x, o + i]` をヒープに置くので、集めた値は組の配列の番地で、その中身はヒープの関係として言う（`enumr_reverse_each_stopsGH`）。

- `chunkStopsE_rebase`: 呼ぶときの状態ごとに、そのヒープを起点にした `ChunkStopsE` があれば、元のヒープを起点にした形が出る
- `wiPairR`: `i` 番目の値は、番地 `lo` 以上の配列 `[xs[i], o + i]`
- `arr_wi_reverse_each_stopsE`: 配列の `each` の Enumerator の `with_index(o)` の Enumerator を `reverse_each { ... }` で回すと、
  `i` 回目に組 `[xs[L - 1 - i], o + (L - 1 - i)]` を渡す。ブロックは成功して進むか、`break` か例外で抜けてよい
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
  let Win : Nat → Prop := fun j => W j ∨ j = L
  have hWin : ∀ j, Win j → j ≤ L := fun j hj => hj.elim (fun hw => Nat.le_of_lt (hW j hw).2) Nat.le_of_eq
  have hlt : ∀ {q}, q < h.length → ¬ Win q := fun hq hw => hw.elim (fun hw => by have := (hW _ hw).1; omega)
    (fun h => by omega)
  obtain ⟨fa, hfa, hra, hma, hoa⟩ := hwr
  obtain ⟨fb, hfb, hrb, hmb⟩ := hbr
  have hal := fieldsGet_lt hfa
  have hbl := fieldsGet_lt hfb
  have hpl := arrGet_lt hp
  have hin : ChunkStopsW Win
      (fun y s => table ms ((k + 2) + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun s => s.heap.length = L + 1) h xs.length (wiR (seqR xs) o (L + 1)) := by
    refine chunkStopsW_of_chunkStopsE (chunkStopsE_rebase fun st hst hu => ?_)
    have := arr_wi_chunkStopsE (W := Win) (k := k) (a := a) (b := b) (h := st.heap) hms hwi (hlt hpl)
      (hu.arrGet (hlt hpl) hp) hfuel hfit
    rw [hst] at this
    exact fun y s J Q hs => this y s J Q
      (hs ▸ ⟨⟨fa, hu.fieldsGet (hlt hal) hfa, hra, hma, hoa⟩, fb, hu.fieldsGet (hlt hbl) hfb, hrb, hmb⟩)
  have := enumr_reverse_each_stopsGH (W := W) (Win := Win) (Rout := wiPairR xs o (L + 1)) (M := 0) (k := k + 2) (L := L)
    hrev hfuel hmode (fun hw => by have := (hW L hw).2; omega)
    (fun j hj => hj.elim .inl (fun h => .inr (h ▸ hL))) (fun _ h => .inl h) (.inr rfl)
    (fun _ _ _ h => wiPairR_of_wiR h) (fun _ _ _ _ h hu => wiPairR_stab (fun j hj => Nat.lt_succ_of_le (hWin j hj)) h hu)
    (fun _ _ _ _ => Nat.zero_le _) hin
  exact chunkStopsE_weakenR (fun _ _ _ h => h.1) this

end SpinelSem
