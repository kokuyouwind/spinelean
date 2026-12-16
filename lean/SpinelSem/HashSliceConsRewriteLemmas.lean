import SpinelSem.HashSliceConsWiRevLemmas
import SpinelSem.HashEwoMutLemmas
import SpinelSem.TmpWriteReadProtocol

/-!
# ブロックが受け手の Hash の値を書き換えてよい、Hash の `each_slice`・`each_cons` の Enumerator

docs/decisions/2026-12-11-hash-slice-cons-pred-rewrite.md。`h.each_cons(2).count { |w| h[k] = 0 if …; … }` のように、利用者のブロックが
回している最中の受け手の Hash の既にあるキーの値を書き換えると、まだ読んでいない組の書き換えた値が後の窓・区切りに入る。
`hash_cons_enumr_chunkStopsETX` などは Hash の番地を書き換えない約束なので、この形を言えない。

窓は前に読んだ組を持ち越すので、渡すときの Hash の組では窓の中身を言えない。そこで読む組の列 `F` を前もって決め、呼ぶ側の不変条件が
組を読むときの Hash の組が `F` のとおりであることを約束する（`ChunkStopsETXSG` の `G`。`hash_each_cons_mut`・`hash_each_slice_mutL` の
`hread`）。

- `hashConsRead`・`hashSliceRead`: `j` 個の窓・区切りを渡したあとに読む組が `F` のとおり（`G`）
- `hash_each_cons_stopsETXSG`・`hash_each_slice_stopsETXSG`: Hash の `each_cons(n) { ... }`・`each_slice(n) { ... }`。ブロックは Hash の
  番地を書き換えてよいが、Hash の形（組の数・既定値・動いている `each` の数）は保つ（`HashShape`）
- `hash_cons_enumr_chunkStopsETXSG`・`hash_slice_enumr_chunkStopsETXSG`: その Enumerator の `%each_pack`
-/

namespace SpinelSem

/-- **窓の読む組**: `i` 個の窓を渡したあと（`i = j + 1 - n`）に読む、番地 `a` の Hash の `j` 番目の組は `F[j]`。 -/
def hashConsRead (a : Nat) (F : List (Value × Value)) (n : Nat) : Nat → Heap → Prop :=
  fun i H => ∀ j (hj : j < F.length), j + 1 - n = i → ∃ es' d' m', hashGet H a = some (es', d', m') ∧ es'[j]? = some F[j]

/-- **区切りの読む組**: `i` 個の区切りを渡したあと（`i = j / n`）に読む、番地 `a` の Hash の `j` 番目の組は `F[j]`。 -/
def hashSliceRead (a : Nat) (F : List (Value × Value)) (n : Nat) : Nat → Heap → Prop :=
  fun i H => ∀ j (hj : j < F.length), j / n = i → ∃ es' d' m', hashGet H a = some (es', d', m') ∧ es'[j]? = some F[j]

/-- Hash の形が同じなら、組の数を1つ増やした Hash に置き換えても、数だけの書き換え。 -/
private theorem hashCntOnly_set {a : Nat} {H : Heap} {es : List (Value × Value)} {d : Value} {m : Nat}
    (hg : hashGet H a = some (es, d, m)) (hal : a < H.length) :
    HashCntOnly a H (H.set a (.hash es d (m + 1))) ∧ hashGet (H.set a (.hash es d (m + 1))) a = some (es, d, m + 1) := by
  have hs : hashGet (H.set a (.hash es d (m + 1))) a = some (es, d, m + 1) := by simp [hashGet, hal]
  refine ⟨fun es0 d0 c0 hg0 => ?_, hs⟩
  rw [hg] at hg0
  simp only [Option.some.injEq, Prod.mk.injEq] at hg0
  obtain ⟨rfl, rfl, rfl⟩ := hg0
  exact ⟨m + 1, hs⟩

/-- 組の数が `L` で既定値 `d`・数 `m` の Hash があれば、呼び出しの前のヒープ `h` の Hash（組の数 `L`、既定値 `d`、数 `m`）と同じ形。 -/
private theorem hashShape_of {a : Nat} {h H : Heap} {es es' : List (Value × Value)} {d : Value} {m : Nat}
    (hh : hashGet h a = some (es, d, m)) (hg : hashGet H a = some (es', d, m)) (hl : es'.length = es.length) :
    HashShape a h H := fun es0 d0 c0 hg0 => by
  rw [hh] at hg0
  simp only [Option.some.injEq, Prod.mk.injEq] at hg0
  obtain ⟨rfl, rfl, rfl⟩ := hg0
  exact ⟨es', hg, hl⟩

/-- **Hash の `each_cons(n) { ... }`（ブロックが Hash の値を書き換えてよい形）**: 番地 `a` の Hash（組の列 `es`）の `each_cons(n)`
（`0 < n < 2^62`）は、読む組の列 `F`（長さは `es` と同じ）の長さ `n` の窓を、呼び出しの前のヒープ `h` より後ろの新しい配列にして順に
渡す（`assocConsR F n h.length`）。呼ぶ側の不変条件は、組を読むときの Hash の組が `F` のとおりであることを約束する（`hashConsRead`）。
ブロックは Hash の番地 `a` を含む `W` を書き換えてよいが、Hash の形は保つ（`HashShape`）。回しているあいだだけ Hash の数を書き換え、
終わったら（`B`・`X` が成り立てば `break`・例外で抜けても）戻す。`hash_each_cons_mut` を `ChunkStopsETXSG` の形にしたもの。 -/
theorem hash_each_cons_stopsETXSG {B X : Prop} {W : Nat → Prop} {ms : Methods} {k n a : Nat} {es F : List (Value × Value)}
    {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Hash#each_cons&") (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : F.length < c.fuel)
    (hlen : es.length = F.length) (haW : W a) (hWt : ∀ j, h.length ≤ j → ¬ W j) (hh : hashGet h a = some (es, d, m)) :
    ChunkStopsETXSG B X W (· = a) (HashShape a) (HashCntOnly a) (hashConsRead a F n)
      (fun y s => table ms (k + 3) (blockName "Hash#each_cons") [.ref "Hash" a, .int n] { c with blk := some y } s)
      (fun _ => True) h (F.length + 1 - n) (assocConsR F n h.length) := by
  intro Y st J Q _ hst hsr hJe hJT hQT hG hJ0 hY
  obtain ⟨es1, hha, hl1⟩ := hsr es d m hh
  have hal : a < h.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  have hsl : a < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hha)).1
  let Sh : Heap → Prop := fun H => ∃ es', hashGet H a = some (es', d, m + 1) ∧ es'.length = es.length
  have hshape : ∀ H H', Sh H → HashShape a H H' → Sh H' := fun H H' ⟨es2, hg2, hl2⟩ hs => by
    obtain ⟨es3, hg3, hl3⟩ := hs _ _ _ hg2
    exact ⟨es3, hg3, hl3.trans hl2⟩
  let J' : Nat → St → Prop := fun i s => J i s ∧ HeapUpd W h s.heap ∧ Sh s.heap
  let Q' : Error → St → Prop := fun e s => Q e s ∧
    (B → ∀ d0 w, e = .brkOut d0 w → HeapUpd W h s.heap ∧ Sh s.heap) ∧
    (X → ∀ cl m0 rv, e = .exc cl m0 rv → HeapUpd W h s.heap ∧ Sh s.heap)
  obtain ⟨hcnt, hset⟩ := hashCntOnly_set hha hsl
  obtain ⟨r, s', hrun, hcase⟩ := hash_each_cons_mut (F := F) (k := k) (c := c) hms hn hn' hfuel (hl1.trans hlen) hal hWt
    Y st J' Q' hst hha
    (fun i s e hJ => ⟨hJe i s e hJ.1, hJ.2.1, hJ.2.2⟩)
    (fun i s t hJ => ⟨hJT i s _ hJ.1 (HeapUpd.append _ _ _) (hashCntOnly_append _), hJ.2.1.trans (HeapUpd.append _ _ _),
      let ⟨es2, hg2, hl2⟩ := hJ.2.2; ⟨es2, hashGet_append_left hg2, hl2⟩⟩)
    ⟨by simpa using hJT 0 st _ hJ0 (HeapUpd.set (W := fun x => x = a) rfl _) hcnt, hst.trans (HeapUpd.set haW _),
      ⟨es1, hset, hl1⟩⟩
    (fun i hi s hJ => by
      obtain ⟨es', d', m', hg, hi'⟩ := hG _ s hJ.1 i hi rfl
      obtain ⟨es2, hg2, hl2⟩ := hJ.2.2
      rw [hg2, Option.some.injEq, Prod.mk.injEq] at hg
      obtain ⟨rfl, -, -⟩ := hg
      exact ⟨es2, d, m + 1, hg2, hl2.trans hlen, hi'⟩)
    (by
      intro i hi s v ⟨hJ, hu, hS⟩ hu2 hR
      rcases hY i hi s v hJ hu2 hR with ⟨v', s', a1, a2, a3, a4, a5⟩ | ⟨d0, w0, s', a1, a2, hB, a3⟩ |
          ⟨cl, m0, rv, s', a1, hX, a3⟩
      · exact .inl ⟨v', s', a1, a2, a3, a5, hu.trans a3, hshape _ _ hS a4⟩
      · exact .inr (.inl ⟨d0, w0, s', a1, a2, fun E => ⟨a3 E, fun hb _ _ _ =>
          ⟨hu.trans (hB hb).1, hshape _ _ hS (hB hb).2⟩, fun _ _ _ _ h => by cases h⟩⟩)
      · exact .inr (.inr ⟨cl, m0, rv, s', a1, fun E => ⟨a3 E, (fun _ _ _ h => by cases h), fun hx _ _ _ _ =>
          ⟨hu.trans (hX hx).1, hshape _ _ hS (hX hx).2⟩⟩⟩))
  refine ⟨r, s', hrun, ?_⟩
  rcases hcase with ⟨v', s1, hr, henv, ⟨hJ, hu, es2, hg2, hl2⟩, rfl⟩ | ⟨e, s1, hr, ⟨hQ, hB, hX⟩, rfl⟩
  · obtain ⟨hb2, hb1, -⟩ := hashIterSet_upd (f := (· - 1)) (a := a) (s := s1)
    have hres := hashShape_restore hh haW hu hg2 hl2
    have htr := hashCntOnly_iterSet (· - 1) a s1
    refine .inl ⟨v', hr, by rw [hb1]; exact henv, hres.1, hres.2, ?_⟩
    rw [hb1]; exact hJT _ _ _ hJ hb2 htr
  · obtain ⟨hb2, hb1, hb3⟩ := hashIterSet_upd (f := (· - 1)) (a := a) (s := s1)
    have htr := hashCntOnly_iterSet (· - 1) a s1
    refine .inr ⟨e, hr, by rw [hb1]; exact hQT _ _ _ hQ hb2 htr hb3, fun hb d0 w he => ?_, fun hx cl m0 rv he => ?_⟩
    · obtain ⟨hu, es2, hg2, hl2⟩ := hB hb d0 w he
      exact hashShape_restore hh haW hu hg2 hl2
    · obtain ⟨hu, es2, hg2, hl2⟩ := hX hx cl m0 rv he
      exact hashShape_restore hh haW hu hg2 hl2

/-- **Hash の `each_slice(N) { ... }`（ブロックが Hash の値を書き換えてよい形、区切りの大きさを受け手の数で抑えたあと）**: 番地 `a` の
Hash（組の列 `es`）の `each_slice(N)`（`0 < N < 2^62`）は、区切りの大きさを `n`（組の数が `N` より少なければその数、ほかは `N`）にして、
読む組の列 `F` を `n` 個ずつに区切った新しい配列を順に渡す（`assocSliceR F n h.length`）。呼ぶ側の不変条件は、組を読むときの Hash の組が
`F` のとおりであることを約束する（`hashSliceRead`）。ほかは `hash_each_cons_stopsETXSG` と同じ。`hash_each_slice_mutL` を
`ChunkStopsETXSG` の形にしたもの。 -/
theorem hash_each_slice_stopsETXSG_lim {B X : Prop} {W : Nat → Prop} {ms : Methods} {k n N a : Nat}
    {es F : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Hash#each_slice&") (hN : 0 < N) (hN' : N < 2 ^ 62)
    (hnN : n = if 0 < es.length ∧ es.length < N then es.length else N) (hfuel : F.length < c.fuel)
    (hlen : es.length = F.length) (haW : W a) (hWt : ∀ j, h.length ≤ j → ¬ W j) (hh : hashGet h a = some (es, d, m)) :
    ChunkStopsETXSG B X W (· = a) (HashShape a) (HashCntOnly a) (hashSliceRead a F n)
      (fun y s => table ms (k + 3) (blockName "Hash#each_slice") [.ref "Hash" a, .int N] { c with blk := some y } s)
      (fun _ => True) h (sliceLen F.length n) (assocSliceR F n h.length) := by
  intro Y st J Q _ hst hsr hJe hJT hQT hG hJ0 hY
  have hn : 0 < n := by split at hnN <;> omega
  obtain ⟨es1, hha, hl1⟩ := hsr es d m hh
  have hal : a < h.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  have hsl : a < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hha)).1
  have hnN1 : n = if 0 < es1.length ∧ es1.length < N then es1.length else N := by rw [hl1]; exact hnN
  let Sh : Nat → Heap → Prop := fun c0 H => ∃ es', hashGet H a = some (es', d, c0) ∧ es'.length = es.length
  have hshape : ∀ c0 H H', Sh c0 H → HashShape a H H' → Sh c0 H' := fun c0 H H' ⟨es2, hg2, hl2⟩ hs => by
    obtain ⟨es3, hg3, hl3⟩ := hs _ _ _ hg2
    exact ⟨es3, hg3, hl3.trans hl2⟩
  let J' : Nat → St → Prop := fun i s => J i s ∧
    (i ≤ F.length / n → HeapUpd W h s.heap ∧ Sh (m + 1) s.heap) ∧ (F.length / n < i → HeapUpd W h s.heap ∧ Sh m s.heap)
  let Q' : Error → St → Prop := fun e s => Q e s ∧
    (B → ∀ d0 w, e = .brkOut d0 w → HeapUpd W h s.heap ∧ Sh (m + 1) s.heap) ∧
    (X → ∀ cl m0 rv, e = .exc cl m0 rv → HeapUpd W h s.heap ∧ Sh (m + 1) s.heap)
  let Ql : Error → St → Prop := fun e s => Q e s ∧
    (B → ∀ d0 w, e = .brkOut d0 w → HeapUpd W h s.heap ∧ HashShape a h s.heap) ∧
    (X → ∀ cl m0 rv, e = .exc cl m0 rv → HeapUpd W h s.heap ∧ HashShape a h s.heap)
  obtain ⟨hcnt, hset⟩ := hashCntOnly_set hha hsl
  obtain ⟨r, s', hrun, hcase⟩ := hash_each_slice_mutL (F := F) (k := k) (c := c) hms hN hN' hnN1 hfuel (hl1.trans hlen) hal hWt
    Y st J' Q' Ql hst hha
    (fun i s e hJ => ⟨hJe i s e hJ.1, hJ.2.1, hJ.2.2⟩)
    (fun i s t hJ => ⟨hJT i s _ hJ.1 (HeapUpd.append _ _ _) (hashCntOnly_append _),
      fun hi => ⟨(hJ.2.1 hi).1.trans (HeapUpd.append _ _ _),
        let ⟨es2, hg2, hl2⟩ := (hJ.2.1 hi).2; ⟨es2, hashGet_append_left hg2, hl2⟩⟩,
      fun hi => ⟨(hJ.2.2 hi).1.trans (HeapUpd.append _ _ _),
        let ⟨es2, hg2, hl2⟩ := (hJ.2.2 hi).2; ⟨es2, hashGet_append_left hg2, hl2⟩⟩⟩)
    ⟨by simpa using hJT 0 st _ hJ0 (HeapUpd.set (W := fun x => x = a) rfl _) hcnt,
      fun _ => ⟨hst.trans (HeapUpd.set haW _), ⟨es1, hset, hl1⟩⟩, fun h => absurd h (Nat.not_lt_zero _)⟩
    (fun i hi s hJ => by
      obtain ⟨es', d', m', hg, hi'⟩ := hG _ s hJ.1 i hi rfl
      obtain ⟨es2, hg2, hl2⟩ := (hJ.2.1 (Nat.div_le_div_right (Nat.le_of_lt hi))).2
      rw [hg2, Option.some.injEq, Prod.mk.injEq] at hg
      obtain ⟨rfl, -, -⟩ := hg
      exact ⟨es2, d, m + 1, hg2, hl2.trans hlen, hi'⟩)
    (by
      intro j hj s v ⟨hJ, hJa, _⟩ hu2 hR
      obtain ⟨hu, hS⟩ := hJa (Nat.le_of_lt hj)
      have hjl : j < sliceLen F.length n := by
        have h1 := (Nat.le_div_iff_mul_le hn).1 (show j + 1 ≤ F.length / n by omega)
        rw [Nat.succ_mul] at h1
        exact (lt_sliceLen_iff hn).2 (by omega)
      rcases hY j hjl s v hJ hu2 hR with ⟨v', s', a1, a2, a3, a4, a5⟩ | ⟨d0, w0, s', a1, a2, hB, a3⟩ |
          ⟨cl, m0, rv, s', a1, hX, a3⟩
      · exact .inl ⟨v', s', a1, a2, a3, a5, fun _ => ⟨hu.trans a3, hshape _ _ _ hS a4⟩, fun h => absurd h (by omega)⟩
      · exact .inr (.inl ⟨d0, w0, s', a1, a2, fun E => ⟨a3 E, fun hb _ _ _ =>
          ⟨hu.trans (hB hb).1, hshape _ _ _ hS (hB hb).2⟩, fun _ _ _ _ h => by cases h⟩⟩)
      · exact .inr (.inr ⟨cl, m0, rv, s', a1, fun E => ⟨a3 E, (fun _ _ _ h => by cases h), fun hx _ _ _ _ =>
          ⟨hu.trans (hX hx).1, hshape _ _ _ hS (hX hx).2⟩⟩⟩))
    (by
      intro hpos s v ⟨hJ, hJa, _⟩ _ hR
      obtain ⟨hu, es2, hg, hl2⟩ := hJa (Nat.le_refl _)
      obtain ⟨hb2, hb1, -⟩ := hashIterSet_upd (f := (· - 1)) (a := a) (s := s)
      have hsl' : a < s.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg)).1
      have hHs : (hashIterSet (· - 1) a s).heap = s.heap.set a (.hash es2 d m) := by
        rw [hashIterSet_heap (heap_of_hashGet hg)]; rfl
      have hUs : HeapUpd W h (hashIterSet (· - 1) a s).heap := by
        rw [hHs]; exact hu.trans (HeapUpd.set haW _)
      have hgs : hashGet (hashIterSet (· - 1) a s).heap a = some (es2, d, m) := by
        rw [hHs]; exact hashGet_of_eq (List.getElem?_set_self hsl')
      have hJs : J (F.length / n) (hashIterSet (· - 1) a s) := by
        rw [hb1]; exact hJT _ _ _ hJ hb2 (hashCntOnly_iterSet _ a s)
      have hlt : F.length / n < sliceLen F.length n := by rw [sliceLen_of_ndvd hn (by omega)]; omega
      have hS0 : Sh m (hashIterSet (· - 1) a s).heap := ⟨es2, hgs, hl2⟩
      rcases hY _ hlt _ v hJs (hUs.mono fun _ h => .inl h) hR with
        ⟨v', s3, a1, a2, a3, a4, a5⟩ | ⟨d0, w0, s3, a1, -, hB, a3⟩ | ⟨cl, m0, rv, s3, a1, hX, a3⟩
      · refine .inl ⟨v', s3, a1, by rw [a2, hb1], a5, fun h => absurd h (by omega),
          fun _ => ⟨hUs.trans a3, hshape _ _ _ hS0 a4⟩⟩
      · exact .inr (.inl ⟨d0, w0, s3, a1, fun E => ⟨a3 E, fun hb _ _ _ =>
          ⟨hUs.trans (hB hb).1, let ⟨e3, g3, l3⟩ := hshape _ _ _ hS0 (hB hb).2; hashShape_of hh g3 l3⟩,
          fun _ _ _ _ h => by cases h⟩⟩)
      · exact .inr (.inr ⟨cl, m0, rv, s3, a1, fun E => ⟨a3 E, (fun _ _ _ h => by cases h), fun hx _ _ _ _ =>
          ⟨hUs.trans (hX hx).1, let ⟨e3, g3, l3⟩ := hshape _ _ _ hS0 (hX hx).2; hashShape_of hh g3 l3⟩⟩⟩))
  refine ⟨r, s', hrun, ?_⟩
  rcases hcase with ⟨v', s1, hr, henv, hdiv, hndiv⟩ | ⟨e, s1, hr, ⟨hQ, hB, hX⟩, rfl⟩ | ⟨e, s1, hr, ⟨hQ, hB, hX⟩, rfl⟩
  · by_cases hz : F.length % n = 0
    · obtain ⟨⟨hJ, hJa, _⟩, rfl⟩ := hdiv hz
      obtain ⟨hu, es2, hg, hl2⟩ := hJa (Nat.le_refl _)
      obtain ⟨hb2, hb1, -⟩ := hashIterSet_upd (f := (· - 1)) (a := a) (s := s1)
      have hres := hashShape_restore hh haW hu hg hl2
      rw [sliceLen_of_dvd hn hz]
      refine .inl ⟨v', hr, henv, hres.1, hres.2, ?_⟩
      rw [hb1]; exact hJe _ _ _ (hJT _ _ _ hJ hb2 (hashCntOnly_iterSet _ a s1))
    · obtain ⟨⟨hJ, _, hJb⟩, rfl⟩ := hndiv (Nat.pos_of_ne_zero hz)
      obtain ⟨hu, es2, hg, hl2⟩ := hJb (Nat.lt_succ_self _)
      rw [sliceLen_of_ndvd hn hz]
      exact .inl ⟨v', hr, henv, hu, hashShape_of hh hg hl2, hJe _ _ _ hJ⟩
  · obtain ⟨hb2, hb1, hb3⟩ := hashIterSet_upd (f := (· - 1)) (a := a) (s := s1)
    have htr := hashCntOnly_iterSet (· - 1) a s1
    refine .inr ⟨e, hr, by rw [hb1]; exact hQT _ _ _ hQ hb2 htr hb3, fun hb d0 w he => ?_, fun hx cl m0 rv he => ?_⟩
    · obtain ⟨hu, es2, hg2, hl2⟩ := hB hb d0 w he
      exact hashShape_restore hh haW hu hg2 hl2
    · obtain ⟨hu, es2, hg2, hl2⟩ := hX hx cl m0 rv he
      exact hashShape_restore hh haW hu hg2 hl2
  · exact .inr ⟨e, hr, hQ, hB, hX⟩

/-- **Hash の `each_slice(n) { ... }`（ブロックが Hash の値を書き換えてよい形）**: `hash_each_slice_stopsETXSG_lim` を引数の `n` で
言い直したもの。区切りは `n` 個ずつ（最後は残りの数）、読む組の約束は `j / n` 個の区切りを渡したあと。 -/
theorem hash_each_slice_stopsETXSG {B X : Prop} {W : Nat → Prop} {ms : Methods} {k n a : Nat} {es F : List (Value × Value)}
    {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Hash#each_slice&") (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : F.length < c.fuel)
    (hlen : es.length = F.length) (haW : W a) (hWt : ∀ j, h.length ≤ j → ¬ W j) (hh : hashGet h a = some (es, d, m)) :
    ChunkStopsETXSG B X W (· = a) (HashShape a) (HashCntOnly a) (hashSliceRead a F n)
      (fun y s => table ms (k + 3) (blockName "Hash#each_slice") [.ref "Hash" a, .int n] { c with blk := some y } s)
      (fun _ => True) h (sliceLen F.length n) (assocSliceR F n h.length) := by
  by_cases hc : 0 < es.length ∧ es.length < n
  · have hl := hash_each_slice_stopsETXSG_lim (B := B) (X := X) (k := k) (c := c) (n := es.length) (N := n) (F := F) hms hn hn'
      (by simp [hc]) hfuel hlen haW hWt hh
    have hc' : 0 < F.length ∧ F.length < n := by omega
    rw [← hlen, sliceLen_one hc.1 (Nat.le_refl _), ← sliceLen_one hc.1 (Nat.le_of_lt hc.2), hlen] at hl
    refine chunkStopsETXSG_mono_G (fun i H hr j hj hji => hr j hj ?_)
      (chunkStopsETXSG_mono_R_lt (fun i hi H v hr => ?_) hl)
    · rw [Nat.div_eq_of_lt hj] at hji
      rw [← hji]; exact Nat.div_eq_of_lt (by omega)
    · rw [sliceLen_one hc'.1 (Nat.le_of_lt hc'.2)] at hi
      obtain rfl : i = 0 := by omega
      obtain ⟨q, ps, hv, hq, hgq, hpl, hp⟩ := hr
      exact ⟨q, ps, hv, hq, hgq, by rw [hpl]; simp; omega, fun t ht => by simpa using hp t ht⟩
  · exact hash_each_slice_stopsETXSG_lim (k := k) (c := c) (n := n) (N := n) hms hn hn' (by simp [hc]) hfuel hlen haW hWt hh

/-- **Hash の `each_cons(n)` の Enumerator の `%each_pack`（ブロックが Hash の値を書き換えてよい形）**: 番地 `b` の Enumerator が
番地 `a` の Hash の `each_cons(n)` を覚えていれば、その `%each_pack` は `hash_each_cons_stopsETXSG` と同じ形で窓を渡す。 -/
theorem hash_cons_enumr_chunkStopsETXSG {B X : Prop} {W : Nat → Prop} {ms : Methods} {k b a n : Nat} {fs : List (String × Value)}
    {es F : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Hash#each_cons&") (hbW : ¬ W b) (haW : W a)
    (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Hash" a)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hh : hashGet h a = some (es, d, m)) (hlen : es.length = F.length) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : F.length < c.fuel) :
    ChunkStopsETXSG B X W (· = a) (HashShape a) (HashCntOnly a) (hashConsRead a F n)
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b] { c with blk := some y } s)
      (fun _ => True) h (F.length + 1 - n) (assocConsR F n h.length) :=
  chunkStopsETXSG_layer (ls := [enumX, enumY]) (table ms (k + 3)) c
    (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v)
    (hash_each_cons_stopsETXSG (k := k) hms1 hn hn' hfuel hlen haW hWt hh)
    (fun Y st _ hst => hash_cons_pack_unfold hms0 (hst.fieldsGet hbW hf) hrecv hmeth harg) ⟨rfl, rfl, by simp [enumX, enumY]⟩

/-- **Hash の `each_slice(n)` の Enumerator の `%each_pack`（ブロックが Hash の値を書き換えてよい形）**: `hash_cons_enumr_chunkStopsETXSG`
の `each_slice` 版。 -/
theorem hash_slice_enumr_chunkStopsETXSG {B X : Prop} {W : Nat → Prop} {ms : Methods} {k b a n : Nat} {fs : List (String × Value)}
    {es F : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Hash#each_slice&") (hbW : ¬ W b) (haW : W a)
    (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Hash" a)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_slice") (harg : Env.lookup fs enumrArg = .int n)
    (hh : hashGet h a = some (es, d, m)) (hlen : es.length = F.length) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : F.length < c.fuel) :
    ChunkStopsETXSG B X W (· = a) (HashShape a) (HashCntOnly a) (hashSliceRead a F n)
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b] { c with blk := some y } s)
      (fun _ => True) h (sliceLen F.length n) (assocSliceR F n h.length) :=
  chunkStopsETXSG_layer (ls := [enumX, enumY]) (table ms (k + 3)) c
    (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v)
    (hash_each_slice_stopsETXSG (k := k) hms1 hn hn' hfuel hlen haW hWt hh)
    (fun Y st _ hst => hash_slice_pack_unfold hms0 (hst.fieldsGet hbW hf) hrecv hmeth harg) ⟨rfl, rfl, by simp [enumX, enumY]⟩

end SpinelSem
