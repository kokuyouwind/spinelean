import SpinelSem.ChunkKeyLemmas
import SpinelSem.ChunkTakeWhileLemmas

/-!
# 段階72: キーが Symbol・nil・`:_separator`・`:_alone` の `chunk` の Enumerator の `partition`・`drop_while`・`take_while`

docs/decisions/2026-12-03-chunk-key-while.md。段階70（`ChunkKeyLemmas.lean`）は、`chunk` のブロックが Symbol・nil・特別な Symbol
（`ChunkKey`）を返す場合の `each`・`to_a`・`select`・`reject`・`map` の一般の仕様を、区切りのモデル `chunkRunsK` で述べた。
`partition`（段階66）・`drop_while`（段階68）・`take_while`（段階69）の `chunk` の場合は、キーを Integer・true / false・String
（`PlainKey`）に限ったままだったので、ここで `ChunkKey` に広げる。`%each_pack` の仕様（`enumr_chunk_packPK`・`enumr_chunk_packK`・
`enumr_chunk_packSK`）は `ChunkEachLemmas.lean` にある。

- `enumr_chunk_partitionK`・`enumr_chunk_partition_selK`: `partition`
- `enumr_chunk_drop_whileK`: `drop_while`
- `enumr_chunk_take_whileK`: `take_while`

区切りのキーで中身の性質を言うための補題 `chunkRunsK_mem`（区切りの中の要素は、その区切りのキーを返した要素）は
`ChunkRunLemmas.lean` にある。

段階66・68・69 の `PlainKey` の定理は消さずに残す（主張は変えていない）。
-/

namespace SpinelSem

set_option linter.unusedSimpArgs false

/-! ## `partition` -/

/-- **`chunk` の Enumerator の `partition`（キーに `ChunkKey` を許す形）**: 区切り `[キー, 要素の配列]`（`chunkRunsK`）を順に
ブロックに渡し、ブロックの値が truthy な区切りとそうでない区切りに分けた2つの配列の組を返す。 -/
theorem enumr_chunk_partitionK {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value}
    (hms : NoDef ms "Enumerator#partition&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hck : ∀ v ∈ ks, ChunkKey v)
    (Y : Blk) (st : St) (J : Nat → List Value → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i ts fs s (e : Env), J i ts fs s → J i ts fs { s with env := e })
    (hJh : ∀ i ts fs s (t : Heap), J i ts fs s → J i ts fs { s with heap := s.heap ++ t })
    (hJq : ∀ i ts fs s j (o : HeapObj), PartW h j → J i ts fs s → J i ts fs { s with heap := s.heap.set j o })
    (hJ0 : J 0 [] [] st)
    (hY : ∀ i (_ : i < (chunkRunsK (ks.zip ys)).length) ts fs s v, J i ts fs s →
      HeapUpd (fun j => h.length ≤ j) h s.heap → h.length + 1 < s.heap.length →
      runRF (h.length + 2) (chunkRunsK (ks.zip ys)) i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        J (i + 1) (if v'.truthy then ts ++ [v] else ts) (if v'.truthy then fs else fs ++ [v]) s') :
    ∃ p ts fs s', table ms (k + 5) (blockName "Enumerator#partition") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" p), s') ∧
      s'.env = st.env ∧ h.length + 2 ≤ p ∧
      arrGet s'.heap p = some [.ref "Array" (h.length + 1), .ref "Array" h.length] ∧
      arrGet s'.heap (h.length + 1) = some ts ∧ arrGet s'.heap h.length = some fs ∧
      ts.length + fs.length = (chunkRunsK (ks.zip ys)).length ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ J (chunkRunsK (ks.zip ys)).length ts fs s' :=
  enumr_partition_yieldsW hms (enumr_chunk_packPK (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hlen hfuel hkey hck)
    Y st J hst hJe hJh hJq hJ0 hY

/-- **`chunk` の Enumerator の `partition`（キーに `ChunkKey` を許し、区切りで読む形）**: ブロックの値が truthy かどうかが区切りごとに
`sel` で決まるなら、結果の組の1つ目は区切り（`chunkRunsK`）のうち `sel` が true のもの、2つ目は false のものを順に並べた配列。 -/
theorem enumr_chunk_partition_selK {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value} {sel : Value × List Value → Bool}
    (hms : NoDef ms "Enumerator#partition&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hck : ∀ v ∈ ks, ChunkKey v)
    (Y : Blk) (st : St) (I : St → Prop) (hst : st.heap = h)
    (hIe : ∀ s (e : Env), I s → I { s with env := e })
    (hIh : ∀ s (t : Heap), I s → I { s with heap := s.heap ++ t })
    (hIq : ∀ s j (o : HeapObj), PartW h j → I s → I { s with heap := s.heap.set j o })
    (hI0 : I st)
    (hY : ∀ i (hi : i < (chunkRunsK (ks.zip ys)).length) s v, I s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length + 1 < s.heap.length → runRF (h.length + 2) (chunkRunsK (ks.zip ys)) i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ I s' ∧
        v'.truthy = sel (chunkRunsK (ks.zip ys))[i]) :
    ∃ q ts fs s', table ms (k + 5) (blockName "Enumerator#partition") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" q), s') ∧
      s'.env = st.env ∧ I s' ∧ h.length + 2 ≤ q ∧
      arrGet s'.heap q = some [.ref "Array" (h.length + 1), .ref "Array" h.length] ∧
      arrGet s'.heap (h.length + 1) = some ts ∧ arrGet s'.heap h.length = some fs ∧
      RunsAtF (h.length + 2) s'.heap ts ((chunkRunsK (ks.zip ys)).filter sel) ∧
      RunsAtF (h.length + 2) s'.heap fs ((chunkRunsK (ks.zip ys)).filter (fun r => !sel r)) ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap := by
  obtain ⟨q, ts, fs', s', hrun, he, hq, hpa, hta, hfa, -, hu, hI, hT, hF⟩ := enumr_chunk_partitionK (k := k) hms hms0
    hms1 hms2 hf hrecv hmeth hw ha hlen hfuel hkey hck Y st
    (fun i ts fs s => I s ∧ RunsAtF (h.length + 2) s.heap ts (((chunkRunsK (ks.zip ys)).take i).filter sel) ∧
      RunsAtF (h.length + 2) s.heap fs (((chunkRunsK (ks.zip ys)).take i).filter (fun r => !sel r))) hst
    (fun _ _ _ _ e ⟨hi, h1, h2⟩ => ⟨hIe _ e hi, h1, h2⟩)
    (fun _ _ _ _ t ⟨hi, h1, h2⟩ => ⟨hIh _ t hi, h1.append t, h2.append t⟩)
    (fun _ _ _ _ j o hj ⟨hi, h1, h2⟩ => ⟨hIq _ j o hj hi, h1.set_lt (by rcases hj with hj | hj <;> omega) o,
      h2.set_lt (by rcases hj with hj | hj <;> omega) o⟩)
    ⟨hI0, by simp [RunsAtF], by simp [RunsAtF]⟩ (by
      intro i hi ts fs s v ⟨hIs, h1, h2⟩ hus hlt hv
      obtain ⟨v', s', hy, he, ⟨t, ht⟩, hI', hg⟩ := hY i hi s v hIs hus hlt hv
      refine ⟨v', s', hy, he, ⟨t, ht⟩, ?_⟩
      have hi2 : i < (chunkRunsK (ks.zip ys)).length := hi
      rw [hg]
      refine ⟨hI', ?_, ?_⟩ <;> rw [ht, List.take_add_one, List.getElem?_eq_getElem hi2, Option.toList_some, List.filter_append]
      · by_cases hgi : sel (chunkRunsK (ks.zip ys))[i] = true
        · simp only [hgi, ite_true, List.filter_cons, List.filter_nil]
          exact (h1.snoc hv).append t
        · simp only [hgi, List.filter_cons, List.filter_nil]
          simpa using h1.append t
      · by_cases hgi : sel (chunkRunsK (ks.zip ys))[i] = true
        · simp only [hgi, List.filter_cons, List.filter_nil]
          simpa using h2.append t
        · simp only [hgi, List.filter_cons, List.filter_nil]
          simpa using (h2.snoc hv).append t)
  refine ⟨q, ts, fs', s', hrun, he, hI, hq, hpa, hta, hfa, ?_, ?_, hu⟩
  · rwa [List.take_of_length_le (Nat.le_refl _)] at hT
  · rwa [List.take_of_length_le (Nat.le_refl _)] at hF

/-! ## `drop_while` -/

/-- **`chunk` の Enumerator の `drop_while`（キーに `ChunkKey` を許す形）**: 区切り `[キー, 要素の配列]`（`chunkRunsK`）のうち、
ブロックの値の真偽 `sel`（区切りごとに決まる）が truthy なあいだの先頭を捨て、残りの区切りを順に並べた新しい配列を返す。 -/
theorem enumr_chunk_drop_whileK {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value} {sel : Value × List Value → Bool}
    (hms : NoDef ms "Enumerator#drop_while&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hck : ∀ v ∈ ks, ChunkKey v)
    (Y : Blk) (st : St) (I : St → Prop) (hst : st.heap = h)
    (hIe : ∀ s (e : Env), I s → I { s with env := e })
    (hIh : ∀ s (t : Heap), I s → I { s with heap := s.heap ++ t })
    (hIq : ∀ s (o : HeapObj), I s → I { s with heap := s.heap.set h.length o })
    (hI0 : I st)
    (hY : ∀ i (hi : i < (chunkRunsK (ks.zip ys)).length) s v, I s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → runRF (h.length + 1) (chunkRunsK (ks.zip ys)) i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ I s' ∧
        v'.truthy = sel (chunkRunsK (ks.zip ys))[i]) :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#drop_while") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ I s' ∧ arrGet s'.heap h.length = some vs ∧
      RunsAtF (h.length + 1) s'.heap vs ((chunkRunsK (ks.zip ys)).dropWhile sel) ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap :=
  enumr_drop_while_sel _ sel (RunsAtF (h.length + 1)) hms
    (enumr_chunk_packK (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hlen hfuel hkey hck)
    (fun _ _ _ t hr => hr.append t) (fun _ _ _ o hr => hr.set_lt (by omega) o) (fun _ => by simp [RunsAtF])
    (fun _ _ _ _ _ _ hr hv => hr.snoc hv) Y st I hst hIe hIh hIq hI0 hY

/-! ## `take_while` -/

/-- **`chunk` の Enumerator の `take_while`**: 区切り `[キー, 要素の配列]` を順にブロックに渡し、ブロックの値の真偽 `sel`
（区切りごとに決まる）が truthy なあいだの区切りを集め、truthy でない区切りが来たらそこで止めた新しい配列を返す
（`(chunkRunsK (ks.zip ys)).takeWhile sel`）。中身の配列は呼び出しの中で新しく作ったもの。 -/
theorem enumr_chunk_take_whileK {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value} {sel : Value × List Value → Bool}
    (hms : NoDef ms "Enumerator#take_while&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hck : ∀ v ∈ ks, ChunkKey v)
    (Y : Blk) (st : St) (I : St → Prop) (hst : st.heap = h)
    (hIe : ∀ s (e : Env), I s → I { s with env := e })
    (hIh : ∀ s (t : Heap), I s → I { s with heap := s.heap ++ t })
    (hIq : ∀ s (o : HeapObj), I s → I { s with heap := s.heap.set h.length o })
    (hI0 : I st)
    (hY : ∀ i (hi : i < (chunkRunsK (ks.zip ys)).length) s v, I s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → runRF (h.length + 1) (chunkRunsK (ks.zip ys)) i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.frames.length = s.frames.length ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        I s' ∧ v'.truthy = sel (chunkRunsK (ks.zip ys))[i]) :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#take_while") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ I s' ∧ arrGet s'.heap h.length = some vs ∧
      RunsAtF (h.length + 1) s'.heap vs ((chunkRunsK (ks.zip ys)).takeWhile sel) ∧ HeapUpd (fun j => h.length ≤ j) h s'.heap :=
  enumr_take_while_sel _ sel (RunsAtF (h.length + 1)) hms
    (enumr_chunk_packSK (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hlen hfuel hkey hck)
    (fun _ _ _ t hr => hr.append t) (fun _ _ _ o hr => hr.set_lt (by omega) o) (fun _ => by simp [RunsAtF])
    (fun _ _ _ _ _ _ hr hv => hr.snoc hv) Y st I hst hIe hIh hIq hI0 hY


end SpinelSem
