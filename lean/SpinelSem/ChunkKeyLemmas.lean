import SpinelSem.EnumrSelectLemmas

/-!
# 段階70: `chunk` のブロックが Symbol・nil・特別な Symbol を返す場合

docs/decisions/2026-12-03-chunk-keys.md。CRuby の `chunk`（enum.c の `chunk_ii`）は、ブロックの値（キー）が

- nil か `:_separator` なら、その要素を捨てる（ためている区切りがあれば、そこで区切りを閉じる）
- `:_alone` なら、その要素だけの区切り `[:_alone, [x]]` を作る（ためている区切りは先に閉じる）
- ほかの `_` で始まる Symbol なら RuntimeError
- それ以外なら、ふつうのキーとして、同じキー（`==`）が続くあいだ同じ区切りに入れる

と扱う。意味論（`enumChunkE`・`enumChunkPE`）は段階50 からこの手順どおりだが、段階60〜69 の一般の仕様はキーを
Integer・true / false・String（`PlainKey`）に限っていた。段階70 でそれを広げた。特別な値を含むキーの区切りのモデル `chunkRunsK` と
キーの種類（`NormKey`・`ChunkKey`）は `ChunkModel.lean`、中心の繰り返しと受け渡しの段の一般の仕様（`arr_chunk_p_stopsK`・
`enumr_chunk_packK` など）は `ChunkPLemmas.lean`・`ChunkEachLemmas.lean`、区切りの中身の性質（`chunkRunsK_flatten`・
`chunkRunsK_key_not_drop`・`chunkRunsK_ne_nil`・`chunkRunsK_alone`）は `ChunkRunLemmas.lean` にある。ここには次を置く。

- `enumr_chunk_to_aK`・`enumr_chunk_selectK`・`enumr_chunk_rejectK`・`enumr_chunk_mapK`: キーが `ChunkKey` の `chunk` の Enumerator の
  `to_a`・`select`・`reject`・`map`
-/

namespace SpinelSem

set_option linter.unusedSimpArgs false

/-! ### `to_a`・`select`・`reject`・`map`（キーに `ChunkKey` を許す形） -/

/-- 段階70: `enumr_chunk_to_a` の、キーに Symbol・nil・`:_separator`・`:_alone`（`ChunkKey`）を許す形。区切りは `chunkRunsK`。 -/
theorem enumr_chunk_to_aK {ms : Methods} {k a w b p : Nat} {f : String} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value}
    (htgt : builtinEnumTarget? ("Enumerator#" ++ f) = some (enumMethod "Enumerator" f [] [] enumrToABody, false))
    (hms : NoDef ms ("Enumerator#" ++ f)) (hpc : ¬ ("Enumerator#" ++ f) = procCallName)
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hck : ∀ v ∈ ks, ChunkKey v) (st : St) (hst : st.heap = h) :
    ∃ vs s', table ms (k + 5) ("Enumerator#" ++ f) [.ref "Enumerator" a] c st = (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ s'.out = st.out ∧ arrGet s'.heap h.length = some vs ∧
      RunsAtF (h.length + 1) s'.heap vs (chunkRunsK (ks.zip ys)) ∧ HeapUpd (fun j => h.length ≤ j) h s'.heap := by
  have hpack := enumr_chunk_packK (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hlen hfuel hkey hck
  obtain ⟨vs, s', hrun, he, hvl, hva, hu, ho, hR⟩ := enumr_to_a_yieldsW htgt hms hpc hpack st
    (fun i vs s => s.out = st.out ∧ RunsAtF (h.length + 1) s.heap vs ((chunkRunsK (ks.zip ys)).take i)) hst
    (fun _ _ _ _ h => h) (fun _ _ _ t ⟨ho, hr⟩ => ⟨ho, hr.append t⟩) (fun _ _ _ o ⟨ho, hr⟩ => ⟨ho, hr.set_lt (by omega) o⟩)
    ⟨rfl, by simp [RunsAtF]⟩ (fun i hi vs s v ⟨ho, hr⟩ _ _ hv => ⟨ho, by rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]; exact hr.snoc hv⟩)
  refine ⟨vs, s', hrun, he, ho, hva, ?_, hu⟩
  rwa [List.take_of_length_le (Nat.le_refl _)] at hR


/-- 段階70: `enumr_chunk_select` の、キーに Symbol・nil・`:_separator`・`:_alone`（`ChunkKey`）を許す形。区切りは `chunkRunsK`。 -/
theorem enumr_chunk_selectK {ms : Methods} {k a w b p : Nat} {f : String} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value} {g : Value × List Value → Bool}
    (htgt : builtinEnumTarget? (blockName ("Enumerator#" ++ f)) = some (enumMethod "Enumerator" f [] [] (enumrSelBody f), true))
    (hms : NoDef ms (blockName ("Enumerator#" ++ f))) (hpc : ¬ blockName ("Enumerator#" ++ f) = procCallName)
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
        v'.truthy = g (chunkRunsK (ks.zip ys))[i]) :
    ∃ vs s', table ms (k + 5) (blockName ("Enumerator#" ++ f)) [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ I s' ∧ arrGet s'.heap h.length = some vs ∧
      RunsAtF (h.length + 1) s'.heap vs ((chunkRunsK (ks.zip ys)).filter g) ∧ HeapUpd (fun j => h.length ≤ j) h s'.heap := by
  have hpack := enumr_chunk_packK (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hlen hfuel hkey hck
  obtain ⟨vs, s', hrun, he, -, hva, hu, hI, hR⟩ := enumr_select_yieldsW htgt hms hpc hpack Y st
    (fun i vs s => I s ∧ RunsAtF (h.length + 1) s.heap vs (((chunkRunsK (ks.zip ys)).take i).filter g)) hst
    (fun _ _ _ e ⟨hi, hr⟩ => ⟨hIe _ e hi, hr⟩) (fun _ _ _ t ⟨hi, hr⟩ => ⟨hIh _ t hi, hr.append t⟩)
    (fun _ _ _ o ⟨hi, hr⟩ => ⟨hIq _ o hi, hr.set_lt (by omega) o⟩)
    ⟨hI0, by simp [RunsAtF]⟩ (by
      intro i hi vs s v ⟨hIs, hr⟩ hus hlt hv
      obtain ⟨v', s', hy, he, ⟨t, ht⟩, hI', hg⟩ := hY i hi s v hIs hus hlt hv
      refine ⟨v', s', hy, he, ⟨t, ht⟩, hI', ?_⟩
      have hi2 : i < (chunkRunsK (ks.zip ys)).length := hi
      rw [ht, List.take_add_one, List.getElem?_eq_getElem hi2, Option.toList_some, List.filter_append]
      rw [hg]
      by_cases hgi : g (chunkRunsK (ks.zip ys))[i] = true
      · simp only [hgi, ite_true, List.filter_cons, List.filter_nil]
        exact (hr.snoc hv).append t
      · simp only [hgi, List.filter_cons, List.filter_nil]
        simpa using hr.append t)
  refine ⟨vs, s', hrun, he, hI, hva, ?_, hu⟩
  rwa [List.take_of_length_le (Nat.le_refl _)] at hR


/-- 段階70: `enumr_chunk_reject` の、キーに Symbol・nil・`:_separator`・`:_alone`（`ChunkKey`）を許す形。区切りは `chunkRunsK`。 -/
theorem enumr_chunk_rejectK {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value} {g : Value × List Value → Bool}
    (hms : NoDef ms "Enumerator#reject&")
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
        v'.truthy = g (chunkRunsK (ks.zip ys))[i]) :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#reject") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ I s' ∧ arrGet s'.heap h.length = some vs ∧
      RunsAtF (h.length + 1) s'.heap vs ((chunkRunsK (ks.zip ys)).filter (fun r => !g r)) ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap := by
  have hpack := enumr_chunk_packK (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hlen hfuel hkey hck
  obtain ⟨vs, s', hrun, he, -, hva, hu, hI, hR⟩ := enumr_reject_yieldsW hms hpack Y st
    (fun i vs s => I s ∧ RunsAtF (h.length + 1) s.heap vs (((chunkRunsK (ks.zip ys)).take i).filter (fun r => !g r))) hst
    (fun _ _ _ e ⟨hi, hr⟩ => ⟨hIe _ e hi, hr⟩) (fun _ _ _ t ⟨hi, hr⟩ => ⟨hIh _ t hi, hr.append t⟩)
    (fun _ _ _ o ⟨hi, hr⟩ => ⟨hIq _ o hi, hr.set_lt (by omega) o⟩)
    ⟨hI0, by simp [RunsAtF]⟩ (by
      intro i hi vs s v ⟨hIs, hr⟩ hus hlt hv
      obtain ⟨v', s', hy, he, ⟨t, ht⟩, hI', hg⟩ := hY i hi s v hIs hus hlt hv
      refine ⟨v', s', hy, he, ⟨t, ht⟩, hI', ?_⟩
      have hi2 : i < (chunkRunsK (ks.zip ys)).length := hi
      rw [ht, List.take_add_one, List.getElem?_eq_getElem hi2, Option.toList_some, List.filter_append]
      rw [hg]
      by_cases hgi : g (chunkRunsK (ks.zip ys))[i] = true
      · simp only [hgi, ite_true, List.filter_cons, List.filter_nil, Bool.not_true]
        simpa using hr.append t
      · simp only [hgi, List.filter_cons, List.filter_nil]
        simp at hgi
        simp only [hgi, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
        exact (hr.snoc hv).append t)
  refine ⟨vs, s', hrun, he, hI, hva, ?_, hu⟩
  rwa [List.take_of_length_le (Nat.le_refl _)] at hR


/-- 段階70: `enumr_chunk_map` の、キーに Symbol・nil・`:_separator`・`:_alone`（`ChunkKey`）を許す形。区切りは `chunkRunsK`。 -/
theorem enumr_chunk_mapK {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value}
    (hms : NoDef ms "Enumerator#map&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hck : ∀ v ∈ ks, ChunkKey v)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < (chunkRunsK (ks.zip ys)).length) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → runR (chunkRunsK (ks.zip ys)) i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) (vs ++ [v']) s') :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#map") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ vs.length = (chunkRunsK (ks.zip ys)).length ∧ arrGet s'.heap h.length = some vs ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ J (chunkRunsK (ks.zip ys)).length vs s' := by
  have hal : a < h.length := fieldsGet_lt hf
  have hwl : w < h.length := arrGet_lt hw
  have hbl : b < h.length := arrGet_lt ha
  have hpack := enumr_chunk_pack_yieldsWK (W := (· = h.length)) (k := k) (c := c) hms0 hms1 hms2
    (by omega) (by omega) (by omega) (fieldsGet_append_list hf _) hrecv hmeth (arrGet_append_list hw _)
    (arrGet_append_list ha _) hlen hfuel
    (fun i hi k' c' s hm hu => hkey i hi k' c' s hm (heapUpd_alloc_mono hu)) hck
  exact enumr_map_yieldsW hms hpack Y st J hst hJe hJh hJq hJ0 hY


end SpinelSem
