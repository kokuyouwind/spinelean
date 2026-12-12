import SpinelSem.EwoEnumrLemmas
import SpinelSem.HashSliceConsWiRevLemmas
import SpinelSem.HashSliceConsContentsLemmas

/-!
# Hash の `each_slice(n)`・`each_cons(n)` の Enumerator に重ねた `each_with_object(memo)` の Enumerator の `%each_pack`

docs/decisions/2026-12-12-hash-slice-cons-ewo.md。`h.each_slice(k).each_with_object(m)` の `%each_pack` は、中の Hash の
`each_slice(k)` の Enumerator の `%each_pack` の約束（`hash_slice_enumr_chunkStopsETX`。回しているあいだだけ Hash の番地 `a` を
書き換える）を `ewo_enumr_chunkStopsETXSG` に入れて出す。配列・Range の版（`arr_slice_ewo_chunkStopsE` など）と違い、
Hash の番地を一時的に書き換えるので `ChunkStopsETX`（`T` が Hash の番地）の形になる。

- `hash_slice_ewo_chunkStopsETX`・`hash_cons_ewo_chunkStopsETX`: `i` 番目に組の配列 `[区切り・窓, memo]` を渡す
- `assocSliceR_atL`・`assocConsR_atL`: `assocSliceR_at`・`assocConsR_at` に、区切り・窓と組の配列の番地が `L0` 以上であることを足した形
  （ブロックが memo を書き換えても、組の配列はそのままと言うのに使う）
-/

namespace SpinelSem

/-- **Hash の `each_slice(n)` の Enumerator に重ねた `each_with_object(g)` の Enumerator の `%each_pack`**: 番地 `b` の Enumerator が
番地 `a` の Hash（組の列 `es`）の `each_slice(n)`（`0 < n < 2^62`）を覚えていれば、番地 `a'` の `each_with_object(g)` の Enumerator の
`%each_pack` は `i` 番目に組 `[区切り, g]` を渡す。回しているあいだだけ Hash の番地を書き換える（`T`）。memo `g` が番地なら、その中身は
ブロックが書き換えてよい（`W` に入れてよい）。 -/
theorem hash_slice_ewo_chunkStopsETX {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a' b a n : Nat} {g : Value}
    {fs : List (String × Value)} {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hwo : NoDef ms "Enumerator#each_with_object&") (hms0 : NoDef ms "Enumerator#%each_pack&")
    (hms1 : NoDef ms "Hash#each_slice&") (hbW : ¬ W b) (haW : ¬ W a) (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Hash" a)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_slice") (harg : Env.lookup fs enumrArg = .int n)
    (hh : hashGet h a = some (es, d, m)) (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ChunkStopsETX B X W (· = a) (fun y st => table ms (k + 6) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a']
      { c with blk := some y } st)
      (fun st => EnumObj st.heap a' (.ref "Enumerator" b) (.sym "each_with_object") g ∧ True) h (sliceLen es.length n)
      (ewoRF (assocSliceR es n h.length) g h.length) :=
  chunkStopsETX_of_ETXSG (ewo_enumr_chunkStopsETXSG (Pb := fun _ => True) hms hwo
    (chunkStopsETXSG_of_ETX (hash_slice_enumr_chunkStopsETX hms0 hms1 hbW haW hWt hf hrecv hmeth harg hh hn hn' hfuel))
    assocSliceR_mono (fun _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ => trivial))

/-- **Hash の `each_cons(n)` の Enumerator に重ねた `each_with_object(g)` の Enumerator の `%each_pack`**:
`hash_slice_ewo_chunkStopsETX` の `each_cons` 版。`i` 番目に組 `[窓, g]` を渡す。 -/
theorem hash_cons_ewo_chunkStopsETX {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a' b a n : Nat} {g : Value}
    {fs : List (String × Value)} {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hwo : NoDef ms "Enumerator#each_with_object&") (hms0 : NoDef ms "Enumerator#%each_pack&")
    (hms1 : NoDef ms "Hash#each_cons&") (hbW : ¬ W b) (haW : ¬ W a) (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Hash" a)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hh : hashGet h a = some (es, d, m)) (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ChunkStopsETX B X W (· = a) (fun y st => table ms (k + 6) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a']
      { c with blk := some y } st)
      (fun st => EnumObj st.heap a' (.ref "Enumerator" b) (.sym "each_with_object") g ∧ True) h (es.length + 1 - n)
      (ewoRF (assocConsR es n h.length) g h.length) :=
  chunkStopsETX_of_ETXSG (ewo_enumr_chunkStopsETXSG (Pb := fun _ => True) hms hwo
    (chunkStopsETXSG_of_ETX (hash_cons_enumr_chunkStopsETX hms0 hms1 hbW haW hWt hf hrecv hmeth harg hh hn hn' hfuel))
    assocConsR_mono (fun _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ => trivial))

/-- `assocSliceR_at` に、区切りの配列 `q` と組の配列 `p` の番地が `L0` 以上であることを足した形。 -/
theorem assocSliceR_atL {es : List (Value × Value)} {n L0 j : Nat} {H : Heap} {v : Value}
    (hr : assocSliceR es n L0 j H v) {t : Nat} (ht : t < min n (es.length - j * n)) :
    ∃ q ps p, v = .ref "Array" q ∧ L0 ≤ q ∧ arrGet H q = some ps ∧ arrIndex ps t = .ref "Array" p ∧ L0 ≤ p ∧
      ∃ hjt : j * n + t < es.length, arrGet H p = some [es[j * n + t].1, es[j * n + t].2] := by
  obtain ⟨q, ps, hv, hq, hg, hl, hp⟩ := hr
  have htl : t < ps.length := by rw [hl]; exact ht
  obtain ⟨p, kv, he, hv', hpl, hg'⟩ := hp t htl
  have hjt : j * n + t < es.length := (List.getElem?_eq_some_iff.1 he).1
  have hkv : kv = es[j * n + t] := by
    rw [List.getElem?_eq_getElem hjt] at he
    exact (Option.some.inj he).symm
  subst hkv
  exact ⟨q, ps, p, hv, hq, hg, by rw [arrIndex_of_lt ps htl]; exact hv', hpl, hjt, hg'⟩

/-- `assocConsR_at` に、窓の配列 `q` と組の配列 `p` の番地が `L0` 以上であることを足した形。 -/
theorem assocConsR_atL {es : List (Value × Value)} {n L0 j : Nat} {H : Heap} {v : Value}
    (hr : assocConsR es n L0 j H v) {t : Nat} (ht : t < n) :
    ∃ q ps p, v = .ref "Array" q ∧ L0 ≤ q ∧ arrGet H q = some ps ∧ arrIndex ps t = .ref "Array" p ∧ L0 ≤ p ∧
      ∃ hjt : j + t < es.length, arrGet H p = some [es[j + t].1, es[j + t].2] := by
  obtain ⟨q, ps, hv, hq, hg, hl, hp⟩ := hr
  have htl : t < ps.length := by rw [hl]; exact ht
  obtain ⟨p, kv, he, hv', hpl, hg'⟩ := hp t htl
  have hjt : j + t < es.length := (List.getElem?_eq_some_iff.1 he).1
  have hkv : kv = es[j + t] := by
    rw [List.getElem?_eq_getElem hjt] at he
    exact (Option.some.inj he).symm
  subst hkv
  exact ⟨q, ps, p, hv, hq, hg, by rw [arrIndex_of_lt ps htl]; exact hv', hpl, hjt, hg'⟩

end SpinelSem
