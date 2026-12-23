import SpinelSem.HashEwiPackLemmas
import SpinelSem.HashEwoLemmas
import SpinelSem.HashSliceConsEwoWiLemmas

/-!
# Hash の `each_with_object(memo)`・`each_with_index`・`each` の Enumerator に `with_index(off)`・`each_with_object(memo)` を重ねた `%each_pack`

docs/decisions/2026-12-12-hash-ewo-ewi-wi.md。Hash の Enumerator の `%each_pack`（`hash_ewo_pack_stopsETX`・`hash_ewi_pack_stopsETX`・
`hash_wi_chunkStopsETX`）は回しているあいだだけ Hash の番地を書き換える `ChunkStopsETX` なので、その上に `wi_chunkStopsETX`・
`ewo_enumr_chunkStopsETX` を重ねる。

- `hashEwoR_mono`・`hashEwiR_mono`: 組の関係はヒープの末尾に足しても保たれる
- `hash_ewo_wi_chunkStopsETX`: `h.each_with_object(g).with_index(off)`（`each_with_index` は `off = 0`）。`i` 番目に組 `[[組, g], off + i]`
- `hash_ewi_ewo_chunkStopsETX`: `h.each_with_index.each_with_object(g)`。`i` 番目に組 `[[組, i], g]`
- `hash_wi_ewo_chunkStopsETX`: `h.each.with_index(off).each_with_object(g)`。`i` 番目に組 `[[組, off + i], g]`
-/

namespace SpinelSem

/-- `hashEwoR` はヒープの末尾に足しても保たれる。 -/
theorem hashEwoR_mono (es : List (Value × Value)) (g : Value) (L0 : Nat) : RMono (hashEwoR es g L0) :=
  fun _ _ t _ ⟨p, q, kv, he, hv, hp, hq, hgp, hgq⟩ =>
    ⟨p, q, kv, he, hv, hp, hq, arrGet_append_list hgp t, arrGet_append_list hgq t⟩

/-- `hashEwiR` はヒープの末尾に足しても保たれる。 -/
theorem hashEwiR_mono (es : List (Value × Value)) (L0 : Nat) : RMono (hashEwiR es L0) :=
  fun _ _ t _ ⟨p, q, kv, he, hv, hp, hq, hgp, hgq⟩ =>
    ⟨p, q, kv, he, hv, hp, hq, arrGet_append_list hgp t, arrGet_append_list hgq t⟩

/-- **Hash の `each_with_object(g).with_index(off)` の Enumerator の `%each_pack`**: 番地 `b` の Enumerator が番地 `ha` の Hash
（組の列 `es`）の `each_with_object(g)` を、番地 `a` の Enumerator が `b` の `with_index(off)` を覚えていれば、`a` の `%each_pack` は
`i` 番目に組 `[[組の配列, g], off + i]` を渡す。番号 `off + j` が整数のモードに収まること。 -/
theorem hash_ewo_wi_chunkStopsETX {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a b ha L0 : Nat} {g : Value} {off : Int}
    {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Hash#each_with_object&") (hbW : ¬ W b) (haW : ¬ W ha)
    (hO : EnumObj h b (.ref "Hash" ha) (.sym "each_with_object") g)
    (hh : hashGet h ha = some (es, d, m)) (hfuel : es.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ es.length → Fits c.mode (off + j)) :
    ChunkStopsETX B X W (· = ha) (fun y s => table ms (k + 6) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => WiRecv s.heap a b off ∧ L0 ≤ s.heap.length) h es.length
      (wiR (hashEwoR es g L0) off h.length) :=
  wi_chunkStopsETX (k := k + 2) (Pb := fun H => L0 ≤ H.length) hms hwi
    (hash_ewo_pack_stopsETX (k := k) hms0 hms1 hbW haW hO hh hfuel) (hashEwoR_mono es g L0) hfit

/-- **Hash の `each_with_index.each_with_object(g)` の Enumerator の `%each_pack`**: 番地 `b` の Enumerator が番地 `ha` の Hash
（組の列 `es`）の `each_with_index` を、番地 `a` の Enumerator が `b` の `each_with_object(g)` を覚えていれば、`a` の `%each_pack` は
`i` 番目に組 `[[組の配列, i], g]` を渡す。番号 `j` が整数のモードに収まること。 -/
theorem hash_ewi_ewo_chunkStopsETX {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a b ha L0 : Nat} {g : Value}
    {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hwo : NoDef ms "Enumerator#each_with_object&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Hash#each_with_index&") (hbW : ¬ W b) (haW : ¬ W ha)
    (hO : EnumObj h b (.ref "Hash" ha) (.sym "each_with_index") .nil)
    (hh : hashGet h ha = some (es, d, m)) (hfuel : es.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ es.length → Fits c.mode j) :
    ChunkStopsETX B X W (· = ha) (fun y s => table ms (k + 6) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s)
      (fun s => EnumObj s.heap a (.ref "Enumerator" b) (.sym "each_with_object") g ∧ L0 ≤ s.heap.length) h es.length
      (ewoRF (hashEwiR es L0) g h.length) :=
  ewo_enumr_chunkStopsETX (k := k + 2) (Pb := fun H => L0 ≤ H.length) hms hwo
    (hash_ewi_pack_stopsETX (k := k) hms0 hms1 hbW haW hO hh hfuel hfit) (hashEwiR_mono es L0)

/-- **Hash の `each.with_index(off).each_with_object(g)` の Enumerator の `%each_pack`**: 番地 `b` の Enumerator が番地 `ha` の Hash
（組の列 `es`）の `%each_assoc` を、番地 `a'` の Enumerator が `b` の `with_index(off)` を、番地 `a` の Enumerator が `a'` の
`each_with_object(g)` を覚えていれば、`a` の `%each_pack` は `i` 番目に組 `[[組の配列, off + i], g]` を渡す。 -/
theorem hash_wi_ewo_chunkStopsETX {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a a' b ha L0 : Nat} {g : Value}
    {fs : List (String × Value)} {es : List (Value × Value)} {d : Value} {m : Nat} {off : Int} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (hwo : NoDef ms "Enumerator#each_with_object&")
    (hbW : ¬ W b) (haW : ¬ W ha)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Hash" ha)
    (hmeth : Env.lookup fs enumrMeth = .sym "%each_assoc")
    (hh : hashGet h ha = some (es, d, m)) (hfuel : es.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ es.length → Fits c.mode (off + j)) :
    ChunkStopsETX B X W (· = ha) (fun y s => table ms (k + 6) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s)
      (fun s => EnumObj s.heap a (.ref "Enumerator" a') (.sym "each_with_object") g ∧ WiRecv s.heap a' b off ∧
        L0 ≤ s.heap.length) h es.length
      (ewoRF (wiR (assocR es L0) off h.length) g h.length) :=
  ewo_enumr_chunkStopsETX (k := k + 2) (Pb := fun H => WiRecv H a' b off ∧ L0 ≤ H.length) hms hwo
    (hash_wi_chunkStopsETX (k := k) hms hwi hbW haW hf hrecv hmeth hh hfuel hfit) (wiR_mono _ _ _ (assocR_mono es L0))

end SpinelSem
