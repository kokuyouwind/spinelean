import SpinelSem.WiSelfLemmas

/-!
# Range の `each` の Enumerator の `with_index(off)` の Enumerator の `%each_pack`（例外で抜けてよい形）

docs/decisions/2026-12-11-range-all-none-break.md。

- `range_wi_chunkStopsE`: `arr_wi_chunkStopsE` の Range 版。`wi_chunkStopsE` に `range_enum_chunkStopsE` を重ねる。
  `(lo..up).each.with_index(off).all? { ... }` などの仕様に使う
-/

namespace SpinelSem

/-- **Range の `each` の Enumerator の `with_index(off)` の Enumerator の `%each_pack`**: 番地 `b` の Enumerator が Range `lo..up`
（`x` なら `lo...up`）の `each` を覚えていれば、`with_index(off)` の Enumerator（番地 `a`）の `%each_pack` は `i` 番目に組
`[lo + i, off + i]` を渡す（`wi_chunkStopsE` に `range_enum_chunkStopsE` を重ねる）。ブロックは `a` を書き換えてよいが、`b` は
書き換えない。 -/
theorem range_wi_chunkStopsE {W : Nat → Prop} {ms : Methods} {k a b : Nat} {off lo up : Int} {x : Bool} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (hfuel : rangeLen lo up x < c.fuel)
    (hfit : ∀ j : Nat, j ≤ rangeLen lo up x → Fits c.mode (off + j)) :
    ChunkStopsE W (fun y st => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } st) (fun st => WiRecv st.heap a b off ∧ EnumRecv st.heap b (.range lo up x)) h
      (rangeVals lo up x).length (wiR (seqR (rangeVals lo up x)) off h.length) :=
  wi_chunkStopsE (Pb := fun H => EnumRecv H b (.range lo up x)) hms hwi
    (fun y st J Q hP hst hJe _ hJ0 hy => by
      have := range_enum_chunkStopsE (k := k) (.inl rfl) (hms _ (by decide)) hfuel y st J Q hP hst hJe hJ0
        (fun i hi s v hJs hu hR => (hy i (by simpa using hi) s v hJs hu hR).imp id
          (Or.imp (fun ⟨d, w, s', h1, _, h3⟩ => ⟨d, w, s', h1, h3⟩) id))
      simpa using this)
    (seqR_mono _) (fun j hj => hfit j (by simpa using hj))

end SpinelSem
