import SpinelSem.ArrSliceEnumrLemmas
import SpinelSem.RangeSliceConsEnumrLemmas

/-!
# 配列と Range の `each_cons(n)`・`each_slice(n)` の Enumerator に重ねた `with_index(off)` の Enumerator の `%each_pack`

docs/decisions/2026-12-11-arr-range-slice-cons-wi0.md。

- `eachConsRF_mono`・`eachSliceRF_mono`・`wiR_mono`: 窓・区切りの値と `with_index` の組の関係はヒープの末尾に足しても保たれる（`RMono`）
- `arr_cons_wi_chunkStopsE`・`arr_slice_wi_chunkStopsE`・`range_cons_wi_chunkStopsE`・`range_slice_wi_chunkStopsE`: 配列・Range の
  `each_cons(n)`・`each_slice(n)` の Enumerator（番地 `b`）の `with_index(off)` の Enumerator（番地 `a`）の `%each_pack` は、`i` 番目に組
  `[窓・区切り, off + i]` を渡す（`wi_chunkStopsE` に `*_enumr_chunkStopsE` を重ねる）。引数を省いた `with_index` は `off = 0`
  （`with_index_enumr_noarg`）
-/

namespace SpinelSem

theorem eachConsRF_mono (ys : List Value) (n lo : Nat) : RMono (eachConsRF ys n lo) :=
  fun _ _ t _ ⟨⟨q, hv, hg⟩, hq⟩ => ⟨⟨q, hv, arrGet_append_list hg t⟩, hq⟩

theorem eachSliceRF_mono (ys : List Value) (n lo : Nat) : RMono (eachSliceRF ys n lo) :=
  fun _ _ t _ ⟨⟨q, hv, hg⟩, hq⟩ => ⟨⟨q, hv, arrGet_append_list hg t⟩, hq⟩

theorem wiR_mono (R0 : Nat → Heap → Value → Prop) (off : Int) (lo : Nat) (hm : RMono R0) : RMono (wiR R0 off lo) :=
  fun _ _ t _ ⟨p, x, hv, hp, hg, hR⟩ => ⟨p, x, hv, hp, arrGet_append_list hg t, hm _ _ _ _ hR⟩

/-- **配列の `each_cons(n)` の Enumerator の `with_index(off)` の Enumerator の `%each_pack`**: 番地 `b` の Enumerator が番地 `p` の配列
`ys` の `each_cons(n)`（`0 < n < 2^62`）を覚えていれば、番地 `a` の `with_index(off)` の Enumerator の `%each_pack` は `i` 番目に組
`[窓, off + i]` を渡す。ブロックは `break` か例外で抜けてよい。 -/
theorem arr_cons_wi_chunkStopsE {W : Nat → Prop} {ms : Methods} {k a b p n : Nat} {off : Int} {fs : List (String × Value)}
    {ys : List Value} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (hms0 : NoDef ms "Enumerator#%each_pack&")
    (hms1 : NoDef ms "Array#each_cons&") (hbW : ¬ W b) (hpW : ¬ W p) (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" p)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (ha : arrGet h p = some ys) (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ ys.length + 1 - n → Fits c.mode (off + j)) :
    ChunkStopsE W (fun y st => table ms (k + 6) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } st) (fun st => WiRecv st.heap a b off ∧ True) h (ys.length + 1 - n)
      (wiR (eachConsRF ys n h.length) off h.length) :=
  wi_chunkStopsE (Pb := fun _ => True) hms hwi
    (arr_cons_enumr_chunkStopsE hms0 hms1 hbW hpW hWt hf hrecv hmeth harg ha hn hn' hfuel)
    (eachConsRF_mono _ _ _) hfit

/-- **配列の `each_slice(n)` の Enumerator の `with_index(off)` の Enumerator の `%each_pack`**: 番地 `b` の Enumerator が番地 `p` の
配列 `ys` の `each_slice(n)`（`0 < n`）を覚えていれば、番地 `a` の `with_index(off)` の Enumerator の `%each_pack` は `i` 番目に組
`[区切り, off + i]` を渡す。ブロックは `break` か例外で抜けてよい。 -/
theorem arr_slice_wi_chunkStopsE {W : Nat → Prop} {ms : Methods} {k a b p n : Nat} {off : Int} {fs : List (String × Value)}
    {ys : List Value} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (hms0 : NoDef ms "Enumerator#%each_pack&")
    (hbW : ¬ W b) (hpW : ¬ W p)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" p)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_slice") (harg : Env.lookup fs enumrArg = .int n)
    (ha : arrGet h p = some ys) (hn : 0 < n) (hfuel : sliceLen ys.length n < c.fuel)
    (hfit : ∀ j : Nat, j ≤ sliceLen ys.length n → Fits c.mode (off + j))
    (hkl : (n : Int) ≤ 9223372036854775807 := by omega) :
    ChunkStopsE W (fun y st => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } st) (fun st => WiRecv st.heap a b off ∧ True) h (sliceLen ys.length n)
      (wiR (eachSliceRF ys n h.length) off h.length) :=
  wi_chunkStopsE (Pb := fun _ => True) hms hwi
    (arr_slice_enumr_chunkStopsE hms0 hbW hpW hf hrecv hmeth harg ha hn hfuel hkl)
    (eachSliceRF_mono _ _ _) hfit

/-- **Range の `each_cons(n)` の Enumerator の `with_index(off)` の Enumerator の `%each_pack`**: 番地 `b` の Enumerator が `lo..up`
（`x` なら `lo...up`）の `each_cons(n)`（`0 < n < 2^62`）を覚えていれば、番地 `a` の `with_index(off)` の Enumerator の `%each_pack` は
`i` 番目に組 `[窓, off + i]` を渡す。ブロックは `break` か例外で抜けてよい。 -/
theorem range_cons_wi_chunkStopsE {W : Nat → Prop} {ms : Methods} {k a b n : Nat} {off lo up : Int} {x : Bool}
    {fs : List (String × Value)} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (hms0 : NoDef ms "Enumerator#%each_pack&")
    (hms1 : NoDef ms "Range#each_cons&") (hbW : ¬ W b) (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .range lo up x)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : rangeLen lo up x < c.fuel)
    (hfit : ∀ j : Nat, j ≤ rangeLen lo up x + 1 - n → Fits c.mode (off + j)) :
    ChunkStopsE W (fun y st => table ms (k + 6) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } st) (fun st => WiRecv st.heap a b off ∧ True) h (rangeLen lo up x + 1 - n)
      (wiR (eachConsRF (rangeVals lo up x) n h.length) off h.length) :=
  wi_chunkStopsE (Pb := fun _ => True) hms hwi
    (range_cons_enumr_chunkStopsE hms0 hms1 hbW hWt hf hrecv hmeth harg hn hn' hfuel)
    (eachConsRF_mono _ _ _) hfit

/-- **Range の `each_slice(n)` の Enumerator の `with_index(off)` の Enumerator の `%each_pack`**: 番地 `b` の Enumerator が `lo..up`
（`x` なら `lo...up`）の `each_slice(n)`（`0 < n < 2^62`）を覚えていれば、番地 `a` の `with_index(off)` の Enumerator の `%each_pack` は
`i` 番目に組 `[区切り, off + i]` を渡す。ブロックは `break` か例外で抜けてよい。 -/
theorem range_slice_wi_chunkStopsE {W : Nat → Prop} {ms : Methods} {k a b n : Nat} {off lo up : Int} {x : Bool}
    {fs : List (String × Value)} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (hms0 : NoDef ms "Enumerator#%each_pack&")
    (hms1 : NoDef ms "Range#each_slice&") (hbW : ¬ W b)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .range lo up x)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_slice") (harg : Env.lookup fs enumrArg = .int n)
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : rangeLen lo up x < c.fuel)
    (hfit : ∀ j : Nat, j ≤ sliceLen (rangeLen lo up x) n → Fits c.mode (off + j)) :
    ChunkStopsE W (fun y st => table ms (k + 6) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } st) (fun st => WiRecv st.heap a b off ∧ True) h (sliceLen (rangeLen lo up x) n)
      (wiR (eachSliceRF (rangeVals lo up x) n h.length) off h.length) :=
  wi_chunkStopsE (Pb := fun _ => True) hms hwi
    (range_slice_enumr_chunkStopsE hms0 hms1 hbW hf hrecv hmeth harg hn hn' hfuel)
    (eachSliceRF_mono _ _ _) hfit

end SpinelSem
