import SpinelSem.EnumrConsCarryLemmas

/-!
# 窓の値の書き換えを持ち越すブロックが、呼び出しより前の配列（memo）も書き換える形

docs/decisions/2026-12-13-hash-ewo-cons-carry-memo.md。`consSRVF` の前半は番地 `L`（呼び出しのときのヒープの長さ）以上しか縛らず、
後半の値の関係は番地 `M`（`L` 以上）より後ろだけで決まる（`hloc`）。そのため、ブロックが `L` より前の番地（memo）を書き換えても
`consSRVF` は崩れない。

- `consSRVF_set_low`: `consSRVF` が成り立つヒープの、`L` より前の番地を書き換えたヒープでも `consSRVF` が成り立つ
-/

namespace SpinelSem

/-- **`L` より前の番地の書き換えは `consSRVF` を崩さない**: 値の関係 `Rv` が番地 `M` 以上の中身だけで決まるとき（`hloc`）、
`consSRVF Fv Rv L H H'` から、`H'` の番地 `q < L` を書き換えた `H'.set q o` でも `consSRVF` が成り立つ。 -/
theorem consSRVF_set_low {Fv : Heap → Value → Nat → Prop} {Rv : Nat → Nat → Nat → Heap → Value → Prop} {L q : Nat}
    {H H' : Heap} (o : HeapObj)
    (hloc : ∀ j i M (H1 H2 : Heap) v, Rv j i M H1 v → (∀ p, M ≤ p → p < H1.length → H2[p]? = H1[p]?) → Rv j i M H2 v)
    (hs : consSRVF Fv Rv L H H') (hq : q < L) : consSRVF Fv Rv L H (H'.set q o) := by
  refine ⟨fun p hp hp' hnc => ?_, fun j ws hl t ht ht0 M L' hLM hML hL' hr => ?_⟩
  · rw [List.getElem?_set_ne (by omega)]; exact hs.1 p hp hp' hnc
  · refine hloc _ _ _ _ _ _ (hs.2 j ws hl t ht ht0 M L' hLM hML hL' hr) fun p hp _ => ?_
    rw [List.take_set, List.getElem?_set_ne (by omega)]

end SpinelSem
