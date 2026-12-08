import SpinelSem.RevWiRevEachLemmas
import SpinelSem.SliceConsStopsELemmas

/-!
# 一番内側を `each_slice`・`each_cons` にした `with_index(o).reverse_each`

docs/decisions/2026-12-08-slice-wi-rev-each.md。`n.times.each_slice(2).with_index(1).reverse_each { |s, i| ... }` の形。
`with_index(o)` の Enumerator が包む Enumerator が、一番内側の Enumerator（`n.times`・Range・配列の `each`）を `reverse_each` で
`m` 段包んだもの（`RevChainS`）の `each_slice(n)`・`each_cons(n)` の Enumerator の場合。

- `revChainS_slice_wi_reverse_each_stopsE`: `i` 回目に組 `[区切りの配列, o + (S - 1 - i)]` を渡す（`S` は区切りの数、区切りの配列の中身は
  `sliceAt (revIter m ys) n (S - 1 - i)`）。ブロックは成功して進むか、`break` か例外で抜けてよい
- `revChainS_cons_wi_reverse_each_stopsE`: その `each_cons(n)` 版（窓の数は `ys.length + 1 - n`）

`each_slice`・`each_cons` が渡す区切り・窓は新しい配列なので、外の `reverse_each` が値を集めてから渡すまでのあいだに崩れないことを、その番地が
`reverse_each` の `%r`（番地 `L`）より後ろにあることで言う（`enumr_each_slice_stopsGEF`・`revChainS_each_slice_stopsEW` と `each_cons` の同じ形）。中の値を
ヒープの関係で受ける `wi_reverse_each_stopsELR` に渡す。
-/

namespace SpinelSem

/-- `each_slice(n)` の `i` 番目の区切り（`eachSliceR`）で、配列の番地が `lo` 以上のもの。 -/
def eachSliceRF (ys : List Value) (n lo : Nat) : Nat → Heap → Value → Prop :=
  fun i H v => eachSliceR ys n i H v ∧ ∃ q, v = .ref "Array" q ∧ lo ≤ q

/-- **`reverse_each` の重ねの `each_slice(n)` の `with_index(o)` の Enumerator を `reverse_each { ... }` で回す（例外で抜けてよい形）**:
番地 `a` の Enumerator が番地 `b` の Enumerator の `with_index(o)` を覚え、`b` が番地 `d` の Enumerator の `each_slice(n)`
（`0 < n < 2^62`）を覚え、`d` が一番内側の Enumerator（値の列 `ys`）を `reverse_each` で `m` 段包んだものなら、ヒープの長さが `L` の
状態から呼んだ `a` の `reverse_each { ... }` は、`i` 回目に番地 `L + 1` 以上の組の配列 `[x, o + (S - 1 - i)]` を渡す（`S` は区切りの数
`sliceLen n' n`、`n'` は `ys` の長さ。`x` は番地 `L + 1` 以上の配列で、中身は `sliceAt (revIter m ys) n (S - 1 - i)`）。ブロックは成功して
進むか、`break` か例外で抜けてよい。ブロックが書き換えてよい番地 `W` は、呼び出しより後ろで `L` より前にあること。 -/
theorem revChainS_slice_wi_reverse_each_stopsE {W : Nat → Prop} {ms : Methods} {k a b d L m n : Nat} {o : Int} {s : RevSrc}
    {ys : List Value} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (hrev : NoDef ms "Enumerator#reverse_each&")
    (hsl : NoDef ms "Enumerator#each_slice&")
    (hW : ∀ j, W j → h.length ≤ j ∧ j < L) (hL : h.length ≤ L) (hwr : WiRecv h a b o)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" d)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_slice") (harg : Env.lookup fs enumrArg = .int n)
    (hc : RevChainS h s ys m d) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : ys.length < c.fuel) (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807)
    (hfit : ∀ j : Nat, j ≤ sliceLen ys.length n → Fits c.mode (o + j)) :
    ChunkStopsE W (fun y s => table ms (k + 2 * m + 7) (blockName "Enumerator#reverse_each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => s.heap.length = L) h (sliceLen ys.length n)
      (revR (sliceLen ys.length n) (wiR (eachSliceRF (revIter m ys) n (L + 1)) o (L + 1))) := by
  have hdl := hc.lt
  have hbl := fieldsGet_lt hf
  have hSL : sliceLen ys.length n ≤ ys.length := sliceLen_le hn
  have hlt : ∀ {q}, q < h.length → ¬ (W q ∨ q = L) :=
    fun hq hw => hw.elim (fun hw => by have := (hW _ hw).1; omega) (fun h => by omega)
  refine wi_reverse_each_stopsELR (k := k + 2 * m + 2) (Pb := fun _ => True) hms hwi hrev hW hL hwr
    (fun H hu hH => ⟨trivial, ?_⟩) ?_ ?_ (by omega) (hmode.imp id (fun h => by omega)) hfit
  · have hcH : RevChainS H s ys m d := hc.of_get (fun p hp => hu.2 p (by omega) (hlt (by omega)))
    have hin := revChainS_each_slice_stopsEW (W := fun j => W j ∨ j = L) (k := k) hms hsl hrev hcH
      (fun j hj => hj.elim (fun hw => by have := (hW j hw); omega) (fun h => by omega)) hn hn' hfuel hmode
    rw [hH] at hin
    exact enumr_slice_enumr_chunkStopsE (k := k + 2 * m) (hms _ (by decide)) (hlt hbl) (hu.fieldsGet (hlt hbl) hf) hrecv hmeth harg hin
  · intro i H t v ⟨⟨q, hv, hg⟩, hfr⟩
    exact ⟨⟨q, hv, arrGet_append_list hg t⟩, hfr⟩
  · intro i H H' v ⟨⟨q, hv, hg⟩, q', hv', hq'⟩ hu
    have hqq : q = q' := by rw [hv] at hv'; cases hv'; rfl
    subst hqq
    exact ⟨⟨q, hv, hu.arrGet (fun hw => hw.elim (fun hw => by have := (hW _ hw).2; omega) (fun h => by omega)) hg⟩,
      q, hv', hq'⟩

/-- `each_cons(n)` の `i` 番目の窓（`eachConsR`）で、配列の番地が `lo` 以上のもの。 -/
def eachConsRF (ys : List Value) (n lo : Nat) : Nat → Heap → Value → Prop :=
  fun i H v => eachConsR ys n i H v ∧ ∃ q, v = .ref "Array" q ∧ lo ≤ q

/-- **`reverse_each` の重ねの `each_cons(n)` の `with_index(o)` の Enumerator を `reverse_each { ... }` で回す（例外で抜けてよい形）**:
番地 `a` の Enumerator が番地 `b` の Enumerator の `with_index(o)` を覚え、`b` が番地 `d` の Enumerator の `each_cons(n)`
（`0 < n < 2^62`）を覚え、`d` が一番内側の Enumerator（値の列 `ys`）を `reverse_each` で `m` 段包んだものなら、ヒープの長さが `L` の
状態から呼んだ `a` の `reverse_each { ... }` は、`i` 回目に番地 `L + 1` 以上の組の配列 `[x, o + (S - 1 - i)]` を渡す（`S` は窓の数
`n' + 1 - n`、`n'` は `ys` の長さ。`x` は番地 `L + 1` 以上の配列で、中身は `revIter m ys` の `S - 1 - i` 番目からの長さ `n` の窓）。ブロックは成功して
進むか、`break` か例外で抜けてよい。ブロックが書き換えてよい番地 `W` は、呼び出しより後ろで `L` より前にあること。 -/
theorem revChainS_cons_wi_reverse_each_stopsE {W : Nat → Prop} {ms : Methods} {k a b d L m n : Nat} {o : Int} {s : RevSrc}
    {ys : List Value} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (hrev : NoDef ms "Enumerator#reverse_each&")
    (hcs : NoDef ms "Enumerator#each_cons&")
    (hW : ∀ j, W j → h.length ≤ j ∧ j < L) (hL : h.length ≤ L) (hwr : WiRecv h a b o)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" d)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hc : RevChainS h s ys m d) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : ys.length < c.fuel) (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807)
    (hfit : ∀ j : Nat, j ≤ ys.length + 1 - n → Fits c.mode (o + j)) :
    ChunkStopsE W (fun y s => table ms (k + 2 * m + 7) (blockName "Enumerator#reverse_each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => s.heap.length = L) h (ys.length + 1 - n)
      (revR (ys.length + 1 - n) (wiR (eachConsRF (revIter m ys) n (L + 1)) o (L + 1))) := by
  have hdl := hc.lt
  have hbl := fieldsGet_lt hf
  have hSL : ys.length + 1 - n ≤ ys.length := by omega
  have hlt : ∀ {q}, q < h.length → ¬ (W q ∨ q = L) :=
    fun hq hw => hw.elim (fun hw => by have := (hW _ hw).1; omega) (fun h => by omega)
  refine wi_reverse_each_stopsELR (k := k + 2 * m + 2) (Pb := fun _ => True) hms hwi hrev hW hL hwr
    (fun H hu hH => ⟨trivial, ?_⟩) ?_ ?_ (by omega) (hmode.imp id (fun h => by omega)) hfit
  · have hcH : RevChainS H s ys m d := hc.of_get (fun p hp => hu.2 p (by omega) (hlt (by omega)))
    have hin := revChainS_each_cons_stopsEW (W := fun j => W j ∨ j = L) (k := k) hms hcs hrev hcH
      (fun j hj => hj.elim (fun hw => by have := (hW j hw); omega) (fun h => by omega)) hn hn' hfuel hmode
    rw [hH] at hin
    exact enumr_cons_enumr_chunkStopsE (k := k + 2 * m) (hms _ (by decide)) (hlt hbl) (hu.fieldsGet (hlt hbl) hf) hrecv hmeth harg hin
  · intro i H t v ⟨⟨q, hv, hg⟩, hfr⟩
    exact ⟨⟨q, hv, arrGet_append_list hg t⟩, hfr⟩
  · intro i H H' v ⟨⟨q, hv, hg⟩, q', hv', hq'⟩ hu
    have hqq : q = q' := by rw [hv] at hv'; cases hv'; rfl
    subst hqq
    exact ⟨⟨q, hv, hu.arrGet (fun hw => hw.elim (fun hw => by have := (hW _ hw).2; omega) (fun h => by omega)) hg⟩,
      q, hv', hq'⟩

end SpinelSem
