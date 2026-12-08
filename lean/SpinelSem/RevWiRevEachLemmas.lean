import SpinelSem.WiRevEachLemmas
import SpinelSem.EnumrRevSrcLemmas

/-!
# 一番内側を `reverse_each` の重ねにした `with_index(o).reverse_each`

docs/decisions/2026-12-08-rev-wi-rev-each.md。`xs.each.reverse_each.with_index(1).reverse_each { |x, i| ... }` の形。
`with_index(o)` の Enumerator が包む Enumerator が、一番内側の Enumerator（`n.times`・Range の `each`・配列の `each`）を
`reverse_each` で `m` 段包んだもの（`RevChainS`）の場合。

- `revChainS_wi_reverse_each_stopsE`: `i` 回目に組 `[zs[n - 1 - i], o + (n - 1 - i)]` を渡す（`zs = revIter m ys`）。ブロックは成功して
  進むか、`break` か例外で抜けてよい

外の `reverse_each` が値を集める配列（番地 `L`）は、中の `reverse_each` を呼ぶときのヒープより前にあるので、中の重ねには
「呼び出しより後ろの番地だけを書き換える」の代わりに「Enumerator の番地より後ろの番地だけを書き換える」形
（`revChainS_chunkStopsEMd`）を使う。
-/

namespace SpinelSem

/-- **`reverse_each` の重ねの `with_index(o)` の Enumerator を `reverse_each { ... }` で回す（例外で抜けてよい形）**:
番地 `a` の Enumerator が番地 `b` の Enumerator の `with_index(o)` を覚え、`b` が一番内側の Enumerator（値の列 `ys`）を
`reverse_each` で `m` 段包んだものなら、ヒープの長さが `L` の状態から呼んだ `a` の `reverse_each { ... }` は、`i` 回目に組
`[zs[n - 1 - i], o + (n - 1 - i)]`（`zs = revIter m ys`、`n` は `ys` の長さ。番地 `L + 1` 以上の配列）を渡す。ブロックは成功して進むか、
`break` か例外で抜けてよい。ブロックが書き換えてよい番地 `W` は、呼び出しより後ろで `L` より前にあること。 -/
theorem revChainS_wi_reverse_each_stopsE {W : Nat → Prop} {ms : Methods} {k a b L m : Nat} {o : Int} {s : RevSrc}
    {ys : List Value} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (hrev : NoDef ms "Enumerator#reverse_each&")
    (hW : ∀ j, W j → h.length ≤ j ∧ j < L) (hL : h.length ≤ L) (hwr : WiRecv h a b o) (hc : RevChainS h s ys m b)
    (hfuel : ys.length < c.fuel) (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807)
    (hfit : ∀ j : Nat, j ≤ ys.length → Fits c.mode (o + j)) :
    ChunkStopsE W (fun y s => table ms (k + 2 * m + 5) (blockName "Enumerator#reverse_each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => s.heap.length = L) h ys.length
      (revR ys.length (wiPairR (revIter m ys) o (L + 1))) := by
  have hlen : (revIter m ys).length = ys.length := revIter_length m ys
  have hbl := hc.lt
  have hlt : ∀ {q}, q < h.length → ¬ (W q ∨ q = L) :=
    fun hq hw => hw.elim (fun hw => by have := (hW _ hw).1; omega) (fun h => by omega)
  have hin : ∀ H, L < H.length → ChunkStopsE (fun j => W j ∨ j = L) (fun y st => table ms (k + 2 * m + 2)
      (blockName "Enumerator#%each_pack") [.ref "Enumerator" b] { c with blk := some y } st)
      (fun st => L < st.heap.length ∧ RevChainS st.heap s ys m b) H (revIter m ys).length (seqR (revIter m ys)) := by
    intro H _
    refine chunkStopsE_rebase fun st hP _ => ?_
    have hcs := revChainS_chunkStopsEMd hms hrev hfuel hmode m b (fun j => W j ∨ j = L) st.heap.length k hP.2
      (fun j hj => hj.elim (fun hw => by have := (hW _ hw).1; omega) (fun h => by omega)) (Nat.le_refl _)
      (fun i _ hw => hw.elim (fun hw => by have := (hW _ hw).2; have := hP.1; omega) (fun h => by have := hP.1; omega))
    rw [hlen]
    exact fun y s' J Q hs => (chunkStopsE_weakenR (fun _ _ _ h => h.1) hcs) y s' J Q (by rw [hs])
  have := wi_reverse_each_stopsEL (k := k + 2 * m) (ys := revIter m ys)
    (Pb := fun H => L < H.length ∧ RevChainS H s ys m b) hms hwi hrev hW hL hwr
    (fun H hu hH => ⟨⟨by omega, hc.of_get (fun p hp => hu.2 p (by omega) (hlt (by omega)))⟩, hin H (by omega)⟩)
    (by rw [hlen]; exact hfuel) (by rw [hlen]; exact hmode) (by rw [hlen]; exact hfit)
  rw [hlen] at this
  exact this

end SpinelSem
