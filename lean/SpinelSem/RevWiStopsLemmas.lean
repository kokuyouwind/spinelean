import SpinelSem.EnumrRevSrcLemmas
import SpinelSem.WiEachStopsLemmas

/-!
# `reverse_each` の重ねのブロックつき `with_index(o)`（例外で抜けてよい形）

docs/decisions/2026-12-07-rev-wi-raise.md。`reverse_each` で包んだ Enumerator のブロックつき `with_index(o) { ... }` には、
`break` だけで抜ける形（`enumr_with_index_stopsW` に `revChain_chunkStopsL` を重ねる）しかなかった。`break` で抜ける形は
Spinel が回り終わったときに止まる（束 T33）ので、例外で抜ける形を足す。組み立ては `each_with_index` の
`revSrc_each_with_index_stopsE`・`revChainS_each_with_index_stopsE` と同じで、最後に `enumr_with_index_stopsE` を使う。

- `revSrc_with_index_stopsE`: 包まない一番内側（`n.times`・Range・配列の `each`）の Enumerator の `with_index(o) { ... }`
- `revChainS_with_index_stopsE`: 一番内側を `reverse_each` で `m` 段包んだ Enumerator の `with_index(o) { ... }` は、
  `revIter m ys` の `i` 番目と添字 `o + i` をブロックに渡す
- `revSrc_wi_each_stopsE`・`revChainS_wi_each_stopsE`: 同じ Enumerator の、ブロックなしの `with_index(o)` が作る Enumerator の
  `each { ... }`（docs/decisions/2026-12-08-rev-wi-each-raise.md）。最後に `enumr_wi_each_stopsE` を使う
-/

namespace SpinelSem

/-- **一番内側の Enumerator の `with_index(o) { |x, i| ... }`（例外で抜けてよい形）**: 番地 `d` の Enumerator が値の列 `ys` を
渡す一番内側（`n.times`・Range・配列の `each`）なら、`i` 番目の値と添字 `o + i` をブロックに渡す。ブロックは成功して進むか、
`break` か例外で抜けてよい（`enumr_with_index_stopsE` に `revSrc_chunkStopsE` を重ねる）。 -/
theorem revSrc_with_index_stopsE {W : Nat → Prop} {ms : Methods} {s : RevSrc} {ys : List Value} {c : Ctx} {h : Heap}
    {d k : Nat} {o : Int}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#with_index&")
    (hs : s.Holds h d ys) (hWt : ∀ j, W j → h.length ≤ j) (hfuel : ys.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ ys.length → Fits c.mode (o + j))
    (Y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop)
    (hst : HeapUpd W h st.heap)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < ys.length) s v, J i s → HeapUpd W h s.heap → seqR ys i s.heap v →
      (∃ v' s', Y [v, .int (o + i)] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', Y [v, .int (o + i)] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v, .int (o + i)] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) (blockName "Enumerator#with_index") [.ref "Enumerator" d, .int o]
        { c with blk := some Y } st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J ys.length s') ∨ (∃ e, r = .error e ∧ Q e s')) :=
  enumr_with_index_stopsE (Pa := fun _ => True) hms1 (revSrc_chunkStopsE (k := k + 2) hms hs hWt hfuel) hfit
    Y st J Q trivial hst hJe hJh hJ0 hY

/-- **`reverse_each` を `m` 段重ねた Enumerator の `with_index(o) { |x, i| ... }`（例外で抜けてよい形）**: 番地 `d` の Enumerator が、
一番内側（`n.times`・Range・配列の `each`）が値の列 `ys` を渡す Enumerator を `reverse_each` で `m` 段包んだものなら、
`revIter m ys` の `i` 番目と添字 `o + i` をブロックに渡す。ブロックは成功して進むか、`break` か例外で抜けてよく、呼び出し時の
ヒープの長さ `L` から `m` 個の番地（それぞれの段が値を集める配列）を書き換えない（`enumr_with_index_stopsE` に
`revChainS_chunkStopsE` を重ねる）。 -/
theorem revChainS_with_index_stopsE {W : Nat → Prop} {ms : Methods} {s : RevSrc} {ys : List Value} {c : Ctx} {h : Heap}
    {m d k L : Nat} {o : Int}
    (hms : EnumrFree ms) (hms3 : NoDef ms "Enumerator#reverse_each&") (hms1 : NoDef ms "Enumerator#with_index&")
    (hc : RevChainS h s ys m d) (hWt : ∀ j, W j → h.length ≤ j) (hL : h.length ≤ L) (hWL : ∀ i, i < m → ¬ W (L + i))
    (hfuel : ys.length < c.fuel) (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807)
    (hfit : ∀ j : Nat, j ≤ ys.length → Fits c.mode (o + j))
    (Y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop)
    (hstL : st.heap.length = L) (hst : HeapUpd W h st.heap)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < ys.length) s v, J i s → HeapUpd W h s.heap → seqR (revIter m ys) i s.heap v →
      (∃ v' s', Y [v, .int (o + i)] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', Y [v, .int (o + i)] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v, .int (o + i)] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 2 * m + 5) (blockName "Enumerator#with_index") [.ref "Enumerator" d, .int o]
        { c with blk := some Y } st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J ys.length s') ∨ (∃ e, r = .error e ∧ Q e s')) := by
  have hb := revChainS_chunkStopsE hms hms3 hfuel hmode m d W L (k + 2) hc hWt hL hWL
  rw [show k + 2 + 2 * m + 2 = k + 2 * m + 4 by omega] at hb
  exact enumr_with_index_stopsE (Pa := fun H => H.length = L) hms1 hb hfit Y st J Q hstL hst hJe hJh hJ0 hY

/-- **一番内側の Enumerator の `with_index(o)` の Enumerator の `each { |x, i| ... }`（例外で抜けてよい形）**: 番地 `a` の
Enumerator が番地 `d` の Enumerator の `with_index(o)` を覚えていて（`WiRecv`）、`d` が値の列 `ys` を渡す一番内側（`n.times`・
Range・配列の `each`）なら、`i` 番目の値と添字 `o + i` をブロックに渡す（`enumr_wi_each_stopsE` に `revSrc_chunkStopsE` を重ねる）。 -/
theorem revSrc_wi_each_stopsE {W : Nat → Prop} {ms : Methods} {s : RevSrc} {ys : List Value} {c : Ctx} {h : Heap}
    {a d k : Nat} {o : Int}
    (hms : EnumrFree ms) (hms0 : NoDef ms "Enumerator#each&") (hms1 : NoDef ms "Enumerator#%with_index_each&")
    (hs : s.Holds h d ys) (hWt : ∀ j, W j → h.length ≤ j) (hfuel : ys.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ ys.length → Fits c.mode (o + j))
    (Y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop)
    (hP : WiRecv st.heap a d o) (hst : HeapUpd W h st.heap)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < ys.length) s v, J i s → HeapUpd W h s.heap → seqR ys i s.heap v →
      (∃ v' s', Y [v, .int (o + i)] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', Y [v, .int (o + i)] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v, .int (o + i)] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 6) (blockName "Enumerator#each") [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J ys.length s') ∨ (∃ e, r = .error e ∧ Q e s')) :=
  enumr_wi_each_stopsE (Pb := fun _ => True) hms0 hms1 (revSrc_chunkStopsE (k := k + 2) hms hs hWt hfuel) hfit
    Y st J Q hP trivial hst hJe hJh hJ0 hY

/-- **`reverse_each` を `m` 段重ねた Enumerator の `with_index(o)` の Enumerator の `each { |x, i| ... }`（例外で抜けてよい形）**:
番地 `a` の Enumerator が番地 `d` の Enumerator の `with_index(o)` を覚えていて（`WiRecv`）、`d` が、一番内側が値の列 `ys` を渡す
Enumerator を `reverse_each` で `m` 段包んだものなら、`revIter m ys` の `i` 番目と添字 `o + i` をブロックに渡す。ブロックは呼び出し時の
ヒープの長さ `L` から `m` 個の番地を書き換えない（`enumr_wi_each_stopsE` に `revChainS_chunkStopsE` を重ねる）。 -/
theorem revChainS_wi_each_stopsE {W : Nat → Prop} {ms : Methods} {s : RevSrc} {ys : List Value} {c : Ctx} {h : Heap}
    {a m d k L : Nat} {o : Int}
    (hms : EnumrFree ms) (hms3 : NoDef ms "Enumerator#reverse_each&") (hms0 : NoDef ms "Enumerator#each&")
    (hms1 : NoDef ms "Enumerator#%with_index_each&")
    (hc : RevChainS h s ys m d) (hWt : ∀ j, W j → h.length ≤ j) (hL : h.length ≤ L) (hWL : ∀ i, i < m → ¬ W (L + i))
    (hfuel : ys.length < c.fuel) (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807)
    (hfit : ∀ j : Nat, j ≤ ys.length → Fits c.mode (o + j))
    (Y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop)
    (hP : WiRecv st.heap a d o) (hstL : st.heap.length = L) (hst : HeapUpd W h st.heap)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < ys.length) s v, J i s → HeapUpd W h s.heap → seqR (revIter m ys) i s.heap v →
      (∃ v' s', Y [v, .int (o + i)] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', Y [v, .int (o + i)] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v, .int (o + i)] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 2 * m + 6) (blockName "Enumerator#each") [.ref "Enumerator" a] { c with blk := some Y } st =
        (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J ys.length s') ∨ (∃ e, r = .error e ∧ Q e s')) := by
  have hb := revChainS_chunkStopsE hms hms3 hfuel hmode m d W L (k + 2) hc hWt hL hWL
  rw [show k + 2 + 2 * m + 2 = k + 2 * m + 4 by omega] at hb
  exact enumr_wi_each_stopsE (Pb := fun H => H.length = L) hms0 hms1 hb hfit Y st J Q hP hstL hst hJe hJh hJ0 hY

end SpinelSem
