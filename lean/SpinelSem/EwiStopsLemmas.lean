import SpinelSem.EnumrRevSrcLemmas
import SpinelSem.WiEachStopsLemmas

/-!
# Enumerator の `each_with_index` の一般の仕様（途中で抜けてよい形）と、`reverse_each` の重ねへの当てはめ

docs/decisions/2026-12-07-ewi-stops.md。ブロックつきの `with_index(o) { ... }` には途中で抜けてよい一般の仕様
（`enumr_with_index_stopsE`・`enumr_with_index_stopsW`）があったが、Enumerator の `each_with_index { ... }` には、ブロックが
正常に終わる形（`enumr_each_with_index_endW` など）しかなかった。`each_with_index` の本体は添字 0 から数える `with_index` と同じ
`enumrWithIndexE` なので、同じ組み立てで途中で抜けてよい形にする。

- `enumr_each_with_index_stopsE`: 元の Enumerator の `%each_pack` が `ChunkStopsE`（成功して進むか、`break` か例外で抜けてよい）なら、
  `each_with_index { |x, i| ... }` は `i` 番目の値と添字 `i` をブロックに渡し、同じ約束で回る
- `enumr_each_with_index_stopsW`: 元が `ChunkStopsW`（`break` だけで抜ける）形の版。前提 `Pa` に呼び出し時のヒープの長さを
  置ける（`reverse_each` の Enumerator は値を集める配列を呼び出し時のヒープの末尾に作るので、`revChainS_chunkStopsL` の形）
- `revChainS_each_with_index_stopsE`・`revChainS_each_with_index_stopsW`: 一番内側（`n.times`・Range・配列の `each`）を
  `reverse_each` で `m` 段包んだ Enumerator の `each_with_index { ... }` は `revIter m ys` の `i` 番目と添字 `i` をブロックに渡す
  （`_stopsE` はブロックが例外で抜けてよい形）
- `revSrc_each_with_index_stopsE`: 包まない一番内側の Enumerator の `each_with_index { ... }`（例外で抜けてよい形）
-/

namespace SpinelSem

/-- 整数の列 `ws` の先頭 `i` 個に添字（0 から）を掛けた和 `Σ_{j < i} ws[j] * j`。 -/
def ewiSumTo (ws : List Int) : Nat → Int
  | 0 => 0
  | i + 1 => ewiSumTo ws i + ws.getD i 0 * i

/-- ブロックつきの `each_with_index` を開く（本体の繰り返しが `return` でない例外で抜ける場合）: 本体の繰り返し（添字 0 から数える
`wiBodyE` のブロックで `%each_pack` を呼ぶ）の例外を、そのまま `each_with_index` の結果にする。正常に終わる場合は
`enumr_each_with_index_unfold`。 -/
theorem enumr_each_with_index_err {ms : Methods} {k a : Nat} {c : Ctx} (hms : NoDef ms "Enumerator#each_with_index&")
    {Y : Blk} {st s' : St} {e : Error} (he : ∀ v, e ≠ .ret v)
    (hrun : callBlockO (table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
        { c with blk := some (yieldBlkO [enumX] [enumX, enumY, cmpVar]
          (denote (table ms (k + 4)) wiBodyE { c with blk := some Y })) })
        (St.mk [("%i", Value.int 0), ("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
          st.out st.heap st.frames) = (.error e, s')) :
    table ms (k + 5) (blockName "Enumerator#each_with_index") [.ref "Enumerator" a] { c with blk := some Y } st =
      (.error e, s') := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : (enumrWithIndexE (.int 0)).hasProcRet = false := by decide
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrEachWithIndex]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, Methods.find?]
  simp only [hpr, withHomeO_false]
  simp [enumrWithIndexE, denote, rubym, liftE, Env.set, enumI, blockGivenM, blockMarker, List.lookup,
    selfVal, evalSelf, denoteArgs_nil, bindO, catchRetO, selfKey, isAM]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  generalize hYB : yieldBlkO _ _ _ = YB
  have hYB' : yieldBlkO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 4)) wiBodyE { c with blk := some Y }) = YB := by
    rw [← hYB]; congr 1; simp [wiBodyE, denote, rubym, enumI]
  subst hYB'
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  erw [hrun]
  cases e with
  | ret v => exact absurd rfl (he v)
  | _ => rfl

theorem wiFrame_ewi (a : Nat) :
    WiFrame 0 0 [("%i", Value.int 0), ("%block", Value.bool true), ("self", Value.ref "Enumerator" a)] := by
  simp [WiFrame, List.lookup, blockMarker]

/-- **Enumerator の `each_with_index` の一般の仕様（例外で抜けてよい形）**: 番地 `a` の Enumerator の `%each_pack` が値 `R0 i` を
順に渡す（`ChunkStopsE`）なら、`each_with_index { |v, i| ... }` は `i` 番目の値と添字 `i` をブロックに渡す。ブロックは成功して
進むか、`break` か例外で抜けてよい（`enumr_with_index_stopsE` の添字 0 からの版）。 -/
theorem enumr_each_with_index_stopsE {W : Nat → Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {Pa : Heap → Prop}
    {R0 : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#each_with_index&")
    (hb : ChunkStopsE W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => Pa s.heap) h n R0)
    (hmode : c.mode = .cruby ∨ n < 9223372036854775807)
    (Y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop)
    (hPa : Pa st.heap) (hst : HeapUpd W h st.heap)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < n) s v, J i s → HeapUpd W h s.heap → R0 i s.heap v →
      (∃ v' s', Y [v, .int i] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', Y [v, .int i] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v, .int i] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) (blockName "Enumerator#each_with_index") [.ref "Enumerator" a] { c with blk := some Y } st =
        (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J n s') ∨ (∃ e, r = .error e ∧ Q e s')) := by
  have hfits := fits_of_n hmode
  obtain ⟨r, s', hrun, hcase⟩ := wi_core_stopsE (o := 0) hb (fun j hj => by simpa using hfits j hj) Y st _ (wiFrame_ewi a)
    J Q hPa hst hJe hJh hJ0 (fun i hi s v hJ hu hR => by simpa using hY i hi s v hJ hu hR)
  rcases hcase with ⟨v', rfl, hu, hJn⟩ | ⟨d, w, rfl, hd, hQ⟩ | ⟨cl, m, rv, rfl, hQ⟩
  · exact ⟨_, _, enumr_each_with_index_unfold hms hrun, .inl ⟨_, rfl, rfl, hu, by simpa using hJe _ _ st.env hJn⟩⟩
  · exact ⟨_, _, enumr_each_with_index_err hms (fun _ h => by cases h) hrun, .inr ⟨_, rfl, hQ⟩⟩
  · exact ⟨_, _, enumr_each_with_index_err hms (fun _ h => by cases h) hrun, .inr ⟨_, rfl, by simpa using hQ s'.env⟩⟩

/-- **Enumerator の `each_with_index` の一般の仕様（`ChunkStopsW` の形）**: `enumr_each_with_index_stopsE` の、元の Enumerator の
`%each_pack` が `break` だけで抜ける形で、ブロックが例外で抜けない場合。前提 `Pa` に呼び出し時のヒープの長さを置ける
（`reverse_each` の重ねの `revChainS_chunkStopsL` の形）。 -/
theorem enumr_each_with_index_stopsW {W : Nat → Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {Pa : Heap → Prop}
    {R0 : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#each_with_index&")
    (hb : ChunkStopsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => Pa s.heap) h n R0)
    (hmode : c.mode = .cruby ∨ n < 9223372036854775807)
    (Y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop)
    (hPa : Pa st.heap) (hst : HeapUpd W h st.heap)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < n) s v, J i s → HeapUpd W h s.heap → R0 i s.heap v →
      (∃ v' s', Y [v, .int i] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', Y [v, .int i] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E })) :
    ∃ r s', table ms (k + 5) (blockName "Enumerator#each_with_index") [.ref "Enumerator" a] { c with blk := some Y } st =
        (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J n s') ∨ (∃ e, r = .error e ∧ Q e s')) := by
  have hfits := fits_of_n hmode
  obtain ⟨r, s', hrun, hcase⟩ := wi_core_stopsW (o := 0) hb (fun j hj => by simpa using hfits j hj) Y st _ (wiFrame_ewi a)
    J Q hPa hst hJe hJh hJ0 (fun i hi s v hJ hu hR => by simpa using hY i hi s v hJ hu hR)
  rcases hcase with ⟨v', rfl, hu, hJn⟩ | ⟨d, w, rfl, hd, hQ⟩
  · exact ⟨_, _, enumr_each_with_index_unfold hms hrun, .inl ⟨_, rfl, rfl, hu, by simpa using hJe _ _ st.env hJn⟩⟩
  · exact ⟨_, _, enumr_each_with_index_err hms (fun _ h => by cases h) hrun, .inr ⟨_, rfl, hQ⟩⟩

/-- **一番内側の Enumerator（`n.times`・Range・配列の `each`）の `each_with_index { |x, i| ... }`（例外で抜けてよい形）**: 番地 `d` の
Enumerator が値の列 `ys` を渡すなら（`RevSrc.Holds`）、`ys` の `i` 番目と添字 `i` をブロックに渡す。ブロックは成功して進むか、
`break` か例外で抜けてよく、呼び出しより後ろの番地を書き換えてよい（`enumr_each_with_index_stopsE` に `revSrc_chunkStopsE` を重ねる）。 -/
theorem revSrc_each_with_index_stopsE {W : Nat → Prop} {ms : Methods} {s : RevSrc} {ys : List Value} {c : Ctx} {h : Heap}
    {d k : Nat}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#each_with_index&")
    (hs : s.Holds h d ys) (hWt : ∀ j, W j → h.length ≤ j)
    (hfuel : ys.length < c.fuel) (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807)
    (Y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop)
    (hst : HeapUpd W h st.heap)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < ys.length) s v, J i s → HeapUpd W h s.heap → seqR ys i s.heap v →
      (∃ v' s', Y [v, .int i] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', Y [v, .int i] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v, .int i] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) (blockName "Enumerator#each_with_index") [.ref "Enumerator" d]
        { c with blk := some Y } st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J ys.length s') ∨ (∃ e, r = .error e ∧ Q e s')) :=
  enumr_each_with_index_stopsE (Pa := fun _ => True) hms1
    (fun y st J Q _ => revSrc_chunkStopsE (k := k + 2) hms hs hWt hfuel y st J Q trivial) hmode Y st J Q trivial hst
    hJe hJh hJ0 hY

/-- **`reverse_each` を `m` 段重ねた Enumerator の `each_with_index { |x, i| ... }`（例外で抜けてよい形）**: 番地 `d` の Enumerator が、
一番内側（`n.times`・Range・配列の `each`）が値の列 `ys` を渡す Enumerator を `reverse_each` で `m` 段包んだものなら、`revIter m ys` の
`i` 番目と添字 `i` をブロックに渡す。ブロックは成功して進むか、`break` か例外で抜けてよく、呼び出し時のヒープの長さ `L` から `m` 個の
番地（それぞれの段が値を集める配列）を書き換えない（`enumr_each_with_index_stopsE` に `revChainS_chunkStopsE` を重ねる）。 -/
theorem revChainS_each_with_index_stopsE {W : Nat → Prop} {ms : Methods} {s : RevSrc} {ys : List Value} {c : Ctx} {h : Heap}
    {m d k L : Nat}
    (hms : EnumrFree ms) (hms3 : NoDef ms "Enumerator#reverse_each&") (hms1 : NoDef ms "Enumerator#each_with_index&")
    (hc : RevChainS h s ys m d) (hWt : ∀ j, W j → h.length ≤ j) (hL : h.length ≤ L) (hWL : ∀ i, i < m → ¬ W (L + i))
    (hfuel : ys.length < c.fuel) (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807)
    (Y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop)
    (hstL : st.heap.length = L) (hst : HeapUpd W h st.heap)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < ys.length) s v, J i s → HeapUpd W h s.heap → seqR (revIter m ys) i s.heap v →
      (∃ v' s', Y [v, .int i] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', Y [v, .int i] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v, .int i] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    ∃ r s', table ms (k + 2 * m + 5) (blockName "Enumerator#each_with_index") [.ref "Enumerator" d]
        { c with blk := some Y } st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J ys.length s') ∨ (∃ e, r = .error e ∧ Q e s')) := by
  have hb := revChainS_chunkStopsE hms hms3 hfuel hmode m d W L (k + 2) hc hWt hL hWL
  rw [show k + 2 + 2 * m + 2 = k + 2 * m + 4 by omega] at hb
  exact enumr_each_with_index_stopsE (Pa := fun H => H.length = L) hms1 hb hmode Y st J Q hstL hst hJe hJh hJ0 hY

/-- **`reverse_each` を `m` 段重ねた Enumerator の `each_with_index { |x, i| ... }`**: `revChainS_each_with_index_stopsE` の、
ブロックが例外で抜けない形。 -/
theorem revChainS_each_with_index_stopsW {W : Nat → Prop} {ms : Methods} {s : RevSrc} {ys : List Value} {c : Ctx} {h : Heap}
    {m d k L : Nat}
    (hms : EnumrFree ms) (hms3 : NoDef ms "Enumerator#reverse_each&") (hms1 : NoDef ms "Enumerator#each_with_index&")
    (hc : RevChainS h s ys m d) (hWt : ∀ j, W j → h.length ≤ j) (hL : h.length ≤ L) (hWL : ∀ i, i < m → ¬ W (L + i))
    (hfuel : ys.length < c.fuel) (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807)
    (Y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop)
    (hstL : st.heap.length = L) (hst : HeapUpd W h st.heap)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < ys.length) s v, J i s → HeapUpd W h s.heap → seqR (revIter m ys) i s.heap v →
      (∃ v' s', Y [v, .int i] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', Y [v, .int i] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E })) :
    ∃ r s', table ms (k + 2 * m + 5) (blockName "Enumerator#each_with_index") [.ref "Enumerator" d]
        { c with blk := some Y } st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J ys.length s') ∨ (∃ e, r = .error e ∧ Q e s')) :=
  revChainS_each_with_index_stopsE hms hms3 hms1 hc hWt hL hWL hfuel hmode Y st J Q hstL hst hJe hJh hJ0
    (fun i hi s v hJ hu hR => (hY i hi s v hJ hu hR).imp id .inl)

end SpinelSem
