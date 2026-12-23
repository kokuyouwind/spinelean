import SpinelSem.EnumrTwoUniqLemmas

/-!
# 値を1つ渡す Enumerator の `uniq`

docs/decisions/2026-12-08-ewo-uniq-select.md。`each` などの、受けた値をそのまま渡すメソッドを覚えた Enumerator（`ValsOther`）の
`uniq { ... }` は、`%each_pack` が渡す値を1つのままブロックに渡し、ブロックの値をキーにして、キーがはじめて出た位置の値を残す。
`enumr_uniq_two`（値を2つ渡す Enumerator）の、値を分けない形。

- `uniq_one_step`: `uniq` の本体のブロックの1回（`uniq_blk_step` に、ブロックの前後のヒープの書き換えの範囲を足した形）
- `enumr_uniq_one`（EnumrOnePredUniqLemmas.lean）: 値を1つ渡す Enumerator の `uniq { ... }` の一般の仕様。`enumr_uniq_TX` の系
-/

namespace SpinelSem

/-- **`uniq` の本体のブロックの1回**: `uniq_blk_step` に、ブロックの前後でヒープが作業用の Hash と結果の配列（番地 `L`・`L + 1`）
と `W` の外で変わらないことを足したもの。 -/
theorem uniq_one_step {call : Callee} {c : Ctx} {ub : Blk} (hc : c.blk = some ub) {W : Nat → Prop} {H0 : Heap} {L : Nat}
    (hL : H0.length ≤ L) (hW : ∀ j, W j → j < H0.length) (P : St → Prop)
    (hPe : ∀ s (e : Env), P s → P { s with env := e })
    (hPs : ∀ s j o, P s → (j = L ∨ j = L + 1) → P { s with heap := s.heap.set j o })
    {U : List (Value × Value)} {x key : Value} {s s1 : St} (hI : UniqInv L U s) (hu0 : HeapUpd W H0 s.heap)
    (hin : hashKeyIn ((U.map Prod.snd).map (fun y => (y, .bool true))) key = true)
    (hrun : ub [x] { s with env := s.env.set "%x" x } = (.ok key, s1))
    (henv : s1.env = s.env.set "%x" x)
    (hu : HeapUpd W s.heap s1.heap) (hP : P s1) :
    ∃ v s2, (blockM [enumX] [enumX, enumY, cmpVar] (denote call uniqBodyE)).run [x] c s = (.ok v, s2) ∧
      UniqInv L (uniqStep U x key) s2 ∧ HeapUpd W H0 s2.heap ∧
      HeapUpd (fun j => W j ∨ j = L ∨ j = L + 1) s.heap s2.heap ∧ P s2 := by
  obtain ⟨hL0, hL1, hr, hS, hm, hx, hy, hc'⟩ := hI
  have hm1 : List.lookup blockMarker (s.env.set "%x" x) = some (.bool true) := by
    rw [lookup_set_ne _ _ (by decide)]; exact hm
  simp [uniqBodyE, enumPushE, Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, enumS, enumR, cmpVar,
    denoteArgs_cons, denoteArgs_nil, denote, var, blockGivenM_run, hm1, env_lookup_eq, lookup_set_self, yieldM, yieldO, hc]
  obtain ⟨e', o', h', f'⟩ := s1
  simp only at henv hu hrun
  subst henv
  rw [hrun]
  have hLW : ¬ W L := fun h => by have := hW L h; omega
  have hL1W : ¬ W (L + 1) := fun h => by have := hW _ h; omega
  have hL0' := hu.getElem? hLW hL0
  have hL1' := hu.getElem? hL1W hL1
  have hS2 : List.lookup "%s" ((s.env.set "%x" x).set "%y" key) = some (.ref "Hash" L) := by
    rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hS
  have hr2 : List.lookup "%r" ((s.env.set "%x" x).set "%y" key) = some (.ref "Array" (L + 1)) := by
    rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hr
  have hhg : hashGet h' L = some (((U.map Prod.snd).map (fun y => (y, .bool true))), .nil, 0) := by
    simp [hashGet, hL0']
  have hin' : hashKeyIn (List.map ((fun y => (y, Value.bool true)) ∘ Prod.snd) U) key = true := by
    rw [← List.map_map]; exact hin
  simp [dispatch, dispatchO, enumFallback, builtinEnumPlainNames, -ownKeyArg, ownKeyArg_keyIn hin, hashSendO, hhg, hin', hS2]
  have hx2 : List.lookup "%x" ((s.env.set "%x" x).set "%y" key) = some x := by
    rw [lookup_set_ne _ _ (by decide), lookup_set_self]
  have hy2 : List.lookup "%y" ((s.env.set "%x" x).set "%y" key) = some key := lookup_set_self _ _ _
  have hm' : List.lookup "%block" s.env = some (.bool true) := hm
  have hlk : hashLookup (List.map ((fun y => (y, Value.bool true)) ∘ Prod.snd) U) key =
      if keyNorm key ∈ U.map (keyNorm ∘ Prod.snd) then some (.bool true) else none := by
    rw [← List.map_map, hashLookup_map_pair, List.map_map]
  have huu := hu0.trans hu
  simp only [hlk, hy2, hin', Option.getD_some, ite_true, ownKeyArg_keyIn hin, Bool.false_eq_true, ite_false]
  by_cases hmem : keyNorm key ∈ U.map (keyNorm ∘ Prod.snd)
  · simp only [hmem, ite_true]
    simp [handleO, excO]
    refine ⟨_, _, ⟨rfl, rfl⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, huu, hu.mono (fun j hj => .inl hj), hPe _ _ hP⟩
    · simpa [uniqStep, hmem] using hL0'
    · simpa [uniqStep, hmem] using hL1'
    all_goals simp only [restoreVars, hx, hy, hc']
    all_goals simp only [lookup_filter_ite, lookup_set_ite]
    all_goals simp [hr, hS, hm', blockMarker]
  · simp only [hmem, ite_false]
    have hins : hashInsert (List.map ((fun y => (y, Value.bool true)) ∘ Prod.snd) U) key (.bool true) =
        (((U.map Prod.snd) ++ [key]).map (fun y => (y, Value.bool true))) := by
      simp [hashInsert, hlk, hmem]
    have harr : ∀ o, arrGet (h'.set L o) (L + 1) = some (U.map Prod.fst) := by
      intro o; simp [arrGet, hL1']
    simp [hx2, hins, St.setHeap, hr2, arraySendO, harr, handleO, excO, -ownKeyArg, ownKeyArg_keyIn hin]
    have hlt : L + 1 < h'.length := by
      rcases Nat.lt_or_ge (L + 1) h'.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hL1'; cases hL1'
    have hset : ∀ (H : Heap) j o, L ≤ j → HeapUpd W H0 H → HeapUpd W H0 (H.set j o) :=
      fun H j o hj hH => ⟨by simpa using hH.1, fun q hq hw => by
        rw [List.getElem?_set_ne (by omega)]; exact hH.2 q hq hw⟩
    refine ⟨_, _, ⟨rfl, rfl⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hset _ _ _ (by omega) (hset _ _ _ (Nat.le_refl _) huu),
      ((hu.mono (fun j hj => .inl hj)).trans (HeapUpd.set (.inr (.inl rfl)) _)).trans (HeapUpd.set (.inr (.inr rfl)) _),
      hPe _ _ (hPs _ _ _ (hPs _ _ _ hP (.inl rfl)) (.inr rfl))⟩
    · have hlt0 : L < h'.length := by omega
      simp [uniqStep, hmem, hlt0]
    · simp [uniqStep, hmem, hlt]
    all_goals simp only [restoreVars, hx, hy, hc']
    all_goals simp only [lookup_filter_ite, lookup_set_ite]
    all_goals simp [hr, hS, hm', blockMarker]

end SpinelSem
