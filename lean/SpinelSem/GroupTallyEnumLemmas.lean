import SpinelSem.TallyGroupLemmas
import SpinelSem.UniqPlainLemmas

/-!
# 段階95: 状態を変えるブロックの `group_by` と、Range・`include Enumerable` の `tally`・`group_by`

docs/decisions/2026-12-05-group-tally-enum.md。`group_by`・`tally` は Enumerable の本体（`groupByBodyE`・`tallyBodyE`）が
`each` に渡すブロックで作業用の Hash に集める。Array・Range・`include Enumerable` のクラスはどれも同じ本体を通るので、
本体のブロックの1回ぶん（`group_blk_step`・`tally_step`）を一度だけ示し、`each` の形ごとの繰り返しの補題に渡す。

- `GroupAt L ps xs ks h`: ヒープ `h` の番地 `L` の Hash の組が、キー `uniqByL keyNorm ks` と値の配列の番地 `ps` の組
  （`groupEntriesP`）で、`j` 番目の値の配列の中身は `groupOf xs ks`（`eql?` でそのキーと同じキーの要素を元の順に並べた列）。
  状態を変えるブロックはヒープの末尾にオブジェクトを足してよいので、値の配列の番地は決まった形（段階94 の `groupHeap`）に
  ならない。番地はどれも `L` より後ろで互いに違う
- `group_blk_step`: `group_by` の本体のブロックの1回（利用者のブロックはヒープを書き換えてよい）
- `arr_group_by_blk_mut_inv`（段階96）: 受け手の配列も書き換えうるブロックの Array の `group_by`。`arr_group_by_blk_inv` はその系
- `arr_group_by_blk_inv`・`range_group_by_blk_inv`・`enum_group_by_blk_inv`: 状態を変えるブロックの `group_by` の一般の仕様
- `tally_step`（`TallyGroupLemmas`）: `tally` の本体のブロックの1回。段階96 から `arr_tally_eql_call`（段階94）もこれで示す
- `range_tally_call`・`enum_tally_call`: Range・`include Enumerable` のクラスの `tally`
-/

namespace SpinelSem

/-! ## `group_by` の結果の形（値の配列の番地を引数にする） -/

theorem nodup_getElem_ne {α : Type} {l : List α} (h : l.Nodup) {i j : Nat} (hi : i < l.length) (hj : j < l.length)
    (hij : i ≠ j) : l[i] ≠ l[j] := by
  have hp := List.pairwise_iff_getElem.1 h
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · exact hp i j hi hj hlt
  · exact fun e => hp j i hj hi hlt e.symm

theorem getD_of_lt {α : Type} {l : List α} {j : Nat} {d : α} (h : j < l.length) : l.getD j d = l[j] := by
  simp [List.getD_eq_getElem?_getD, h]

/-- `group_by` の Hash の組: キーの列 `K` の `j` 番目のキーの値は、番地 `ps[j]` の配列。 -/
def groupEntriesP (ps : List Nat) (K : List Value) : List (Value × Value) :=
  K.mapIdx (fun j y => (y, .ref "Array" (ps.getD j 0)))

/-- **`group_by` の途中と終わりのヒープ**: 番地 `L` の Hash の組は `groupEntriesP ps (uniqByL keyNorm ks)`（既定値 nil）で、
値の配列の番地 `ps` はどれも `L` より後ろで互いに違い、`j` 番目の配列の中身は `groupOf xs ks` の `j` 番目のキーの列。 -/
def GroupAt (L : Nat) (ps : List Nat) (xs ks : List Value) (h : Heap) : Prop :=
  h[L]? = some (.hash (groupEntriesP ps (uniqByL keyNorm ks)) .nil 0) ∧
  ps.length = (uniqByL keyNorm ks).length ∧ ps.Nodup ∧ (∀ p ∈ ps, L < p) ∧
  ∀ j (hj : j < ps.length), h[ps[j]]? = some (.arr (groupOf xs ks (keyNorm ((uniqByL keyNorm ks).getD j .nil))))

/-- `group_by` の本体のブロックの中の状態（`GroupAt` と、本体が使うローカル変数）。 -/
def GroupInv (L : Nat) (ps : List Nat) (xs ks : List Value) (s : St) : Prop :=
  GroupAt L ps xs ks s.heap ∧ List.lookup "%r" s.env = some (.ref "Hash" L) ∧
  List.lookup blockMarker s.env = some (.bool true) ∧
  List.lookup "%x" s.env = none ∧ List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none

/-- 始まり: 空の Hash。 -/
theorem groupAt_nil {L : Nat} {h : Heap} (hL : h[L]? = some (.hash [] .nil 0)) : GroupAt L [] [] [] h :=
  ⟨by simpa [groupEntriesP, uniqByL, uniqByAcc] using hL, by simp [uniqByL, uniqByAcc], List.nodup_nil, by simp,
    fun j hj => by simp at hj⟩

/-- **`GroupAt` の読み方**: キー `y` を Hash で引くと、`eql?` で同じキーが出ていれば値の配列の番地 `p`（中身は `y` と `eql?` で
同じキーの要素を元の順に並べた列）、出ていなければ none。 -/
theorem GroupAt.lookup {L : Nat} {ps : List Nat} {xs ks : List Value} {h : Heap} (hg : GroupAt L ps xs ks h) (y : Value) :
    (∃ p, hashLookup (groupEntriesP ps (uniqByL keyNorm ks)) y = some (.ref "Array" p) ∧
      h[p]? = some (.arr (groupOf xs ks (keyNorm y)))) ∨
    (keyNorm y ∉ (uniqByL keyNorm ks).map keyNorm ∧ hashLookup (groupEntriesP ps (uniqByL keyNorm ks)) y = none) := by
  obtain ⟨-, hlen, -, -, harr⟩ := hg
  rcases hashLookup_mapIdx (uniqByL keyNorm ks) (fun j => .ref "Array" (ps.getD j 0)) y with ⟨j, hj, hk, hv⟩ | ⟨hn, hv⟩
  · left
    have hj' : j < ps.length := by omega
    refine ⟨ps[j], by rw [groupEntriesP, hv, getD_of_lt hj'], ?_⟩
    rw [harr j hj', getD_of_lt hj, hk]
  · exact .inr ⟨hn, hv⟩

/-- 末尾に足しても `GroupAt` は変わらない。 -/
theorem GroupAt.append {L : Nat} {ps : List Nat} {xs ks : List Value} {h : Heap} (hg : GroupAt L ps xs ks h) (t : Heap) :
    GroupAt L ps xs ks (h ++ t) := by
  obtain ⟨hL, hlen, hnd, hgt, harr⟩ := hg
  have lt_of : ∀ {i : Nat} {o : HeapObj}, h[i]? = some o → i < h.length := fun {i o} e => by
    rcases Nat.lt_or_ge i h.length with hi | hi
    · exact hi
    · rw [List.getElem?_eq_none hi] at e; cases e
  exact ⟨by rw [List.getElem?_append_left (lt_of hL)]; exact hL, hlen, hnd, hgt,
    fun j hj => by rw [List.getElem?_append_left (lt_of (harr j hj))]; exact harr j hj⟩

/-- `group_by` の本体のブロックの式（`groupByBodyE` の `each` に渡す部分）。 -/
def groupItemE : Expr :=
  .seq (.assign enumY (.yield [.var enumX]))
    (.seq (.assign enumW (.send (.var enumR) "[]" [.var enumY]))
      (.ite (.isA (.var enumW) "Array") (enumPushE enumW (.var enumX))
        (.send (.var enumR) "[]=" [.var enumY, .arr [.var enumX]])))

theorem groupByBodyE_eq : groupByBodyE = enumNeedBlockE "group_by" (enumFoldE (.hash [.nil]) groupItemE) := rfl

theorem groupItemE_hasProcRet : groupItemE.hasProcRet = false := rfl

theorem groupEntriesP_snoc {ps : List Nat} {K : List Value} (hl : ps.length = K.length) (k : Value) (p : Nat) :
    groupEntriesP (ps ++ [p]) (K ++ [k]) = groupEntriesP ps K ++ [(k, .ref "Array" p)] := by
  apply List.ext_getElem (by simp [groupEntriesP])
  intro j h1 h2
  simp only [groupEntriesP, List.getElem_append]
  by_cases hj : j < K.length
  · have hj' : j < (K.mapIdx (fun j y => (y, Value.ref "Array" (ps.getD j 0)))).length := by simpa using hj
    simp only [hj', dite_true, List.getElem_mapIdx]
    rw [getD_of_lt (show j < (ps ++ [p]).length by simp; omega),
      getD_of_lt (show j < ps.length by omega), List.getElem_append_left (show j < ps.length by omega),
      List.getElem_append_left hj]
  · have hjK : j = K.length := by simp [groupEntriesP] at h2; omega
    subst hjK
    simp [List.getD_eq_getElem?_getD, hl]

/-- `group_by` の本体のブロックの1回（段階96 で強めた形）: 利用者のブロックを呼んでキー `key` を得て、そのキーの値の配列が
あれば `x` を足し、なければ `[x]` の新しい配列（番地はブロックの後のヒープの長さ）を作って Hash に足す。利用者のブロックは `W` の
番地を書き換え、ヒープの末尾に足してよい（`W` は `H0` の中だけ）。本体が書き換えるのは Hash の番地 `L` と値の配列の番地 `ps`
だけで、`P` はそれとローカル変数の書き換え・末尾に足すことで変わらないもの。値の配列の番地は元のままか、新しい番地を1つ足したもの。
`group_by` の値の配列と別の番地（Hash の組の配列）を `P` で追うのに使う。段階95 の形は `group_blk_step`。 -/
theorem group_blk_step_at {call : Callee} {c : Ctx} {ub : Blk} (hc : c.blk = some ub) {W : Nat → Prop} {H0 : Heap} {L : Nat}
    (hL : H0.length ≤ L) (hW : ∀ j, W j → j < H0.length) (P : St → Prop)
    (hPe : ∀ s (e : Env), P s → P { s with env := e })
    (hPa : ∀ s (t : Heap), P s → P { s with heap := s.heap ++ t })
    {ps : List Nat} (hPs : ∀ s j o, P s → (j = L ∨ j ∈ ps) → P { s with heap := s.heap.set j o }) {l kl : List Value} (hll : l.length = kl.length) {x key : Value} {s s1 : St}
    (hI : GroupInv L ps l kl s) (hu0 : HeapUpd W H0 s.heap)
    (hin : hashKeyIn (groupEntriesP ps (uniqByL keyNorm kl)) key = true)
    (hrun : ub [x] { s with env := s.env.set "%x" x } = (.ok key, s1)) (henv : s1.env = s.env.set "%x" x)
    (hu : HeapUpd W s.heap s1.heap) (hP : P s1) :
    ∃ v s2 ps', (blockM [enumX] [enumX, enumY, cmpVar] (denote call groupItemE)).run [x] c s = (.ok v, s2) ∧
      GroupInv L ps' (l ++ [x]) (kl ++ [key]) s2 ∧ HeapUpd W H0 s2.heap ∧ P s2 ∧
      (ps' = ps ∨ ps' = ps ++ [s1.heap.length]) := by
  obtain ⟨⟨hL0, hlen, hnd, hgt, harr⟩, hr, hm, hx, hy, hc'⟩ := hI
  have hm1 : List.lookup blockMarker (s.env.set "%x" x) = some (.bool true) := by
    rw [lookup_set_ne _ _ (by decide)]; exact hm
  simp [groupItemE, enumPushE, Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, enumW, enumR, cmpVar,
    denoteArgs_cons, denoteArgs_nil, denote, var, hm1, env_lookup_eq, lookup_set_self, yieldM, yieldO, hc]
  obtain ⟨e', o', h', f'⟩ := s1
  simp only at henv hu hrun hP
  subst henv
  rw [hrun]
  let K := uniqByL keyNorm kl
  have hLW : ¬ W L := fun h => by have := hW L h; omega
  have hpW : ∀ p ∈ ps, ¬ W p := fun p hp h => by have := hW p h; have := hgt p hp; omega
  have hL0' := hu.getElem? hLW hL0
  have harr' : ∀ j (hj : j < ps.length), h'[ps[j]]? = some (.arr (groupOf l kl (keyNorm (K.getD j .nil)))) :=
    fun j hj => hu.getElem? (hpW _ (List.getElem_mem hj)) (harr j hj)
  have hplt : ∀ p ∈ ps, p < h'.length := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    rcases Nat.lt_or_ge ps[j] h'.length with h | h
    · exact h
    · have := harr' j hj; rw [List.getElem?_eq_none h] at this; cases this
  have hLlt : L < h'.length := by
    rcases Nat.lt_or_ge L h'.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hL0'; cases hL0'
  have hr2 : List.lookup "%r" ((s.env.set "%x" x).set "%y" key) = some (.ref "Hash" L) := by
    rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hr
  have hhg : hashGet h' L = some (groupEntriesP ps K, .nil, 0) := by simp [hashGet, hL0', K]
  have hm' : List.lookup "%block" s.env = some (.bool true) := hm
  have huu := hu0.trans hu
  have hinK : hashKeyIn (groupEntriesP ps K) key = true := hin
  have hnodupK : (K.map keyNorm).Nodup := uniqByL_keys_nodup keyNorm kl
  rcases hashLookup_mapIdx K (fun j => .ref "Array" (ps.getD j 0)) key with ⟨j, hj, hk, hv⟩ | ⟨hn, hv⟩
  · -- キーがもう出ている: 値の配列に足す
    have hjp : j < ps.length := by rw [hlen]; exact hj
    have hv' : hashLookup (groupEntriesP ps K) key = some (.ref "Array" ps[j]) := by
      rw [groupEntriesP, hv, getD_of_lt hjp]
    have hkm : keyNorm key ∈ K.map keyNorm := List.mem_map.2 ⟨K[j], List.getElem_mem hj, hk⟩
    have harrj : arrGet h' ps[j] = some (groupOf l kl (keyNorm key)) := by
      simp only [arrGet]; rw [harr' j hjp, getD_of_lt hj, hk]
    have hisa : "Array" ∈ classAncestors (Value.ref "Array" ps[j]).className := by simp [Value.className, classAncestors]
    simp [bindO, dispatch, dispatchO, enumFallback, builtinEnumPlainNames, hashSendO, hhg, hinK, hr2, hv', isAVH, isAV,
      reservedClassNames, arraySendO, harrj, St.setHeap, handleO, excO, hisa, lookup_set_ite]
    refine ⟨_, _, ⟨rfl, rfl⟩, ps, ⟨⟨?_, ?_, hnd, hgt, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [List.getElem?_set_ne (by have := hgt _ (List.getElem_mem hjp); omega)]
      simpa [uniqByL_snoc, hkm, K] using hL0'
    · simpa [uniqByL_snoc, hkm, K] using hlen
    · intro m hm2
      have hK' : uniqByL keyNorm (kl ++ [key]) = K := by simp [uniqByL_snoc, hkm, K]
      rw [hK', groupOf_snoc hll]
      by_cases hmj : m = j
      · subst hmj
        rw [List.getElem?_set_self (hplt _ (List.getElem_mem hm2)), getD_of_lt hj, hk]
        simp
      · have hne : ps[m] ≠ ps[j] := nodup_getElem_ne hnd hm2 hjp hmj
        have hmK : m < K.length := by show m < (uniqByL keyNorm kl).length; omega
        have hkne : ¬ keyNorm key = keyNorm K[m] := by
          rw [← hk]
          intro e
          have hp := List.pairwise_iff_getElem.1 hnodupK
          rcases Nat.lt_or_gt_of_ne hmj with hlt | hlt
          · exact hp m j (by simpa using hmK) (by simpa using hj) hlt (by simpa using e.symm)
          · exact hp j m (by simpa using hj) (by simpa using hmK) hlt (by simpa using e)
        rw [List.getElem?_set_ne (Ne.symm hne), harr' m hm2, getD_of_lt hmK, show (if keyNorm key = keyNorm K[m] then [x] else []) = [] from by simp [hkne], List.append_nil]
    all_goals try (simp only [restoreVars, hx, hy, hc']; simp only [lookup_filter_ite, lookup_set_ite]; simp [hr, hm', blockMarker])
    · exact HeapUpd.set_ge _ (by have := hgt _ (List.getElem_mem hjp); omega) huu
    · exact hPe _ _ (hPs _ _ _ hP (.inr (List.getElem_mem hjp)))
    · exact .inl rfl
  · -- はじめて出たキー: `[x]` の新しい配列を作って Hash に足す
    have hv' : hashLookup (groupEntriesP ps K) key = none := hv
    have hkm : keyNorm key ∉ K.map keyNorm := hn
    have hhg2 : hashGet (h' ++ [.arr [x]]) L = some (groupEntriesP ps K, .nil, 0) := by
      simp [hashGet, List.getElem?_append_left hLlt, hL0', K]
    have hins : hashInsert (groupEntriesP ps K) key (.ref "Array" h'.length) =
        groupEntriesP (ps ++ [h'.length]) (K ++ [key]) := by
      rw [groupEntriesP_snoc (by simpa [K] using hlen)]; simp [hashInsert, hv']
    have hnil : isAVH h' Value.nil "Array" = false := by
      have : ¬"Array" ∈ classAncestors Value.nil.className := by decide
      simp [isAVH, isAV, reservedClassNames, this]
    have hin2 : hashKeyIn (groupEntriesP ps K) key = true := hin
    simp [bindO, dispatch, dispatchO, enumFallback, builtinEnumPlainNames, hashSendO, hhg, hinK, hr2, hv', hnil, arrLit,
      allocO, hhg2, hins, St.setHeap, handleO, excO, lookup_set_ite]
    have hK' : uniqByL keyNorm (kl ++ [key]) = K ++ [key] := by simp [uniqByL_snoc, hkm, K]
    refine ⟨_, _, ⟨rfl, rfl⟩, ps ++ [h'.length], ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [hK']; simp [List.getElem?_set_self (show L < (h' ++ [HeapObj.arr [x]]).length by simp; omega)]
    · rw [hK']; simpa [K] using hlen
    · rw [List.nodup_append]
      refine ⟨hnd, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, ?_⟩
      intro a ha b hb e
      simp at hb; subst hb; subst e
      exact Nat.lt_irrefl _ (hplt _ ha)
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact hgt p hp
      · simp at hp; omega
    · intro m hm2
      rw [hK', groupOf_snoc hll]
      by_cases hmn : m < ps.length
      · have hpm : ps[m] < h'.length := hplt _ (List.getElem_mem hmn)
        have hmK : m < K.length := by show m < (uniqByL keyNorm kl).length; omega
        rw [List.getElem_append_left hmn, List.getElem?_set_ne (by have := hgt _ (List.getElem_mem hmn); omega),
          List.getElem?_append_left hpm, harr' m hmn, getD_of_lt hmK, getD_of_lt (show m < (K ++ [key]).length by simp; omega),
          List.getElem_append_left hmK]
        have hkne : ¬ keyNorm key = keyNorm K[m] :=
          fun e => hkm (List.mem_map.2 ⟨K[m], List.getElem_mem hmK, e.symm⟩)
        rw [show (if keyNorm key = keyNorm K[m] then [x] else []) = [] from by simp [hkne], List.append_nil]
      · have hm3 : m = ps.length := by simp at hm2; omega
        subst hm3
        have hK2 : (K ++ [key]).getD ps.length .nil = key := by
          rw [hlen]; simp [List.getD_eq_getElem?_getD, K]
        rw [List.getElem_append_right (Nat.le_refl _), hK2, groupOf_eq_nil hkm]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        rw [List.getElem?_set_ne (show L ≠ h'.length by omega)]; simp
    all_goals try (simp only [restoreVars, hx, hy, hc']; simp only [lookup_filter_ite, lookup_set_ite]; simp [hr, hm', blockMarker])
    · exact HeapUpd.set_ge _ hL (huu.trans (HeapUpd.append _ _ _))
    · exact hPe _ _ (hPs _ _ _ (hPa _ _ hP) (.inl rfl))
    · exact .inr rfl

/-- `group_by` の本体のブロックの1回: 利用者のブロックを呼んでキー `key` を得て、そのキーの値の配列があれば `x` を足し、
なければ `[x]` の新しい配列を作って Hash に足す。利用者のブロックは `W` の番地を書き換え、ヒープの末尾に足してよい（`W` は
`H0` の中だけ）。本体が書き換えるのは `L` 以降の番地だけで、`P` はそれとローカル変数の書き換え・末尾に足すことで変わらないもの。
段階96 から `group_blk_step_at` の系（主張は段階95 のまま）。 -/
theorem group_blk_step {call : Callee} {c : Ctx} {ub : Blk} (hc : c.blk = some ub) {W : Nat → Prop} {H0 : Heap} {L : Nat}
    (hL : H0.length ≤ L) (hW : ∀ j, W j → j < H0.length) (P : St → Prop)
    (hPe : ∀ s (e : Env), P s → P { s with env := e })
    (hPa : ∀ s (t : Heap), P s → P { s with heap := s.heap ++ t })
    (hPs : ∀ s j o, P s → L ≤ j → P { s with heap := s.heap.set j o })
    {ps : List Nat} {l kl : List Value} (hll : l.length = kl.length) {x key : Value} {s s1 : St}
    (hI : GroupInv L ps l kl s) (hu0 : HeapUpd W H0 s.heap)
    (hin : hashKeyIn (groupEntriesP ps (uniqByL keyNorm kl)) key = true)
    (hrun : ub [x] { s with env := s.env.set "%x" x } = (.ok key, s1)) (henv : s1.env = s.env.set "%x" x)
    (hu : HeapUpd W s.heap s1.heap) (hP : P s1) :
    ∃ v s2 ps', (blockM [enumX] [enumX, enumY, cmpVar] (denote call groupItemE)).run [x] c s = (.ok v, s2) ∧
      GroupInv L ps' (l ++ [x]) (kl ++ [key]) s2 ∧ HeapUpd W H0 s2.heap ∧ P s2 := by
  obtain ⟨v, s2, ps', h, hI2, hu2, hP2, -⟩ := group_blk_step_at (call := call) hc hL hW P hPe hPa
    (fun s j o hP hj => hPs s j o hP (hj.elim (fun h => Nat.le_of_eq h.symm) (fun hj => Nat.le_of_lt (hI.1.2.2.2.1 j hj))))
    hll hI hu0 hin hrun henv hu hP
  exact ⟨v, s2, ps', h, hI2, hu2, hP2⟩

/-- `group_by` の繰り返しの `i` 回目の前の状態: 本体の状態（値の配列の番地 `ps` がある）、ヒープは `W` の番地だけを書き換えて
末尾を伸ばしたもの、利用者の不変条件 `J i`。 -/
def GroupIter (L : Nat) (W : Nat → Prop) (H0 : Heap) (J : Nat → St → Prop) (xs ks : List Value) (i : Nat) (s : St) : Prop :=
  (∃ ps, GroupInv L ps (xs.take i) (ks.take i) s) ∧ HeapUpd W H0 s.heap ∧ J i s

/-- 前から `i` 個のキーの `group_by` の Hash で、`ks[i]` を引いてよい（NaN は列の中に多くても1つ）。 -/
theorem group_hin {ks : List Value} (hkey : ∀ v ∈ ks, hashKeyLike v = true) (hnan : ks.countP isNaNKey ≤ 1) {i : Nat}
    (hi : i < ks.length) (ps : List Nat) :
    hashKeyIn (groupEntriesP ps (uniqByL keyNorm (ks.take i))) ks[i] = true :=
  hashKeyIn_of_prefix hkey hnan hi (fun p hp => by
    have h1 : p.1 ∈ (groupEntriesP ps (uniqByL keyNorm (ks.take i))).map Prod.fst := List.mem_map_of_mem hp
    rw [groupEntriesP, mapIdx_fst] at h1
    exact (uniqByL_sublist _ _).subset h1)

/-- `group_by` の繰り返しの1回（`GroupIter` を進める）。利用者のブロックは `i` 番目の要素を受けてキー `ks[i]` を返し、`J i` を
`J (i + 1)` に進める。 -/
theorem group_iter_step {call : Callee} {c : Ctx} {ub : Blk} (hc : c.blk = some ub) {W : Nat → Prop} {H0 : Heap}
    (hW : ∀ j, W j → j < H0.length) {J : Nat → St → Prop}
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJa : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJs : ∀ i s j o, J i s → H0.length ≤ j → J i { s with heap := s.heap.set j o })
    {xs ks : List Value} (hlen : ks.length = xs.length) (hkey : ∀ v ∈ ks, hashKeyLike v = true) (hnan : ks.countP isNaNKey ≤ 1)
    (hblk : ∀ i (hi : i < xs.length) s, J i s → HeapUpd W H0 s.heap →
      ∃ s', ub [xs[i]] s = (.ok (ks[i]'(by omega)), s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s')
    {i : Nat} (hi : i < xs.length) {s : St} (hI : GroupIter H0.length W H0 J xs ks i s) :
    ∃ v s2, (blockM [enumX] [enumX, enumY, cmpVar] (denote call groupItemE)).run [xs[i]] c s = (.ok v, s2) ∧
      GroupIter H0.length W H0 J xs ks (i + 1) s2 := by
  obtain ⟨⟨ps, hG⟩, hu, hJ⟩ := hI
  obtain ⟨s1, hrun, henv, hu1, hJ1⟩ := hblk i hi { s with env := s.env.set "%x" xs[i] } (hJe _ _ _ hJ) hu
  have hik : i < ks.length := by omega
  obtain ⟨v, s2, ps', h, hI2, hu2, hJ2⟩ := group_blk_step (call := call) hc (L := H0.length) (Nat.le_refl _) hW (J (i + 1))
    (hJe _) (hJa _) (hJs _) (by simp; omega) hG hu (group_hin hkey hnan hik ps) hrun henv hu1 hJ1
  refine ⟨v, s2, h, ⟨ps', ?_⟩, hu2, hJ2⟩
  rwa [take_succ_snoc hi, take_succ_snoc hik]

/-! ## 組み込みの Array・Range の `group_by`（状態を変えるブロック） -/

/-- **組み込みの Array の `group_by`（受け手の配列も書き換えうるブロック、段階96）**: ブロックが元の配列 `b` を書き換えると、
読む要素も回数も変わる（`each` は毎回いまの配列の `i` 番目を読み直す）。`i` 番目を渡す前（不変条件 `J i`）に配列の `i` 番目が
`xs[i]` で、`J xs.length` のもとで配列の長さが `xs.length` 以下（そこで終わる）なら、ブロックが `i` 番目の要素を受けて Hash の
キーにできる種類の値 `ks[i]`（`hashKeyLike`。NaN は列の中に多くても1つ）を返し `J i` を `J (i + 1)` に進めるとき、`group_by` は
新しい Hash（番地 `st.heap.length`）を返し、その組と値の配列は `GroupAt`。`J xs.length` が成り立つ。ブロックは呼び出し元の変数
（`frames`）・出力・ヒープの `W` の番地（元の配列 `b` を含めてよい）を書き換え、ヒープの末尾に足してよい。`J` は、ローカル変数
（`env`）、ヒープの末尾に足すこと、`st.heap.length` 以降の番地の書き換えで変わらないものにする。
元の配列を書き換えないなら `arr_group_by_blk_inv` になる（`uniq` の `arr_uniq_blk_mut_inv` と同じ形）。 -/
theorem arr_group_by_blk_mut_inv {ms : Methods} {k b : Nat} {xs ks : List Value} {c : Ctx} {st : St} {ub : Blk}
    {W : Nat → Prop} {J : Nat → St → Prop}
    (hms : NoDef ms "Array#group_by&") (hc : c.blk = some ub) (hfuel : xs.length < c.fuel)
    (hlen : ks.length = xs.length) (hkey : ∀ v ∈ ks, hashKeyLike v = true) (hnan : ks.countP isNaNKey ≤ 1)
    (hW : ∀ j, W j → j < st.heap.length)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJa : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJs : ∀ i s j o, J i s → st.heap.length ≤ j → J i { s with heap := s.heap.set j o })
    (hJ0 : J 0 st)
    (hcur : ∀ i (hi : i < xs.length) s, J i s → HeapUpd W st.heap s.heap →
      ∃ zs, arrGet s.heap b = some zs ∧ zs[i]? = some xs[i])
    (hend : ∀ s, J xs.length s → HeapUpd W st.heap s.heap → ∃ zs, arrGet s.heap b = some zs ∧ zs.length ≤ xs.length)
    (hblk : ∀ i (hi : i < xs.length) s, J i s → HeapUpd W st.heap s.heap →
      ∃ s', ub [xs[i]] s = (.ok (ks[i]'(by omega)), s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') :
    ∃ s' ps, table ms (k + 1) (blockName (methodKey "Array" "group_by")) [.ref "Array" b] c st =
      (.ok (.ref "Hash" st.heap.length), s') ∧ s'.env = st.env ∧ HeapUpd W st.heap s'.heap ∧
      GroupAt st.heap.length ps xs ks s'.heap ∧ J xs.length s' := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrGroupBy, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [groupByBodyE_eq, enumMethod, withHomeO, catchRetO, enumFoldE, enumEachE, enumNeedBlockE,
    Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, groupItemE_hasProcRet]
  simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, enumR, denoteArgs_nil,
    denoteArgs_cons, blockGivenM_run, blockMarker, hashLit, hashLitO, hashLitKeysOk, hashPairs, allocO]
  rw [sendBlock_array]
  generalize hBK : (fun ws s => (blockM [enumX] [enumX, enumY, cmpVar] (denote (table ms k) groupItemE)).run ws c s) = BK
  let L := st.heap.length
  let I : Nat → St → Prop := GroupIter L W st.heap J xs ks
  let E0 : Env := [("%r", Value.ref "Hash" L), ("%block", Value.bool true), ("self", Value.ref "Array" b)]
  have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.hash [] .nil 0], frames := st.frames } :=
    ⟨⟨[], groupAt_nil (by simp [L]), rfl, rfl, rfl, rfl, rfl⟩, HeapUpd.append _ _ _, hJe _ _ _ (hJa _ _ _ hJ0)⟩
  have hE := each_arr_mut (mode := c.mode) (N := xs.length) (blk := BK) I (fun _ _ => False)
      (fun i hi s hI => by
        obtain ⟨zs, hz, hx⟩ := hcur i hi s hI.2.2 hI.2.1
        rw [← hBK]
        exact ⟨zs, xs[i], hz, hx, .inl (group_iter_step (call := table ms k) hc hW hJe hJa hJs hlen hkey hnan hblk hi hI)⟩)
      (fun s hI => hend s hI.2.2 hI.2.1) hfuel h0
  obtain ⟨s', h, ⟨ps, hG, hr, -⟩, hu, hJ⟩ := hE.resolve_right (fun ⟨_, _, _, hf⟩ => hf)
  simp only [E0, L] at h
  rw [h]
  refine ⟨{ env := st.env, out := s'.out, heap := s'.heap, frames := s'.frames }, by simp [bindO, hr, L], rfl, hu, ⟨ps, ?_⟩,
    hJe _ _ _ hJ⟩
  simpa [List.take_of_length_le (Nat.le_refl _), List.take_of_length_le (show ks.length ≤ xs.length by omega)] using hG

/-- **組み込みの Array の `group_by`（状態を変えるブロック、段階95）**: ブロックが `i` 番目の要素を受けて Hash のキーにできる
種類の値 `ks[i]`（`hashKeyLike`。NaN は列の中に多くても1つ）を返し、不変条件 `J i` を `J (i + 1)` に進めるなら、`group_by` は
新しい Hash（番地 `st.heap.length`）を返し、その組と値の配列は `GroupAt`（キーは `uniqByL keyNorm ks`、`j` 番目のキーの値は
`eql?` でそのキーと同じキーの要素を元の順に並べた配列）。`J xs.length` が成り立つ。ブロックは呼び出し元の変数（`frames`）・出力・
ヒープの `W` の番地を書き換え、ヒープの末尾に足してよい。`W` には元の配列の番地 `b` を入れない。`J` は、ローカル変数（`env`）、
ヒープの末尾に足すこと、`st.heap.length` 以降の番地の書き換え（`group_by` が作る Hash と値の配列）で変わらないものにする。
状態を変えないブロックで値の配列の番地まで決めた形は `arr_group_by_eql_call`（段階94）。段階96 から
`arr_group_by_blk_mut_inv` の系（主張は段階95 のまま）。 -/
theorem arr_group_by_blk_inv {ms : Methods} {k b : Nat} {xs ks : List Value} {c : Ctx} {st : St} {ub : Blk}
    {W : Nat → Prop} {J : Nat → St → Prop}
    (hms : NoDef ms "Array#group_by&") (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hlen : ks.length = xs.length) (hkey : ∀ v ∈ ks, hashKeyLike v = true) (hnan : ks.countP isNaNKey ≤ 1)
    (hW : ∀ j, W j → j < st.heap.length ∧ j ≠ b)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJa : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJs : ∀ i s j o, J i s → st.heap.length ≤ j → J i { s with heap := s.heap.set j o })
    (hJ0 : J 0 st)
    (hblk : ∀ i (hi : i < xs.length) s, J i s → HeapUpd W st.heap s.heap →
      ∃ s', ub [xs[i]] s = (.ok (ks[i]'(by omega)), s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') :
    ∃ s' ps, table ms (k + 1) (blockName (methodKey "Array" "group_by")) [.ref "Array" b] c st =
      (.ok (.ref "Hash" st.heap.length), s') ∧ s'.env = st.env ∧ HeapUpd W st.heap s'.heap ∧
      GroupAt st.heap.length ps xs ks s'.heap ∧ J xs.length s' :=
  arr_group_by_blk_mut_inv hms hc hfuel hlen hkey hnan (fun j hj => (hW j hj).1) hJe hJa hJs hJ0
    (fun _ hi _ _ hu => ⟨xs, hu.arrGet (fun hb => (hW b hb).2 rfl) ha, List.getElem?_eq_getElem hi⟩)
    (fun _ _ hu => ⟨xs, hu.arrGet (fun hb => (hW b hb).2 rfl) ha, Nat.le_refl _⟩) hblk

/-- `keyNorm` でそろえてどれも違う列の `tally` は、どの要素も数 1。 -/
theorem tallyEql_of_nodup {xs : List Value} (h : (xs.map keyNorm).Nodup) : tallyEql xs = xs.map (fun v => (v, .int 1)) := by
  rw [tallyEql, uniqByL_of_nodup h]
  apply List.map_congr_left
  intro y hy
  have : keyCnt xs (keyNorm y) = 1 := by
    have e : keyCnt xs (keyNorm y) = (xs.map keyNorm).count (keyNorm y) := by
      simp [keyCnt, List.count, List.countP_map, Function.comp_def]
    rw [e]
    have h1 := List.nodup_iff_count.1 h (keyNorm y)
    have h2 := List.count_pos_iff.2 (List.mem_map_of_mem (f := keyNorm) hy)
    omega
  simp [this]

/-- Integer の Range の値は `keyNorm` でそろえてもどれも違う。 -/
theorem rangeVals_keys_nodup (lo up : Int) (x : Bool) : ((rangeVals lo up x).map keyNorm).Nodup := by
  simp only [rangeVals, List.map_map]
  exact List.Pairwise.map _ (fun i j hij h => hij (by simp [keyNorm] at h; omega)) List.nodup_range

/-! ## Range・`include Enumerable` の `tally` -/

theorem builtinEnumTarget_rangeTally :
    builtinEnumTarget? "Range#tally" = some (enumMethod "Range" "tally" [cmpA] [enumOptU] tallyBodyE, false) := by
  with_unfolding_all rfl

/-- **組み込みの Range の `tally`（段階95）**: Integer の Range の値 `rangeVals lo up x` はどれも違うので、`tally` はどの値も
数 1 の組の新しい Hash（既定値 nil、ヒープの末尾）を返す。出力は変えない。前提は、範囲の長さが繰り返しの上限より小さいこと。 -/
theorem range_tally_call {ms : Methods} {k : Nat} {lo up : Int} {x : Bool} {c : Ctx} {st : St}
    (hms : NoDef ms "Range#tally") (hfuel : rangeLen lo up x < c.fuel) :
    table ms (k + 1) (methodKey "Range" "tally") [.range lo up x] c st =
      (.ok (.ref "Hash" st.heap.length),
        { st with heap := st.heap ++ [.hash ((rangeVals lo up x).map (fun v => (v, .int 1))) .nil 0] }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_rangeTally, invokeBuiltinO, invokeDefO, Methods.find?]
  simp [tallyBodyE_eq, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumOptU, tallyItemE_hasProcRet]
  generalize hB : Expr.seq _ _ = B
  let xs := rangeVals lo up x
  have key : ∃ S, denote (table ms k) B c
      { env := [(selfKey, Value.range lo up x)], out := st.out, heap := st.heap, frames := st.frames } =
      (.ok (.ref "Hash" st.heap.length), S) ∧ S.out = st.out ∧ S.heap = st.heap ++ [.hash (tallyEql xs) .nil 0] := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, enumU, denoteArgs_nil,
      denoteArgs_cons, hashLit, hashLitO, hashLitKeysOk, hashPairs, allocO]
    rw [sendBlock_range]
    generalize hBK : (fun ws s => (blockM [enumX] [enumX, enumY, cmpVar] (denote (table ms k) tallyItemE)).run ws c s) = BK
    let I : Nat → St → Prop := fun i s => TallyInv st.heap (xs.take i) s ∧ s.out = st.out ∧ s.frames = st.frames
    have hstep : ∀ i (hi : i < xs.length) s, I i s →
        (∃ v s', BK [xs[i]] s = (.ok v, s') ∧ I (i + 1) s') ∨ (∃ e s', BK [xs[i]] s = (.error e, s') ∧ False) := by
      intro i hi s ⟨hI, ho, hf⟩
      subst hBK
      left
      have hxi : xs[i] = .int (lo + i) := rangeVals_getElem _ _ _ _ hi
      have hin : hashKeyIn (tallyEql (xs.take i)) xs[i] = true := by rw [hxi]; rfl
      have hcnt : keyCnt (xs.take i) (keyNorm xs[i]) = 0 := by
        apply keyCnt_eq_zero
        intro hm
        obtain ⟨y, hy, hyk⟩ := List.mem_map.1 hm
        have hy' := (uniqByL_sublist _ _).subset hy
        have hnd := rangeVals_keys_nodup lo up x
        obtain ⟨m, hm, hmy⟩ := List.getElem_of_mem hy'
        have hmi : m < i := by simp at hm; omega
        have hne := nodup_getElem_ne hnd (i := m) (j := i) (by simp; simp [xs] at hi; omega) (by simpa [xs] using hi)
          (by omega)
        simp only [List.getElem_map] at hne
        apply hne
        rw [← hmy, List.getElem_take] at hyk
        exact hyk
      obtain ⟨v, s2, h, hI2, ho2, hf2⟩ := tally_step (call := table ms k) (c := c) hI hin
        (by rw [hcnt]; exact fits_of_or (.inr ⟨by decide, by decide⟩))
      refine ⟨v, s2, h, ?_, ho2.trans ho, hf2.trans hf⟩
      rwa [take_succ_snoc hi]
    let E0 : Env := [("%r", Value.ref "Hash" st.heap.length), ("%a", Value.nil), ("%u", Value.bool true), ("self", Value.range lo up x)]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.hash [] .nil 0], frames := st.frames } :=
      ⟨⟨by simp [tallyEql, uniqByL, uniqByAcc], rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    rcases each_range_stops' (mode := c.mode) rfl I (fun _ _ => False) hstep (by simpa [xs] using hfuel) h0 with
      ⟨s', h, ⟨hsh, hr, -⟩, ho, -⟩ | ⟨_, _, _, hf⟩
    · simp only [E0] at h
      rw [h]
      refine ⟨s', by simp [bindO, hr], ho, ?_⟩
      rw [hsh, List.take_of_length_le (Nat.le_refl _)]
    · exact hf.elim
  obtain ⟨S, h1, h2, h3⟩ := key
  rw [h1]
  have : tallyEql xs = (rangeVals lo up x).map (fun v => (v, .int 1)) := tallyEql_of_nodup (rangeVals_keys_nodup lo up x)
  cases S; simp_all

/-- **`include Enumerable` のクラスの `tally`（段階95）**: クラス `C` の `each` が、受け手を読み直しながら要素 `xs` を順に渡す
（`EachYieldsMW`）とし、`tally` を呼ぶ前のヒープの末尾を伸ばしただけのヒープでは各回の条件 `Cur i` と終わりの条件 `Fin` が
成り立つとする。要素がどれも Hash のキーにできる種類の値（`hashKeyLike`）で、NaN が多くても1つなら、`tally` は組 `tallyEql xs`・
既定値 nil の新しい Hash をヒープの末尾に置いて返す。出力とローカル変数は変えない。数え上げの途中の値が整数のモードに収まることを
前提にする。 -/
theorem enum_tally_mw_call {ms : Methods} {k : Nat} {C : String} {fs : List (String × Value)} {xs : List Value} {c : Ctx}
    {st : St} {Cur : Nat → Heap → Prop} {Fin : Heap → Prop}
    (hf : ms.find? (methodKey C "tally") = some (enumMethod C "tally" [cmpA] [enumOptU] tallyBodyE))
    (he : EachYieldsMW ms k C (.obj C fs) xs Cur Fin c)
    (hcur : ∀ i (_ : i < xs.length) h, HeapUpd (fun _ => False) st.heap h → Cur i h)
    (hfin : ∀ h, HeapUpd (fun _ => False) st.heap h → Fin h)
    (hkey : ∀ v ∈ xs, hashKeyLike v = true) (hnan : xs.countP isNaNKey ≤ 1)
    (hfit : ∀ i, i ≤ xs.length → Fits c.mode (i : Int)) :
    table ms (k + 2) (methodKey C "tally") [.obj C fs] c st =
      (.ok (.ref "Hash" st.heap.length), { st with heap := st.heap ++ [.hash (tallyEql xs) .nil 0] }) := by
  rw [table_succ]
  simp only [invokeO, hf]
  simp [tallyBodyE_eq, enumMethod, invokeDefO, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE,
    enumEachE, defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumOptU, tallyItemE_hasProcRet]
  simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, enumU, denoteArgs_nil,
    denoteArgs_cons, hashLit, hashLitO, hashLitKeysOk, hashPairs, allocO]
  rw [sendBlock_obj _ _ _ (by decide)]
  simp only [blockM]
  generalize hY : yieldBlkO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 1)) tallyItemE c) = Y
  let I : Nat → St → Prop := fun i s => TallyInv st.heap (xs.take i) s ∧ s.out = st.out ∧ s.frames = st.frames
  let J' : Nat → St → Prop := fun i s => ∃ E, s.frames = E :: st.frames ∧
    I i { env := E, out := s.out, heap := s.heap, frames := st.frames }
  let E0 : Env := [("%r", Value.ref "Hash" st.heap.length), ("%a", Value.nil), ("%u", Value.bool true), ("self", Value.obj C fs)]
  let S0 : St := { env := E0, out := st.out, heap := st.heap ++ [.hash [] .nil 0], frames := st.frames }
  have h0 : I 0 S0 := ⟨⟨by simp [S0, tallyEql, uniqByL, uniqByAcc], rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  have hupd : ∀ (h : Heap) l, h = st.heap ++ [.hash (tallyEql l) .nil 0] → HeapUpd (fun _ => False) st.heap h :=
    fun h l e => by rw [e]; exact HeapUpd.append _ _ _
  obtain ⟨r, s', hcall, -, E', hsF', ⟨hsh, hr, -⟩, ho, -⟩ := he Y { S0 with frames := S0.env :: S0.frames } J'
    (fun i s e h => h) ⟨E0, rfl, h0⟩ (fun i hi s ⟨_, _, hT, _⟩ => hcur i hi s.heap (hupd _ _ hT.1))
      (fun s ⟨_, _, hT, _⟩ => hfin s.heap (hupd _ _ hT.1)) (by
      intro i hi s ⟨E, hsF, hI, ho, _⟩
      subst hY
      have hcnt : keyCnt (xs.take i) (keyNorm xs[i]) ≤ i := by
        have := keyCnt_le (xs.take i) (keyNorm xs[i]); simp at this; omega
      obtain ⟨v, s2, h, hI2, ho2, hf2⟩ := tally_step (call := table ms (k + 1)) (c := c) hI (tally_hin hkey hnan hi)
        (by exact_mod_cast hfit _ (by omega))
      refine ⟨v, { s2 with env := s.env, frames := s2.env :: s2.frames }, yieldBlkO_of_blockO hsF h, rfl,
        s2.env, by rw [hf2], ?_⟩
      obtain ⟨e2, o2, h2, f2⟩ := s2
      simp only at hf2 ho2; subst hf2
      refine ⟨?_, ho2.trans ho, rfl⟩
      rw [take_succ_snoc hi]; exact hI2)
  have hcb : { c with blk := some Y } = ({ mode := c.mode, fuel := c.fuel, blk := some Y } : Ctx) := rfl
  rw [← hcb, callBlockO_ok hcall hsF']
  rw [List.take_of_length_le (Nat.le_refl _)] at hsh
  simp only at hsh ho
  simp [bindO, hr]
  exact ⟨ho, hsh⟩

/-- **`include Enumerable` のクラスの `tally`（段階95）**: `each` がブロックに状態を変えさせてよい形（`EachYieldsW`）なら、
`tally` は組 `tallyEql xs`・既定値 nil の新しい Hash を返す。`enum_tally_mw_call` の系。 -/
theorem enum_tally_call {ms : Methods} {k : Nat} {C : String} {fs : List (String × Value)} {xs : List Value} {c : Ctx}
    {st : St}
    (hf : ms.find? (methodKey C "tally") = some (enumMethod C "tally" [cmpA] [enumOptU] tallyBodyE))
    (he : EachYieldsW ms k C (.obj C fs) xs c)
    (hkey : ∀ v ∈ xs, hashKeyLike v = true) (hnan : xs.countP isNaNKey ≤ 1)
    (hfit : ∀ i, i ≤ xs.length → Fits c.mode (i : Int)) :
    table ms (k + 2) (methodKey C "tally") [.obj C fs] c st =
      (.ok (.ref "Hash" st.heap.length), { st with heap := st.heap ++ [.hash (tallyEql xs) .nil 0] }) :=
  enum_tally_mw_call hf (eachYieldsMW_of_eachYieldsW he (fun _ _ => True) (fun _ => True)) (fun _ _ _ _ => trivial)
    (fun _ _ => trivial) hkey hnan hfit

theorem builtinEnumTarget_rangeGroupBy :
    builtinEnumTarget? "Range#group_by&" = some (enumMethod "Range" "group_by" [] [] groupByBodyE, true) := by
  with_unfolding_all rfl

/-- **組み込みの Range の `group_by`（状態を変えるブロック、段階95）**: Range の値 `xs = rangeVals lo up x` について、ブロックが
`i` 番目の値を受けて Hash のキーにできる種類の値 `ks[i]` を返し、不変条件 `J i` を `J (i + 1)` に進めるなら、`group_by` は
新しい Hash（番地 `st.heap.length`）を返し、その組と値の配列は `GroupAt`。`J xs.length` が成り立つ。ブロックと `J` の条件は
`arr_group_by_blk_inv` と同じ（`W` は `st.heap` の中だけ）。 -/
theorem range_group_by_blk_inv {ms : Methods} {k : Nat} {lo up : Int} {x : Bool} {xs ks : List Value} {c : Ctx} {st : St}
    {ub : Blk} {W : Nat → Prop} {J : Nat → St → Prop}
    (hms : NoDef ms "Range#group_by&") (hc : c.blk = some ub) (hxs : rangeVals lo up x = xs) (hfuel : xs.length < c.fuel)
    (hlen : ks.length = xs.length) (hkey : ∀ v ∈ ks, hashKeyLike v = true) (hnan : ks.countP isNaNKey ≤ 1)
    (hW : ∀ j, W j → j < st.heap.length)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJa : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJs : ∀ i s j o, J i s → st.heap.length ≤ j → J i { s with heap := s.heap.set j o })
    (hJ0 : J 0 st)
    (hblk : ∀ i (hi : i < xs.length) s, J i s → HeapUpd W st.heap s.heap →
      ∃ s', ub [xs[i]] s = (.ok (ks[i]'(by omega)), s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') :
    ∃ s' ps, table ms (k + 1) (blockName (methodKey "Range" "group_by")) [.range lo up x] c st =
      (.ok (.ref "Hash" st.heap.length), s') ∧ s'.env = st.env ∧ HeapUpd W st.heap s'.heap ∧
      GroupAt st.heap.length ps xs ks s'.heap ∧ J xs.length s' := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_rangeGroupBy, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [groupByBodyE_eq, enumMethod, withHomeO, catchRetO, enumFoldE, enumEachE, enumNeedBlockE,
    Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, groupItemE_hasProcRet]
  simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, enumR, denoteArgs_nil,
    denoteArgs_cons, blockGivenM_run, blockMarker, hashLit, hashLitO, hashLitKeysOk, hashPairs, allocO]
  rw [sendBlock_range]
  generalize hBK : (fun ws s => (blockM [enumX] [enumX, enumY, cmpVar] (denote (table ms k) groupItemE)).run ws c s) = BK
  let L := st.heap.length
  let I : Nat → St → Prop := GroupIter L W st.heap J xs ks
  let E0 : Env := [("%r", Value.ref "Hash" L), ("%block", Value.bool true), ("self", Value.range lo up x)]
  have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.hash [] .nil 0], frames := st.frames } :=
    ⟨⟨[], groupAt_nil (by simp [L]), rfl, rfl, rfl, rfl, rfl⟩, HeapUpd.append _ _ _, hJe _ _ _ (hJa _ _ _ hJ0)⟩
  rcases each_range_stops' (mode := c.mode) (blk := BK) hxs I (fun _ _ => False)
      (fun i hi s hI => by
        rw [← hBK]
        exact .inl (group_iter_step (call := table ms k) hc hW hJe hJa hJs hlen hkey hnan hblk hi hI))
      hfuel h0 with ⟨s', h, ⟨ps, hG, hr, -⟩, hu, hJ⟩ | ⟨_, _, _, hf⟩
  · simp only [E0, L] at h
    rw [h]
    refine ⟨{ env := st.env, out := s'.out, heap := s'.heap, frames := s'.frames }, by simp [bindO, hr, L], rfl, hu, ⟨ps, ?_⟩,
      hJe _ _ _ hJ⟩
    simpa [List.take_of_length_le (Nat.le_refl _), List.take_of_length_le (show ks.length ≤ xs.length by omega)] using hG
  · exact hf.elim

/-- **`include Enumerable` のクラスの `group_by`（状態を変えるブロック、段階95）**: クラス `C` の `each` が、受け手を読み直しながら
要素 `xs` を順に渡す（`EachYieldsMW`。`i` 回目の前に `Cur i`、最後に `Fin` が要る）とする。ブロックが `i` 番目の要素を受けて
Hash のキーにできる種類の値 `ks[i]` を返し、不変条件 `J i` を `J (i + 1)` に進め、`J i` のもとで `Cur i`、`J xs.length` のもとで
`Fin` が成り立つなら、`group_by` は新しい Hash（番地 `st.heap.length`）を返し、その組と値の配列は `GroupAt`。`J xs.length` が
成り立つ。ブロックと `J` の条件は `arr_group_by_blk_inv` と同じ。 -/
theorem enum_group_by_blk_mut_inv {ms : Methods} {k : Nat} {C : String} {fs : List (String × Value)} {xs ks : List Value}
    {c : Ctx} {st : St} {ub : Blk} {W : Nat → Prop} {J : Nat → St → Prop} {Cur : Nat → Heap → Prop} {Fin : Heap → Prop}
    (hn : ms.find? (blockName (methodKey C "group_by")) = none)
    (ht : blockTarget? ms (blockName (methodKey C "group_by")) = some (methodKey C "group_by"))
    (hf : ms.find? (methodKey C "group_by") = some (enumMethod C "group_by" [] [] groupByBodyE))
    (hc : c.blk = some ub) (he : EachYieldsMW ms k C (.obj C fs) xs Cur Fin c)
    (hlen : ks.length = xs.length) (hkey : ∀ v ∈ ks, hashKeyLike v = true) (hnan : ks.countP isNaNKey ≤ 1)
    (hW : ∀ j, W j → j < st.heap.length)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJa : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJs : ∀ i s j o, J i s → st.heap.length ≤ j → J i { s with heap := s.heap.set j o })
    (hJ0 : J 0 st)
    (hcur : ∀ i (_ : i < xs.length) s, J i s → HeapUpd W st.heap s.heap → Cur i s.heap)
    (hfin : ∀ s, J xs.length s → HeapUpd W st.heap s.heap → Fin s.heap)
    (hblk : ∀ i (hi : i < xs.length) s, J i s → HeapUpd W st.heap s.heap →
      ∃ s', ub [xs[i]] s = (.ok (ks[i]'(by omega)), s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') :
    ∃ s' ps, table ms (k + 2) (blockName (methodKey C "group_by")) [.obj C fs] c st =
      (.ok (.ref "Hash" st.heap.length), s') ∧ s'.env = st.env ∧ HeapUpd W st.heap s'.heap ∧
      GroupAt st.heap.length ps xs ks s'.heap ∧ J xs.length s' := by
  rw [table_succ]
  simp only [invokeO, hn, ht, invokeBlockO, hf]
  simp [groupByBodyE_eq, enumMethod, withHomeO, catchRetO, enumFoldE, enumEachE, enumNeedBlockE, Expr.hasProcRet,
    Expr.hasProcRetList, outOfModelE, groupItemE_hasProcRet]
  simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, enumR, denoteArgs_nil,
    denoteArgs_cons, blockGivenM_run, blockMarker, hashLit, hashLitO, hashLitKeysOk, hashPairs, allocO]
  rw [sendBlock_obj _ _ _ (by decide)]
  simp only [blockM]
  generalize hY : yieldBlkO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 1)) groupItemE c) = Y
  let L := st.heap.length
  let I : Nat → St → Prop := GroupIter L W st.heap J xs ks
  let J' : Nat → St → Prop := fun i s => ∃ E F, s.frames = E :: F ∧
    I i { env := E, out := s.out, heap := s.heap, frames := F }
  let E0 : Env := [("%r", Value.ref "Hash" L), ("%block", Value.bool true), ("self", Value.obj C fs)]
  let S0 : St := { env := E0, out := st.out, heap := st.heap ++ [.hash [] .nil 0], frames := st.frames }
  have h0 : I 0 S0 :=
    ⟨⟨[], groupAt_nil (by simp [S0, L]), rfl, rfl, rfl, rfl, rfl⟩, HeapUpd.append _ _ _, hJe _ _ _ (hJa _ _ _ hJ0)⟩
  obtain ⟨r, s', hcall, -, E', F', hsF', ⟨ps, hG, hr, -⟩, hu', hJ'⟩ := he Y { S0 with frames := S0.env :: S0.frames } J'
    (fun i s e h => h) ⟨E0, st.frames, rfl, h0⟩
    (fun i hi s ⟨E, F, _, _, hu, hJ⟩ => hcur i hi { env := E, out := s.out, heap := s.heap, frames := F } hJ hu)
    (fun s ⟨E, F, _, _, hu, hJ⟩ => hfin { env := E, out := s.out, heap := s.heap, frames := F } hJ hu) (by
      intro i hi s ⟨E, F, hsF, hI⟩
      subst hY
      obtain ⟨v, s2, h, hI2⟩ := group_iter_step (call := table ms (k + 1)) hc hW hJe hJa hJs hlen hkey hnan hblk hi hI
      exact ⟨v, { s2 with env := s.env, frames := s2.env :: s2.frames }, yieldBlkO_of_blockO hsF h, rfl,
        s2.env, s2.frames, rfl, hI2⟩)
  have hcb : { c with blk := some Y } = ({ mode := c.mode, fuel := c.fuel, blk := some Y } : Ctx) := rfl
  rw [← hcb, callBlockO_ok hcall hsF']
  refine ⟨{ env := st.env, out := s'.out, heap := s'.heap, frames := F' }, by simp [bindO, hr, L], rfl, hu', ⟨ps, ?_⟩,
    hJe _ _ _ hJ'⟩
  simpa [List.take_of_length_le (Nat.le_refl _), List.take_of_length_le (show ks.length ≤ xs.length by omega)] using hG

/-- **`include Enumerable` のクラスの `group_by`（状態を変えるブロック、段階95）**: `each` がブロックに状態を変えさせてよい形
（`EachYieldsW`）なら、`enum_group_by_blk_mut_inv` の結論が成り立つ（`Cur`・`Fin` の条件は要らない）。 -/
theorem enum_group_by_blk_inv {ms : Methods} {k : Nat} {C : String} {fs : List (String × Value)} {xs ks : List Value}
    {c : Ctx} {st : St} {ub : Blk} {W : Nat → Prop} {J : Nat → St → Prop}
    (hn : ms.find? (blockName (methodKey C "group_by")) = none)
    (ht : blockTarget? ms (blockName (methodKey C "group_by")) = some (methodKey C "group_by"))
    (hf : ms.find? (methodKey C "group_by") = some (enumMethod C "group_by" [] [] groupByBodyE))
    (hc : c.blk = some ub) (he : EachYieldsW ms k C (.obj C fs) xs c)
    (hlen : ks.length = xs.length) (hkey : ∀ v ∈ ks, hashKeyLike v = true) (hnan : ks.countP isNaNKey ≤ 1)
    (hW : ∀ j, W j → j < st.heap.length)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJa : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJs : ∀ i s j o, J i s → st.heap.length ≤ j → J i { s with heap := s.heap.set j o })
    (hJ0 : J 0 st)
    (hblk : ∀ i (hi : i < xs.length) s, J i s → HeapUpd W st.heap s.heap →
      ∃ s', ub [xs[i]] s = (.ok (ks[i]'(by omega)), s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') :
    ∃ s' ps, table ms (k + 2) (blockName (methodKey C "group_by")) [.obj C fs] c st =
      (.ok (.ref "Hash" st.heap.length), s') ∧ s'.env = st.env ∧ HeapUpd W st.heap s'.heap ∧
      GroupAt st.heap.length ps xs ks s'.heap ∧ J xs.length s' :=
  enum_group_by_blk_mut_inv hn ht hf hc (eachYieldsMW_of_eachYieldsW he (fun _ _ => True) (fun _ => True)) hlen hkey hnan hW
    hJe hJa hJs hJ0 (fun _ _ _ _ _ => trivial) (fun _ _ _ => trivial) hblk

end SpinelSem
