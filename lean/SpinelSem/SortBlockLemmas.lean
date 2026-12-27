import SpinelSem.HeapLemmas
import SpinelSem.UserCmpSortLemmas

/-!
# ブロックつきの sort の補題

docs/decisions/2026-12-22-sort-enumerator-rest.md。ブロックが純粋（出力・ヒープ・変数を変えず、Integer を返す）で、
「比べた値が 0 以下」が全前順序（推移的で、どの2つも比べられる）のとき、

- **`spinelSortO_eq_mergeSort`**: Spinel の手順（下から幅を倍にしていくマージソート）で並べた列は、
  Lean の `List.mergeSort` の列と同じ。`List.mergeSort` は安定な（等しい要素の順を変えない）並べ替えなので、
  等しい（0）組の値が違っても結果は1つに決まる
- **`sortBlockModeO_spinel`**: Spinel モードの `xs.sort { |x, y| ... }` の列は、その `List.mergeSort` の列
- `sendBlock_arr_sort_spinel`: `xs.sort { |x, y| ... }` の呼び出しは、その列を持つ新しい配列をヒープの末尾に作る
- `mergeSort_filter`: `List.mergeSort` は、等しい（どちらを先に置いてもよい）要素の順を変えない
- `spinelSortO_perm`: 比べ方が順序にならなくても（`sort { |v| v }`）、結果は元の列の並べ替え
-/

namespace SpinelSem

/-! ## マージソートの一般の補題 -/

section Merge
variable {α : Type} {le : α → α → Bool}

/-- 番号をつけて並べ、番号を外すと、そのまま並べた列（core の `List.mergeSort_zipIdx` は番号が 0 からの場合だけ）。 -/
theorem mergeSort_zipIdx_from (i : Nat) (l : List α) :
    ((l.zipIdx i).mergeSort (List.zipIdxLE le)).map (·.1) = l.mergeSort le := by
  have hs : l.zipIdx i = (l.zipIdx).map (fun p => (p.1, p.2 + i)) := by
    rw [List.zipIdx_eq_map_add]
    exact List.map_congr_left fun p _ => by simp [Nat.add_comm]
  rw [hs, ← List.map_mergeSort (r := List.zipIdxLE le), List.map_map]
  · exact List.mergeSort_zipIdx
  · intro a _ b _; simp [List.zipIdxLE]

/-- 並べた列どうしのマージは、つないだ列を並べたもの（`List.mergeSort_append` は半分ずつのときだけ）。 -/
theorem merge_mergeSort (trans : ∀ a b c, le a b → le b c → le a c) (total : ∀ a b, le a b || le b a) (xs ys : List α) :
    List.merge (xs.mergeSort le) (ys.mergeSort le) le = (xs ++ ys).mergeSort le := by
  have hz := List.zipIdxLE_trans trans
  have ht := List.zipIdxLE_total total
  have hx := mergeSort_zipIdx_from (le := le) 0 xs
  have hy := mergeSort_zipIdx_from (le := le) xs.length ys
  have hxy := mergeSort_zipIdx_from (le := le) 0 (xs ++ ys)
  have key : List.merge ((xs.zipIdx 0).mergeSort (List.zipIdxLE le)) ((ys.zipIdx xs.length).mergeSort (List.zipIdxLE le))
      (List.zipIdxLE le) = ((xs ++ ys).zipIdx 0).mergeSort (List.zipIdxLE le) := by
    have hperm : (List.merge ((xs.zipIdx 0).mergeSort (List.zipIdxLE le)) ((ys.zipIdx xs.length).mergeSort (List.zipIdxLE le))
        (List.zipIdxLE le)).Perm ((xs ++ ys).zipIdx 0) := by
      refine (List.merge_perm_append _).trans ?_
      rw [List.zipIdx_append]
      simpa using (List.mergeSort_perm _ _).append (List.mergeSort_perm _ _)
    refine List.Perm.eq_of_pairwise (le := fun a b => List.zipIdxLE le a b = true) ?_
      (List.pairwise_merge hz ht _ _ (List.pairwise_mergeSort hz ht _) (List.pairwise_mergeSort hz ht _))
      (List.pairwise_mergeSort hz ht _) (hperm.trans (List.mergeSort_perm _ _).symm)
    intro a b ha hb h1 h2
    have ha' := hperm.mem_iff.mp ha
    have hb' := (List.mergeSort_perm _ _).mem_iff.mp hb
    have hi : a.2 = b.2 := by
      simp only [List.zipIdxLE] at h1 h2
      split at h1 <;> split at h2 <;> simp_all <;> omega
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only at hi; subst hi
    rw [List.mem_zipIdx_iff_getElem?] at ha' hb'
    simp_all
  have := congrArg (List.map (·.1)) key
  rw [hxy, List.merge_stable, hx, hy] at this
  · exact this
  · intro a b ha hb
    have ha' := (List.mergeSort_perm _ _).mem_iff.mp ha
    have hb' := (List.mergeSort_perm _ _).mem_iff.mp hb
    have h1 := List.snd_lt_add_of_mem_zipIdx ha'
    have h2 := List.le_snd_of_mem_zipIdx hb'
    omega

/-- 隣どうしの列を2つずつマージする（`mergePassO` の値）。 -/
def mergePass (le : α → α → Bool) : List (List α) → List (List α)
  | a :: b :: r => List.merge a b le :: mergePass le r
  | rs => rs

theorem mergePass_mergeSort (trans : ∀ a b c, le a b → le b c → le a c) (total : ∀ a b, le a b || le b a) :
    ∀ rs : List (List α), ∃ rs' : List (List α), mergePass le (rs.map (List.mergeSort · le)) = rs'.map (List.mergeSort · le) ∧
      rs'.flatten = rs.flatten ∧ rs'.length = (rs.length + 1) / 2
  | [] => ⟨[], rfl, rfl, by simp⟩
  | [a] => ⟨[a], rfl, rfl, by simp⟩
  | a :: b :: r => by
    obtain ⟨rs', h1, h2, h3⟩ := mergePass_mergeSort trans total r
    refine ⟨(a ++ b) :: rs', ?_, by simp [h2], by simp [h3]; omega⟩
    simp only [List.map_cons, mergePass, h1, merge_mergeSort trans total]

/-- `n` 回くり返して列をつなぐ（`mergeAllO` の値）。 -/
def mergeAll (le : α → α → Bool) : Nat → List (List α) → List α
  | 0, rs => rs.flatten
  | n + 1, rs => mergeAll le n (mergePass le rs)

theorem mergeAll_mergeSort (trans : ∀ a b c, le a b → le b c → le a c) (total : ∀ a b, le a b || le b a) :
    ∀ (n : Nat) (rs : List (List α)), rs.length ≤ n + 1 →
      mergeAll le n (rs.map (List.mergeSort · le)) = rs.flatten.mergeSort le
  | 0, [], _ => by simp [mergeAll]
  | 0, [a], _ => by simp [mergeAll]
  | 0, _ :: _ :: _, h => by simp at h
  | n + 1, rs, h => by
    obtain ⟨rs', h1, h2, h3⟩ := mergePass_mergeSort trans total rs
    rw [mergeAll, h1, mergeAll_mergeSort trans total n rs' (by omega), h2]

end Merge

/-! ## 純粋なブロックでの手順 -/

/-- 値の符号（`blkCmpO` の値）。 -/
def cmpSgn (n : Int) : Int := if n < 0 then -1 else if n = 0 then 0 else 1

theorem cmpSgn_pos {n : Int} : 0 < cmpSgn n ↔ ¬ n ≤ 0 := by unfold cmpSgn; split <;> (try split) <;> omega
theorem cmpSgn_le {n : Int} : cmpSgn n ≤ 0 ↔ n ≤ 0 := by unfold cmpSgn; split <;> (try split) <;> omega

theorem heapSame_refl (h : Heap) : heapSame h h = true := by
  have hs : ∀ o : HeapObj, o.same o = true := by
    intro o; induction o <;> simp_all [HeapObj.same]
  simp only [heapSame, beq_self_eq_true, Bool.true_and]
  induction h with
  | nil => rfl
  | cons o h ih => simp [hs, ih]

/-- ブロックが純粋（同じ状態に戻り、値が `c x y`）なら、比べた符号は `c x y` の符号。 -/
theorem blkCmpO_pure {blk : List Value → St → Outcome Value} {x y : Value} {n : Int} {st : St}
    (h : blk [x, y] st = (.ok (.int n), st)) : blkCmpO blk x y st = (.ok (cmpSgn n), st) := by
  simp [blkCmpO, h, heapSame_refl, cmpSgn]

/-- 組と順が決まっているときの符号（`blkSignO`）も、ブロックが純粋なら `c x y` の符号。 -/
theorem blkSignO_pure {blk : List Value → St → Outcome Value} {x y : Value} {n : Int} {st : St}
    (h : blk [x, y] st = (.ok (.int n), st)) : blkSignO blk x y st = (.ok (cmpSgn n), st) := by
  simp [blkSignO, blkSignVal?, h, bindO, cmpSignO, cmpSgn]

section Pure
variable {cmp : Value → Value → St → Outcome Int} {c : Value → Value → Int} {st : St}

/-- 「`x` を先に置いてよい」（比べた値が 0 以下）。 -/
def cmpLe (c : Value → Value → Int) (x y : Value) : Bool := decide (c x y ≤ 0)

theorem mergeRunO_pure : ∀ (xs ys : List Value), (∀ x ∈ xs, ∀ y ∈ ys, cmp x y st = (.ok (cmpSgn (c x y)), st)) →
    mergeRunO cmp xs ys st = (.ok (List.merge xs ys (cmpLe c)), st)
  | [], ys, _ => by simp [mergeRunO]
  | x :: xs, ys, h => by
    have ih := mergeRunO_pure xs
    unfold mergeRunO
    induction ys with
    | nil => simp [mergeLeftO]
    | cons y ys ihy =>
      have hy := ihy (fun a ha b hb => h a ha b (List.mem_cons_of_mem _ hb))
      have hx := ih (y :: ys) (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b hb)
      simp only [mergeLeftO, h x (by simp) y (by simp), bindO, cmpSgn_pos, hy, hx, List.cons_merge_cons, cmpLe,
        decide_eq_true_eq]
      by_cases hc : c x y ≤ 0 <;> simp [hc]

theorem mergePassO_pure : ∀ (rs : List (List Value)),
    (∀ x ∈ rs.flatten, ∀ y ∈ rs.flatten, cmp x y st = (.ok (cmpSgn (c x y)), st)) →
    mergePassO cmp rs st = (.ok (mergePass (cmpLe c) rs), st)
  | [], _ => by simp [mergePassO, mergePass]
  | [_], _ => by simp [mergePassO, mergePass]
  | a :: b :: r, h => by
    have h1 := mergeRunO_pure (c := c) a b (fun x hx y hy => h x (by simp [hx]) y (by simp [hy]))
    have h2 := mergePassO_pure r (fun x hx y hy => h x (by
      simp only [List.flatten_cons, List.mem_append]; exact .inr (.inr hx)) y (by
      simp only [List.flatten_cons, List.mem_append]; exact .inr (.inr hy)))
    simp [mergePassO, mergePass, bindO, h1, h2]

theorem mergePass_flatten_perm {α : Type} (le : α → α → Bool) : ∀ rs : List (List α), (mergePass le rs).flatten.Perm rs.flatten
  | [] => .refl _
  | [_] => .refl _
  | a :: b :: r => by
    simp only [mergePass, List.flatten_cons, ← List.append_assoc]
    exact List.Perm.append (List.merge_perm_append _) (mergePass_flatten_perm le r)

theorem mergeAllO_pure : ∀ (n : Nat) (rs : List (List Value)),
    (∀ x ∈ rs.flatten, ∀ y ∈ rs.flatten, cmp x y st = (.ok (cmpSgn (c x y)), st)) →
    mergeAllO cmp n rs st = (.ok (mergeAll (cmpLe c) n rs), st)
  | 0, _, _ => rfl
  | n + 1, rs, h => by
    have hp := mergePass_flatten_perm (cmpLe c) rs
    have := mergeAllO_pure n (mergePass (cmpLe c) rs) (fun x hx y hy => h x (hp.mem_iff.mp hx) y (hp.mem_iff.mp hy))
    simp [mergeAllO, mergeAll, bindO, mergePassO_pure rs h, this]

end Pure

/-- **Spinel の手順は安定な並べ替え**: ブロックが純粋で、「比べた値が 0 以下」が全前順序なら、並べた列は `List.mergeSort` の列。 -/
theorem spinelSortO_eq_mergeSort {blk : List Value → St → Outcome Value} {c : Value → Value → Int} {xs : List Value} {st : St}
    (hb : ∀ x ∈ xs, ∀ y ∈ xs, blk [x, y] st = (.ok (.int (c x y)), st))
    (trans : ∀ a b d, c a b ≤ 0 → c b d ≤ 0 → c a d ≤ 0) (total : ∀ a b, c a b ≤ 0 ∨ c b a ≤ 0) :
    spinelSortO blk xs st = (.ok (xs.mergeSort (cmpLe c)), st) := by
  have hf : (xs.map ([·])).flatten = xs := by induction xs <;> simp_all
  have hm : xs.map ([·]) = (xs.map ([·])).map (List.mergeSort · (cmpLe c)) := by simp
  unfold spinelSortO sortAnyO
  rw [mergeAllO_pure (c := c) _ _ (by rw [hf]; exact fun x hx y hy => blkSignO_pure (hb x hx y hy)), hm,
    mergeAll_mergeSort (by simpa [cmpLe] using trans) (by simpa [cmpLe] using total) _ _ (by simp), hf]

theorem mergeAll_perm {α : Type} (le : α → α → Bool) : ∀ (n : Nat) (rs : List (List α)), (mergeAll le n rs).Perm rs.flatten
  | 0, _ => .refl _
  | n + 1, rs => (mergeAll_perm le n _).trans (mergePass_flatten_perm le rs)

/-- 比べ方が順序にならなくても（`sort { |v| v }`）、Spinel の手順の結果は元の列の並べ替え。 -/
theorem spinelSortO_perm {blk : List Value → St → Outcome Value} {c : Value → Value → Int} {xs : List Value} {st : St}
    (hb : ∀ x ∈ xs, ∀ y ∈ xs, blk [x, y] st = (.ok (.int (c x y)), st)) :
    ∃ ys, spinelSortO blk xs st = (.ok ys, st) ∧ ys.Perm xs := by
  have hf : (xs.map ([·])).flatten = xs := by induction xs <;> simp_all
  refine ⟨_, mergeAllO_pure (c := c) _ _ (by rw [hf]; exact fun x hx y hy => blkSignO_pure (hb x hx y hy)), ?_⟩
  exact (mergeAll_perm _ _ _).trans (by rw [hf])

/-! ## 表で並べた列（`sortBlockO`）も同じ列 -/

/-- 純粋なブロックの表の `i` 行。 -/
def cmpRow (c : Value → Value → Int) (i : Nat) (x : Value) (j : Nat) (ys : List Value) : List Int :=
  (ys.zipIdx j).map (fun p => if i = p.2 then 0 else cmpSgn (c x p.1))

theorem blkCmpRowO_pure {blk : List Value → St → Outcome Value} {c : Value → Value → Int} {st : St} {i : Nat} {x : Value} :
    ∀ (j : Nat) (ys : List Value), (∀ y ∈ ys, blk [x, y] st = (.ok (.int (c x y)), st)) →
      blkCmpRowO blk i x j ys st = (.ok (cmpRow c i x j ys), st)
  | _, [], _ => rfl
  | j, y :: ys, h => by
    have ih := blkCmpRowO_pure (i := i) (j + 1) ys (fun z hz => h z (List.mem_cons_of_mem _ hz))
    unfold blkCmpRowO
    split
    · rename_i hij; subst hij; simp [bindO, ih, cmpRow]
    · rename_i hij; simp [bindO, ih, cmpRow, hij, blkCmpO_pure (h y (by simp))]

theorem blkCmpTableO_pure {blk : List Value → St → Outcome Value} {c : Value → Value → Int} {st : St} {all : List Value} :
    ∀ (i : Nat) (xs : List Value), (∀ x ∈ xs, ∀ y ∈ all, blk [x, y] st = (.ok (.int (c x y)), st)) →
      blkCmpTableO blk all i xs st = (.ok ((xs.zipIdx i).map (fun p => cmpRow c p.2 p.1 0 all)), st)
  | _, [], _ => rfl
  | i, x :: xs, h => by
    have ih := blkCmpTableO_pure (i + 1) xs (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp [blkCmpTableO, bindO, ih, blkCmpRowO_pure 0 all (h x (by simp))]

theorem cmpAt_table {c : Value → Value → Int} {xs : List Value} {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) :
    cmpAt ((xs.zipIdx 0).map (fun p => cmpRow c p.2 p.1 0 xs)) i j =
      if i = j then 0 else cmpSgn (c (xs.getD i .nil) (xs.getD j .nil)) := by
  simp [cmpAt, cmpRow, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]

/-- **Spinel モードの `xs.sort { |x, y| ... }`**: ブロックが純粋で、「比べた値が 0 以下」が全前順序なら、並べた列は
`List.mergeSort`（安定な並べ替え）の列。等しい組の値が違ってもよい。 -/
theorem sortBlockModeO_spinel {blk : List Value → St → Outcome Value} {c : Value → Value → Int} {xs : List Value} {st : St}
    (hb : ∀ x ∈ xs, ∀ y ∈ xs, blk [x, y] st = (.ok (.int (c x y)), st))
    (trans : ∀ a b d, c a b ≤ 0 → c b d ≤ 0 → c a d ≤ 0) (total : ∀ a b, c a b ≤ 0 ∨ c b a ≤ 0) :
    sortBlockModeO .spinel blk xs st = (.ok (xs.mergeSort (cmpLe c)), st) := by
  have ht := blkCmpTableO_pure (c := c) (all := xs) 0 xs hb
  have hs := spinelSortO_eq_mergeSort hb trans total
  unfold sortBlockModeO sortBlockO
  rw [ht]
  simp only [bindO]
  generalize hT : (xs.zipIdx 0).map (fun p => cmpRow c p.2 p.1 0 xs) = t
  have hat : ∀ i j, i < xs.length → j < xs.length →
      cmpAt t i j = if i = j then 0 else cmpSgn (c (xs.getD i .nil) (xs.getD j .nil)) := by
    intro i j hi hj; rw [← hT]; exact cmpAt_table hi hj
  have hlen : t.length = xs.length := by simp [← hT]
  by_cases hok : cmpPreorderOk t xs = true ∧ cmpChainLe t (idxSort t xs.length) = true
  case neg => simp [hok, hs, sortStepsKnown]
  simp only [hok, and_self, ↓reduceIte, Prod.mk.injEq, Except.ok.injEq, and_true]
  obtain ⟨hpre, hch⟩ := hok
  have hrefl : ∀ a, c a a ≤ 0 := fun a => (total a a).elim id id
  have hp := idxSort_perm t xs.length
  have hle : ∀ i j, i < xs.length → j < xs.length → cmpAt t i j ≤ 0 → c (xs.getD i .nil) (xs.getD j .nil) ≤ 0 := by
    intro i j hi hj h
    rw [hat i j hi hj] at h
    split at h
    · rename_i hij; subst hij; exact hrefl _
    · exact cmpSgn_le.mp h
  have hpw : ∀ is : List Nat, (∀ i ∈ is, i < xs.length) → cmpChainLe t is = true →
      (is.map (xs.getD · .nil)).Pairwise (fun a b => cmpLe c a b = true) := by
    intro is
    induction is with
    | nil => intros; simp
    | cons i r ih =>
      intro hm hc
      cases r with
      | nil => simp
      | cons j r =>
        simp only [cmpChainLe, Bool.and_eq_true, decide_eq_true_eq] at hc
        have hi := hm i (by simp)
        have hj := hm j (by simp)
        have h2 := ih (fun k hk => hm k (List.mem_cons_of_mem _ hk)) hc.2
        have h1 := hle i j hi hj hc.1
        rw [List.map_cons, List.pairwise_cons]
        refine ⟨?_, h2⟩
        intro b hb'
        rw [List.map_cons, List.mem_cons] at hb'
        rcases hb' with rfl | hb'
        · simpa [cmpLe] using h1
        · rw [List.map_cons, List.pairwise_cons] at h2
          have := h2.1 b hb'
          simp only [cmpLe, decide_eq_true_eq] at this ⊢
          exact trans _ _ _ h1 this
  have hpm : ((idxSort t xs.length).map (xs.getD · .nil)).Perm xs := by
    have := hp.map (fun i => xs.getD i .nil)
    rwa [map_getD_range] at this
  refine List.Perm.eq_of_pairwise (le := fun a b => cmpLe c a b = true) ?_
    (hpw _ (fun i hi => by simpa using hp.mem_iff.mp hi) hch)
    (List.pairwise_mergeSort (by simpa [cmpLe] using trans) (by simpa [cmpLe] using total) _)
    (hpm.trans (List.mergeSort_perm _ _).symm)
  intro a b ha hb' h1 h2
  simp only [cmpLe, decide_eq_true_eq] at h1 h2
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hpm.mem_iff.mp ha)
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((List.mergeSort_perm _ _).mem_iff.mp hb')
  by_cases hij : i = j
  · subst hij; rfl
  simp only [cmpPreorderOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, hlen, beq_iff_eq, Bool.or_eq_true,
    decide_eq_true_eq] at hpre
  have h3 := ((hpre.1.2 i hi j hj).resolve_left hij)
  have hji : ¬ j = i := fun h => hij h.symm
  have g1 : xs.getD i .nil = xs[i] := by simp [List.getElem?_eq_getElem hi]
  have g2 : xs.getD j .nil = xs[j] := by simp [List.getElem?_eq_getElem hj]
  have e1 := hat i j hi hj
  have e2 := hat j i hj hi
  rw [ite_eq_right hij, g1, g2] at e1
  rw [ite_eq_right hji, g1, g2] at e2
  have z1 := cmpSgn_le.mpr h1
  have z2 := cmpSgn_le.mpr h2
  have hz : cmpAt t i j = 0 := by omega
  rcases h3.2 with h | h
  · simp [hz] at h
  · rwa [g1, g2] at h

/-- `x <=> y`（整数どうし）の値。 -/
def intCmp (n m : Int) : Int := if n < m then -1 else if n = m then 0 else 1

theorem dispatch_int_cmp (call : Callee) (n m : Int) (c : Ctx) (st : St) :
    dispatch call (.int n) "<=>" [.int m] c st = (.ok (.int (intCmp n m)), st) := by
  have h : numCmp c.mode (.int n) (.int m) = .ok (.int (intCmp n m)) := by
    by_cases h1 : n < m
    · simp [numCmp, evalBinOp, intBinOp, intCmp, h1, bind, Except.bind, pure, Except.pure, Value.truthy]
    · by_cases h2 : n = m
      · subst h2; simp [numCmp, evalBinOp, intBinOp, intCmp, bind, Except.bind, pure, Except.pure, Value.truthy]
      · have h3 : m < n := by omega
        simp [numCmp, evalBinOp, intBinOp, intCmp, h1, h2, h3, bind, Except.bind, pure, Except.pure, Value.truthy]
  have hb : isBuiltinMethod (Value.int n).className "<=>" = false := by simp only [Value.className]; decide
  simp [dispatch, dispatchO, primSendO, runtimeName, hb, spaceshipL, spaceship, h, liftE]

instance instEnumBuiltinArraySortBlock : EnumBuiltin "Array" "sort" true := ⟨by decide, by decide⟩

/-- **Spinel モードの `xs.sort { |x, y| ... }` の呼び出し**: 並べた列を持つ新しい配列をヒープの末尾に作り、`xs` は変えない。 -/
theorem sendBlock_arr_sort_spinel {call : Callee} {blk : Block} {ctx : Ctx} {st : St} {a : Nat} {xs : List Value}
    {c : Value → Value → Int} (hm : ctx.mode = .spinel) (ha : arrGet st.heap a = some xs)
    (hb : ∀ x ∈ xs, ∀ y ∈ xs, blk.run [x, y] ctx st = (.ok (.int (c x y)), st))
    (trans : ∀ a b d, c a b ≤ 0 → c b d ≤ 0 → c a d ≤ 0) (total : ∀ a b, c a b ≤ 0 ∨ c b a ≤ 0) :
    sendBlock call (.ref "Array" a) "sort" [] blk ctx st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (xs.mergeSort (cmpLe c))] }) := by
  rw [sendBlock_array]
  simp only [blockSendO, arySortBlockO, ha, hm]
  rw [sortBlockModeO_spinel (blk := fun ws s => blk.run ws ctx s) (c := c) hb trans total]
  simp [bindO, allocO]

/-- **`List.mergeSort` は安定**: 条件 `p` を満たす要素どうしが、どちらを先に置いてもよいもの（等しい組）なら、
並べた後も `p` を満たす要素の列は元のまま。 -/
theorem mergeSort_filter {α : Type} {le : α → α → Bool} (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, le a b || le b a) (p : α → Bool) (hp : ∀ a b, p a → p b → le a b) (xs : List α) :
    (xs.mergeSort le).filter p = xs.filter p := by
  have h1 : (xs.filter p).Pairwise (fun a b => le a b = true) := by
    refine List.pairwise_of_forall_mem_list ?_
    intro a ha b hb
    exact hp a b (List.mem_filter.mp ha).2 (List.mem_filter.mp hb).2
  have h2 : (xs.filter p).Sublist (xs.mergeSort le) := List.sublist_mergeSort trans total h1 List.filter_sublist
  have h3 := h2.filter p
  rw [List.filter_filter] at h3
  simp only [Bool.and_self] at h3
  exact (h3.eq_of_length (((List.mergeSort_perm xs le).filter p).length_eq).symm).symm

end SpinelSem
