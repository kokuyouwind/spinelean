import SpinelSem.HeapLemmas

/-!
# 段階50: Integer と Float の混ざった配列の min・max・sort と、途中で止まる Array#each

docs/decisions/2026-12-03-enumerator-chunk.md。

- `numsPick_ints_min`・`numsPick_ints_max`・`numSort_ints`: 段階50 の数の配列の `min`・`max`・`sort` は、要素がどれも Integer なら
  段階19 の整数の `min`・`max`・`sort` と同じ値になる（混ざった配列の手順は Integer だけの配列の手順を含む）
- `numSort_perm`・`numsPick_mem`: `sort` は要素の並べ替え、`min`・`max` は要素のどれか
- `arr_min_nums_run` ほか: 配列のメソッドを状態に当てた形
- `each_arr_stops`: 組み込みの `Array#each` で、ブロックが失敗（`break` など）で終わりうる形（段階45 の `EachStops` の、組み込みの配列の版）。
  ブロックが毎回不変条件を進めるなら配列を返し、どこかで失敗 `e` で終わるなら、`break v` は値 v に、ほかの失敗はそのまま伝わる
-/

namespace SpinelSem

/-! ## 数の配列 -/

/-- `numsPick` の1歩。 -/
def numPickStep (b : Bool) (m v : Value) : Value := if numOrd v m = some (if b then .lt else .gt) then v else m

theorem numsPick_cons (b : Bool) (x : Value) (xs : List Value) : numsPick b (x :: xs) = xs.foldl (numPickStep b) x := rfl

theorem numsPick_ints_fold_min (a : Int) (ns : List Int) :
    (ns.map Value.int).foldl (numPickStep true) (Value.int a) = .int (ns.foldl min a) := by
  induction ns generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons]
    have : numPickStep true (.int a) (.int x) = .int (min a x) := by
      simp only [numPickStep, numOrd, ite_true, Option.some.injEq]
      by_cases h : x < a
      · rw [ite_eq_left (Int.compare_eq_lt.mpr h)]; congr 1; omega
      · rw [ite_eq_right (fun e => h (Int.compare_eq_lt.mp e))]; congr 1; omega
    rw [this, ih]

theorem numsPick_ints_fold_max (a : Int) (ns : List Int) :
    (ns.map Value.int).foldl (numPickStep false) (Value.int a) = .int (ns.foldl max a) := by
  induction ns generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons]
    have : numPickStep false (.int a) (.int x) = .int (max a x) := by
      simp only [numPickStep, numOrd, Bool.false_eq_true, ite_false, Option.some.injEq]
      by_cases h : a < x
      · rw [ite_eq_left (Int.compare_eq_gt.mpr h)]; congr 1; omega
      · rw [ite_eq_right (fun e => h (Int.compare_eq_gt.mp e))]; congr 1; omega
    rw [this, ih]

/-- 要素がどれも Integer なら、数の配列の `min` は整数の配列の `min`（段階19）と同じ。 -/
theorem numsPick_ints_min (ns : List Int) : numsPick true (ns.map .int) = intsMin ns := by
  cases ns with
  | nil => rfl
  | cons n ns => exact numsPick_ints_fold_min n ns

/-- 要素がどれも Integer なら、数の配列の `max` は整数の配列の `max`（段階19）と同じ。 -/
theorem numsPick_ints_max (ns : List Int) : numsPick false (ns.map .int) = intsMax ns := by
  cases ns with
  | nil => rfl
  | cons n ns => exact numsPick_ints_fold_max n ns

theorem numInsert_ints (x : Int) (ys : List Int) : numInsert (.int x) (ys.map .int) = (intInsert x ys).map .int := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, numInsert, numOrd, intInsert, Option.some.injEq]
    by_cases h : y < x
    · have h2 : ¬ x ≤ y := by omega
      rw [ite_eq_left (Int.compare_eq_lt.mpr h), ite_eq_right h2, ih, List.map_cons]
    · have h2 : x ≤ y := by omega
      rw [ite_eq_right (fun e => h (Int.compare_eq_lt.mp e)), ite_eq_left h2]; rfl

/-- 要素がどれも Integer なら、数の配列の `sort` は整数の配列の `sort`（段階19）と同じ。 -/
theorem numSort_ints (xs : List Int) : numSort (xs.map .int) = (intSort xs).map .int := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, numSort, intSort, ih, numInsert_ints]

theorem numInsert_perm (x : Value) (ys : List Value) : (numInsert x ys).Perm (x :: ys) := by
  induction ys with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    simp only [numInsert]
    split
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)
    · exact List.Perm.refl _

/-- 数の配列の `sort` は要素の並べ替え。 -/
theorem numSort_perm (xs : List Value) : (numSort xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (numInsert_perm x (numSort xs)).trans (List.Perm.cons x ih)

theorem numsPick_fold_mem (b : Bool) (a : Value) (xs : List Value) :
    xs.foldl (numPickStep b) a ∈ a :: xs := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    by_cases h : numPickStep b a x = x
    · rw [h]; exact List.mem_cons_of_mem a (ih x)
    · have h2 : numPickStep b a x = a := by
        unfold numPickStep at h ⊢; split <;> simp_all
      rw [h2]
      rcases List.mem_cons.mp (ih a) with e | e
      · rw [e]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (List.mem_cons_of_mem x e)

/-- 空でない数の配列の `min`・`max` は要素のどれか。 -/
theorem numsPick_mem (b : Bool) {xs : List Value} (h : xs ≠ []) : numsPick b xs ∈ xs := by
  cases xs with
  | nil => exact absurd rfl h
  | cons x xs => exact numsPick_fold_mem b x xs

/-- `ary.min`（Integer と Float の混ざった配列。Integer だけの配列と String の配列は段階19・48 の形）。 -/
theorem arr_min_nums_run {a : Nat} {xs : List Value} (h : arrGet st.heap a = some xs) (hi : intsOf? xs = none)
    (hs : strsOf? xs = none) (hn : numsOk xs = true) :
    arraySendO mode a "min" [] st = (.ok (numsPick true xs), st) := by
  simp only [arraySendO, h, hi, hs, hn, ite_true]

theorem arr_max_nums_run {a : Nat} {xs : List Value} (h : arrGet st.heap a = some xs) (hi : intsOf? xs = none)
    (hs : strsOf? xs = none) (hn : numsOk xs = true) :
    arraySendO mode a "max" [] st = (.ok (numsPick false xs), st) := by
  simp only [arraySendO, h, hi, hs, hn, ite_true]

/-- `ary.sort`（Integer と Float の混ざった配列で、等しくて区別できる要素がないとき）: 並べた新しい配列をヒープの末尾に置く。 -/
theorem arr_sort_nums_run {a : Nat} {xs : List Value} (h : arrGet st.heap a = some xs) (hi : intsOf? xs = none)
    (hs : strsOf? xs = none) (hn : numsOk xs = true) (ht : numsTie xs = false) :
    arraySendO mode a "sort" [] st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (numSort xs)] }) := by
  simp only [arraySendO, h, hi, hs, hn, ht, Bool.not_false, Bool.and_self, ite_true, allocO]

/-! ## 途中で止まる Array#each -/

/-- `catchBrkO` が失敗 `e` をどう伝えるか: `break v` は値 v で正常に、ほかはそのまま。 -/
def brkResult : Error → Except Error Value
  | .brk v => .ok v
  | e => .error e

theorem blockLoop_arr_stops {blk : List Value → St → Outcome Value} {b : Nat} {ys : List Value}
    (I : Nat → St → Prop) (Q : Error → St → Prop) (hh : ∀ i s, I i s → arrGet s.heap b = some ys)
    (hstep : ∀ i (hi : i < ys.length) s, I i s →
      (∃ v s', blk [ys[i]] s = (.ok v, s') ∧ I (i + 1) s') ∨ (∃ e s', blk [ys[i]] s = (.error e, s') ∧ Q e s')) :
    ∀ n i s, ys.length - i < n → i ≤ ys.length → I i s →
      (∃ ws s', blockLoop blk (arrNext b) i n s = (.ok ws, s') ∧ I ys.length s') ∨
      (∃ e s', blockLoop blk (arrNext b) i n s = (.error e, s') ∧ Q e s') := by
  intro n
  induction n with
  | zero => intro i s h; omega
  | succ n ih =>
    intro i s hn hi hI
    have hb := hh i s hI
    by_cases hlt : i < ys.length
    · rcases hstep i hlt s hI with ⟨v, s1, h1, hI1⟩ | ⟨e, s1, h1, hQ⟩
      · rcases ih (i + 1) s1 (by omega) (by omega) hI1 with ⟨ws, s2, h2, hI2⟩ | ⟨e, s2, h2, hQ⟩
        · exact .inl ⟨v :: ws, s2, by simp [blockLoop, arrNext, hb, List.getElem?_eq_getElem hlt, h1, h2], hI2⟩
        · exact .inr ⟨e, s2, by simp [blockLoop, arrNext, hb, List.getElem?_eq_getElem hlt, h1, h2], hQ⟩
      · exact .inr ⟨e, s1, by simp [blockLoop, arrNext, hb, List.getElem?_eq_getElem hlt, h1], hQ⟩
    · have hi' : i = ys.length := by omega
      subst hi'
      exact .inl ⟨[], s, by simp [blockLoop, arrNext, hb], hI⟩

/-- **途中で止まりうる組み込みの `Array#each`**（段階50）: ブロックが `i` 回目の要素で不変条件 `I i` を `I (i + 1)` に進めて
正常に戻るか、失敗 `e` で `Q e` を満たして終わるなら、`each` は配列を返して `I ys.length` で終わるか、ある失敗 `e` で `Q e` を
満たして終わる。そのときの結果は、`break v` なら値 v、ほかの失敗ならその失敗（`brkResult`）。 -/
theorem each_arr_stops {blk : List Value → St → Outcome Value} {b : Nat} {ys : List Value} {bound : Nat} {st : St}
    (I : Nat → St → Prop) (Q : Error → St → Prop) (hh : ∀ i s, I i s → arrGet s.heap b = some ys)
    (hstep : ∀ i (hi : i < ys.length) s, I i s →
      (∃ v s', blk [ys[i]] s = (.ok v, s') ∧ I (i + 1) s') ∨ (∃ e s', blk [ys[i]] s = (.error e, s') ∧ Q e s'))
    (hbound : ys.length < bound) (h0 : I 0 st) :
    (∃ s', blockSendO mode blk bound (.ref "Array" b) "each" [] st = (.ok (.ref "Array" b), s') ∧ I ys.length s') ∨
    (∃ e s', blockSendO mode blk bound (.ref "Array" b) "each" [] st = (brkResult e, s') ∧ Q e s') := by
  rcases blockLoop_arr_stops I Q hh hstep bound 0 st (by omega) (by omega) h0 with ⟨ws, s', h, hI⟩ | ⟨e, s', h, hQ⟩
  · exact .inl ⟨s', by simp [blockSendO, h], hI⟩
  · refine .inr ⟨e, s', ?_, hQ⟩
    simp only [blockSendO, h]
    cases e <;> rfl

/-- `each_arr_stops` から、止まらないブロックの形（段階4 の `each_arr_inv`）がそのまま出る。 -/
theorem each_arr_inv_of_stops {blk : List Value → St → Outcome Value} {b : Nat} {ys : List Value} {bound : Nat} {st : St}
    (I : Nat → St → Prop) (hh : ∀ i s, I i s → arrGet s.heap b = some ys)
    (hstep : ∀ i (hi : i < ys.length) s, I i s → ∃ v s', blk [ys[i]] s = (.ok v, s') ∧ I (i + 1) s')
    (hbound : ys.length < bound) (h0 : I 0 st) :
    ∃ s', blockSendO mode blk bound (.ref "Array" b) "each" [] st = (.ok (.ref "Array" b), s') ∧ I ys.length s' := by
  rcases each_arr_stops (mode := mode) I (fun _ _ => False) hh (fun i hi s hI => .inl (hstep i hi s hI)) hbound h0 with h | ⟨_, _, _, hf⟩
  · exact h
  · exact hf.elim

end SpinelSem
