import SpinelSem.StringLemmas

/-!
# 書き換えできる String を含む配列の sort・min・max と比べ方の補題

docs/decisions/2026-12-08-mutable-str-array.md。

- `strPairsH?_vals`: 中身と要素の組の列の要素は、元の配列の要素
- `keySort_perm`・`strPairsMin_mem`・`strPairsMax_mem`: `sort` は要素の並べ替え、`min`・`max` は要素のどれか（返すのは参照そのもの）
- `arr_sort_strPairs_run` ほか: 配列のメソッドを状態に当てた形
- `delEqE_strRef_str`: 書き換えできる String と文字列の値は中身で比べる
-/

namespace SpinelSem

theorem strPairsH?_vals {h : Heap} : ∀ {xs : List Value} {ps : List (String × Value)}, strPairsH? h xs = some ps → ps.map (·.2) = xs
  | [], ps, hp => by simp [strPairsH?] at hp; subst hp; rfl
  | x :: xs, ps, hp => by
    simp only [strPairsH?] at hp
    split at hp
    · rename_i s qs _ hq
      simp only [Option.some.injEq] at hp; subst hp
      simp [strPairsH?_vals hq]
    · simp at hp

/-- 文字列の値だけでない String の配列は、数の配列の手順に当たらない（要素の1つは文字列の値でない String）。 -/
theorem numsOk_of_strPairs {h : Heap} : ∀ {xs : List Value} {ps : List (String × Value)},
    strsOf? xs = none → strPairsH? h xs = some ps → numsOk xs = false
  | [], _, hs, _ => by simp [strsOf?] at hs
  | x :: xs, ps, _, hp => by
    simp only [strPairsH?] at hp
    split at hp
    · rename_i s qs hd _
      simp only [numsOk, List.all_cons, Bool.and_eq_false_iff]
      left
      cases x <;> simp_all [strDeref, Value.isStrRef, numOrd]
    · simp at hp

theorem keyInsert_perm (lt : α → α → Bool) (p : α × Value) : ∀ ps : List (α × Value), (keyInsert lt p ps).Perm (p :: ps)
  | [] => List.Perm.refl _
  | q :: qs => by
    simp only [keyInsert]
    split
    · exact ((keyInsert_perm lt p qs).cons q).trans (List.Perm.swap p q qs)
    · exact List.Perm.refl _

/-- `sort` の結果は要素の並べ替え。 -/
theorem keySort_perm (lt : α → α → Bool) (ps : List (α × Value)) : (keySort lt ps).Perm (ps.map (·.2)) := by
  unfold keySort
  apply List.Perm.map
  induction ps with
  | nil => exact List.Perm.refl _
  | cons p ps ih => exact (keyInsert_perm lt p _).trans (ih.cons p)

theorem strPairs_fold_mem (f : String × Value → String × Value → Bool) (m : String × Value) (ps : List (String × Value)) :
    ps.foldl (fun m q => if f m q then q else m) m ∈ m :: ps := by
  induction ps generalizing m with
  | nil => simp
  | cons q qs ih =>
    simp only [List.foldl_cons]
    by_cases hf : f m q
    · simp only [hf, ite_true]; exact List.mem_cons_of_mem m (ih q)
    · simp only [hf, Bool.false_eq_true, ite_false]
      rcases List.mem_cons.mp (ih m) with e | e
      · rw [e]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem m (List.mem_cons_of_mem q e)

/-- 空でない配列の `min` は要素のどれか（参照そのもの）。 -/
theorem strPairsMin_mem {ps : List (String × Value)} (h : ps ≠ []) : strPairsMin ps ∈ ps.map (·.2) := by
  cases ps with
  | nil => exact absurd rfl h
  | cons p ps =>
    exact List.mem_map_of_mem (strPairs_fold_mem (fun m q => strBefore q.1 m.1) p ps)

theorem strPairsMax_mem {ps : List (String × Value)} (h : ps ≠ []) : strPairsMax ps ∈ ps.map (·.2) := by
  cases ps with
  | nil => exact absurd rfl h
  | cons p ps =>
    exact List.mem_map_of_mem (strPairs_fold_mem (fun m q => strBefore m.1 q.1) p ps)

/-- `ary.sort`（要素がどれも String で、書き換えできる String を含み、中身が等しく区別できる要素がないとき）:
中身の小さい順に要素（参照）を並べた新しい配列をヒープの末尾に置く。 -/
theorem arr_sort_strPairs_run {mode : IntMode} {st : St} {a : Nat} {xs : List Value} {ps : List (String × Value)}
    (h : arrGet st.heap a = some xs) (hi : intsOf? xs = none) (hs : strsOf? xs = none)
    (hp : strPairsH? st.heap xs = some ps) (ht : strPairsTie ps = false) :
    arraySendO mode a "sort" [] st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (keySort strBefore ps)] }) := by
  have hn : numsOk xs = false := numsOk_of_strPairs hs hp
  simp only [arraySendO, h, hi, hs, hn, Bool.false_and, Bool.false_eq_true, ite_false, strRefSortO, hp, ht, allocO]

theorem arr_min_strPairs_run {mode : IntMode} {st : St} {a : Nat} {xs : List Value} {ps : List (String × Value)}
    (h : arrGet st.heap a = some xs) (hi : intsOf? xs = none) (hs : strsOf? xs = none)
    (hp : strPairsH? st.heap xs = some ps) :
    arraySendO mode a "min" [] st = (.ok (strPairsMin ps), st) := by
  have hn : numsOk xs = false := numsOk_of_strPairs hs hp
  simp only [arraySendO, h, hi, hs, hn, Bool.false_eq_true, ite_false, strRefPickO, hp, ite_true]

theorem arr_max_strPairs_run {mode : IntMode} {st : St} {a : Nat} {xs : List Value} {ps : List (String × Value)}
    (h : arrGet st.heap a = some xs) (hi : intsOf? xs = none) (hs : strsOf? xs = none)
    (hp : strPairsH? st.heap xs = some ps) :
    arraySendO mode a "max" [] st = (.ok (strPairsMax ps), st) := by
  have hn : numsOk xs = false := numsOk_of_strPairs hs hp
  simp only [arraySendO, h, hi, hs, hn, Bool.false_eq_true, ite_false, strRefPickO, hp]

/-- 書き換えできる String の要素と文字列の値 `x` は中身で比べる（`delete(x)` の1要素ぶん）。 -/
theorem delEqE_strRef_str {mode : IntMode} {h : Heap} {a : Nat} {t s : String} (ht : strGet h a = some t) :
    delEqE mode h (.str s) (.ref "String" a) = .ok (decide (t = s)) := by
  simp [delEqE, strDeref, Value.isStrRef, ht, evalBinOp_eq_str, Except.map]

end SpinelSem
