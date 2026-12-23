import SpinelSem.StringLemmas

/-!
# ユーザーのクラスの `<=>` を使う Array の `sort` の補題

docs/decisions/2026-12-08-user-cmp-sort.md。

- `dispatch_array_obj`: 要素がどれもユーザーのクラスのオブジェクトの配列の `min`・`max`・`sort` は、
  Enumerable の本体と同じ形の `Array#%obj_min`・`Array#%obj_max`・`Array#%obj_sort` を呼ぶ
- `cmpOrderOk_trans`: 表が厳密な全順序（`cmpOrderOk`）なら、「小さい」は推移的
- `idxSort_perm`: 並べた添字は `0` から `n - 1` の並べ替え
- **`sortRankedO_spec`**: 表で並べた結果（`%sort_ranked`）は、元の配列の並べ替えで、どの2つの要素も前のものが表で小さい
  （`<=>` が -1）。厳密な全順序で並べた列は1つしかないので、CRuby がどの手順で並べても同じ列になる
-/

namespace SpinelSem

section Dispatch
variable {c : Ctx} {st : St}

/-- 要素がどれもユーザーのクラスのオブジェクトの配列の `min`・`max`・`sort`（引数なし）は `Array#%obj_min` などを呼ぶ。 -/
theorem dispatch_array_obj (call : Callee) (a : Nat) {f : String} (hf : f = "min" ∨ f = "max" ∨ f = "sort")
    (hr : objCmpRoute [] (arrGet st.heap a) = true) :
    dispatch call (.ref "Array" a) f [] c st = call (methodKey "Array" ("%obj_" ++ f)) [.ref "Array" a] c st := by
  rcases hf with rfl | rfl | rfl <;> simp [dispatch, dispatchO, enumFallback, builtinEnumPlainNames, aryObjSendO, objRouteName, hr]

end Dispatch

/-! ## 表で並べる -/

theorem cmpOrderOk_trans {t : List (List Int)} (ho : cmpOrderOk t = true) {i j k : Nat}
    (hi : i < t.length) (hj : j < t.length) (hk : k < t.length)
    (h1 : cmpAt t i j = -1) (h2 : cmpAt t j k = -1) : cmpAt t i k = -1 := by
  simp only [cmpOrderOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at ho
  have := ho.2 i hi j hj k hk
  simp [h1, h2] at this
  exact this

theorem idxInsert_perm (t : List (List Int)) (i : Nat) : ∀ js : List Nat, (idxInsert t i js).Perm (i :: js)
  | [] => List.Perm.refl _
  | j :: js => by
    unfold idxInsert
    split
    · exact ((idxInsert_perm t i js).cons j).trans (List.Perm.swap i j js)
    · exact List.Perm.refl _

theorem idxSort_perm (t : List (List Int)) (n : Nat) : (idxSort t n).Perm (List.range n) := by
  unfold idxSort
  generalize List.range n = l
  induction l with
  | nil => exact List.Perm.refl _
  | cons i is ih => exact (idxInsert_perm t i _).trans (ih.cons i)

/-- 隣どうしが小さい順で、「小さい」が推移的なら、どの2つも前のものが小さい。 -/
theorem cmpChainOk_pairwise {t : List (List Int)} (ho : cmpOrderOk t = true) :
    ∀ is : List Nat, (∀ i ∈ is, i < t.length) → cmpChainOk t is = true →
      is.Pairwise (fun i j => cmpAt t i j = -1)
  | [], _, _ => .nil
  | [_], _, _ => .cons (by simp) .nil
  | i :: j :: r, hb, hc => by
    simp only [cmpChainOk, Bool.and_eq_true, beq_iff_eq] at hc
    have ih := cmpChainOk_pairwise ho (j :: r) (fun x hx => hb x (List.mem_cons_of_mem _ hx)) hc.2
    refine .cons ?_ ih
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact hc.1
    · exact cmpOrderOk_trans ho (hb i (by simp)) (hb j (by simp)) (hb k (by simp [hk])) hc.1
        ((List.pairwise_cons.mp ih).1 k hk)

theorem map_getD_range (xs : List Value) (d : Value) : (List.range xs.length).map (fun i => xs.getD i d) = xs := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getElem?_eq_getElem h2]

/-- **`%sort_ranked` の仕様**: 比べた結果の表 `t` で並べた新しい配列 `ys` は、元の配列 `xs` の並べ替えで、
添字の列 `is` で `ys = is.map (xs[·])`、`is` のどの2つも前の添字の要素が表で小さい（`<=>` が -1）。新しい配列はヒープの末尾に置く。 -/
theorem sortRankedO_spec {xs : List Value} {m : Nat} {st st' : St} {r : Value}
    (h : sortRankedO xs m st = (.ok r, st')) :
    ∃ (t : List (List Int)) (is : List Nat), (arrGet st.heap m).bind (cmpTable? st.heap) = some t ∧ cmpOrderOk t = true ∧
      is.Perm (List.range xs.length) ∧ is.Pairwise (fun i j => cmpAt t i j = -1) ∧
      (is.map (xs.getD · .nil)).Perm xs ∧
      r = .ref "Array" st.heap.length ∧ st' = { st with heap := st.heap ++ [.arr (is.map (xs.getD · .nil))] } := by
  unfold sortRankedO at h
  split at h
  · simp at h
  · rename_i t ht
    split at h
    · rename_i hok
      obtain ⟨hl, ho, hc⟩ := hok
      simp only [allocO, Prod.mk.injEq, Except.ok.injEq] at h
      have hp := idxSort_perm t xs.length
      refine ⟨t, idxSort t xs.length, ht, ho, hp, ?_, ?_, h.1.symm, h.2.symm⟩
      · apply cmpChainOk_pairwise ho _ _ hc
        intro i hi
        have := (hp.mem_iff).mp hi
        rw [hl]; simpa using this
      · have := hp.map (fun i => xs.getD i .nil)
        rwa [map_getD_range] at this
    · simp at h

end SpinelSem
