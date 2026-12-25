import SpinelSem.HeapLemmas

/-!
# 配列のブロックなしのメソッドの続きの補題

docs/decisions/2026-12-12-array-methods.md。評価器は `arraySendRest`（`arraySendO`・`arraySendMore` が扱わない名前）と、
`binopO` の配列の `+`・`*`（`arrPlusO`・`arrTimesO`・`arrTimesStrO`）。

- `eqlUniq` の性質: 要素は元の列のもの（`eqlMem_eqlUniq`）で、`eql?` で重ならない（`eqlUniq_nodup`）
- `prodRows_length`: `product` の組の数は長さの積
- `arraySendO_slice2`・`arraySendO_union`・`binopO_arr_or`・`binopO_arr_times`: 配列へのそれぞれの呼び出し
-/

namespace SpinelSem

/-! ## `eql?` で比べる集合の演算 -/

/-- `eqlUniq` の畳み込みの途中の形: 途中の列 `acc` に足していく。 -/
private def eqlUniqFrom (acc : List Value) (xs : List Value) : List Value :=
  xs.foldl (fun acc x => if eqlMem acc x then acc else acc ++ [x]) acc

private theorem eqlUniqFrom_mem (acc xs : List Value) (y : Value) :
    eqlMem (eqlUniqFrom acc xs) y = (eqlMem acc y || eqlMem xs y) := by
  induction xs generalizing acc with
  | nil => simp [eqlUniqFrom, eqlMem]
  | cons x xs ih =>
    simp only [eqlUniqFrom, List.foldl_cons] at ih ⊢
    rw [ih]
    split
    · rename_i hx
      simp only [eqlMem, List.map_cons, List.contains_cons] at hx ⊢
      by_cases hy : keyNorm y = keyNorm x
      · simp only [List.contains_iff_mem, List.elem_eq_mem, decide_eq_true_eq, List.mem_map] at hx
        simp [hy, hx]
      · have : (keyNorm y == keyNorm x) = false := by simp [hy]
        simp [this]
    · simp only [eqlMem, List.map_append, List.map_cons, List.map_nil, List.contains_append, List.contains_cons,
        List.contains_nil, Bool.or_false]
      cases (List.map keyNorm acc).contains (keyNorm y) <;> cases keyNorm y == keyNorm x <;> simp

private theorem eqlUniqFrom_nodup (acc xs : List Value) (h : (acc.map keyNorm).Nodup) :
    ((eqlUniqFrom acc xs).map keyNorm).Nodup := by
  induction xs generalizing acc with
  | nil => simpa [eqlUniqFrom] using h
  | cons x xs ih =>
    simp only [eqlUniqFrom, List.foldl_cons] at ih ⊢
    apply ih
    split
    · exact h
    · rename_i hx
      rw [List.map_append, List.nodup_append]
      refine ⟨h, by simp, ?_⟩
      intro a ha b hb
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb
      intro e
      subst e
      apply hx
      simpa [eqlMem] using ha

/-- **`eqlUniq` の要素**: `eql?` で比べて、元の列にあるものはあり、ないものはない。 -/
theorem eqlMem_eqlUniq (xs : List Value) (y : Value) : eqlMem (eqlUniq xs) y = eqlMem xs y := by
  have := eqlUniqFrom_mem [] xs y
  simpa [eqlUniqFrom, eqlUniq, eqlMem] using this

/-- **`eqlUniq` は重ならない**: どの2つの要素も `eql?` で違う（`keyNorm` が重ならない）。 -/
theorem eqlUniq_nodup (xs : List Value) : ((eqlUniq xs).map keyNorm).Nodup :=
  eqlUniqFrom_nodup [] xs List.nodup_nil

/-- 重なりのない列（`keyNorm` が重ならない）の `eqlUniq` はその列のまま。 -/
theorem eqlUniq_of_nodup (xs : List Value) (h : (xs.map keyNorm).Nodup) : eqlUniq xs = xs := by
  suffices ∀ acc, ((acc ++ xs).map keyNorm).Nodup → eqlUniqFrom acc xs = acc ++ xs by
    simpa [eqlUniqFrom, eqlUniq] using this [] (by simpa using h)
  clear h
  intro acc
  induction xs generalizing acc with
  | nil => simp [eqlUniqFrom]
  | cons x xs ih =>
    intro hn
    simp only [eqlUniqFrom, List.foldl_cons] at ih ⊢
    have hx : eqlMem acc x = false := by
      rw [List.map_append, List.nodup_append] at hn
      have h3 := hn.2.2
      simp only [eqlMem, List.contains_iff_mem, Bool.eq_false_iff]
      intro hm
      simp only [List.elem_eq_mem, decide_eq_true_eq] at hm
      exact h3 _ hm _ (by simp) rfl
    rw [if_neg (by simp [hx])]
    have := ih (acc ++ [x]) (by simpa using hn)
    simpa using this

/-- **`a | b` の要素**: どちらかの列にあるものだけで、重ならない。 -/
theorem eqlUniq_append_mem (xs ys : List Value) (y : Value) :
    eqlMem (eqlUniq (xs ++ ys)) y = (eqlMem xs y || eqlMem ys y) := by
  rw [eqlMem_eqlUniq]
  simp [eqlMem]

/-! ## `product` -/

/-- **`product` の組の数**: 長さの積。 -/
theorem prodRows_length (yss : List (List Value)) : (prodRows yss).length = (yss.map List.length).foldr (· * ·) 1 := by
  induction yss with
  | nil => rfl
  | cons ys r ih =>
    simp only [prodRows, List.length_flatMap, List.length_map, ih, List.map_cons, List.foldr_cons]
    simp [List.map_const', List.sum_replicate_nat, Nat.mul_comm]

/-! ## 呼び出し -/

instance instEnumBuiltinArrayOr : EnumBuiltin "Array" "|" false := ⟨by decide, by decide⟩

section Run
variable {mode : IntMode} {st : St} {a b : Nat} {xs ys : List Value}

/-- **`xs[i, n]`**（`0 ≤ i ≤ 長さ`、`0 ≤ n`、long に収まる）: 位置 `i` から `n` 個の新しい配列。 -/
theorem arraySendO_slice2 (h : arrGet st.heap a = some xs) {i n : Nat} (hi : i ≤ xs.length)
    (hi' : i ≤ 9223372036854775807) (hl : n ≤ 9223372036854775807) :
    arraySendO mode a "[]" [.int i, .int n] st = allocO "Array" (.arr ((xs.drop i).take n)) st := by
  have h1 : inInt64 (i : Int) = true := by
    unfold inInt64 int64Min int64Max; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have h2 : inInt64 (n : Int) = true := by
    unfold inInt64 int64Min int64Max; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have hn : normIndex xs.length i = i := by unfold normIndex; rw [if_neg (by omega)]
  have h3 : arrSubRange xs.length i n = some (i, n) := by
    unfold arrSubRange
    simp only [hn]
    rw [if_neg (by omega)]
    simp
  have e : arraySendO mode a "[]" [.int i, .int n] st = arySubseqO xs i n st := by simp only [arraySendO, h]; rfl
  rw [e]
  simp [arySubseqO, h1, h2, h3]

/-- **`xs | ys`**（要素がどれも `eql?` で値で比べられ、NaN がない）: 重なりを除いてつないだ新しい配列。 -/
theorem arraySendO_or (h : arrGet st.heap a = some xs) (hb : arrGet st.heap b = some ys) (hok : eqlSetOk [xs, ys] = true) :
    arraySendO mode a "|" [.ref "Array" b] st = allocO "Array" (.arr (eqlUniq (xs ++ ys))) st := by
  have e : arraySendO mode a "|" [.ref "Array" b] st = arySetOpO xs "|" [.ref "Array" b] st := by
    simp only [arraySendO, h]; rfl
  rw [e]
  simp [arySetOpO, arrArgs, hb, hok]

/-- **`xs * n`**（n は 0 以上で `long` に収まる。長さが 2^30 以下）: `n` 回くり返した新しい配列。 -/
theorem binopO_arr_times (h : arrGet st.heap a = some xs) {n : Nat} (hn : xs.length * n ≤ 2 ^ 30)
    (hl : n ≤ 9223372036854775807 := by omega) :
    binopO mode .mul (.ref "Array" a) (.int n) st = allocO "Array" (.arr (List.replicate n xs).flatten) st := by
  have hn' : ¬ (2 ^ 30 < xs.length * n) := by omega
  have hneg : ¬ ((n : Int) < 0) := by omega
  have hi : inInt64 (n : Int) = true := (inInt64_iff n).2 (by omega)
  by_cases hb : (n : Int) ≤ 2 ^ 30
  · have hb' : ¬ (1073741824 < (n : Int)) := by omega
    simp [binopO, arrTimesO, h, hn', hneg, hb']
  · have hx : xs = [] := by
      cases xs with
      | nil => rfl
      | cons x xs =>
        rw [List.length_cons, Nat.add_mul] at hn
        omega
    subst hx
    simp [binopO, arrTimesO, h, hneg, hi]

end Run

end SpinelSem
