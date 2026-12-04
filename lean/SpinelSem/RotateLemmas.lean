import SpinelSem.UnshiftInsertLemmas

/-!
# 段階80: Array#rotate・rotate! の補題

docs/decisions/2026-12-04-slice-raise-rotate.md。

- `arr_rotate_run`・`arr_rotate_n_run`・`arr_rotate_bang_run`・`arr_rotate_bang_n_run`: `rotate`・`rotate(n)` は回した新しい配列を返し、
  `rotate!`・`rotate!(n)` はその番地を書き換えて配列そのものを返す。`n` が int64 に収まらなければ RangeError（`arr_rotate_big`）
- `arrRotate` の性質: 長さは変わらない（`arrRotate_length`）、`i` 番目は元の `(i + n) mod 長さ` 番目（`arrRotate_getElem`）、
  元の列の並べ替え（`arrRotate_perm`）、0 回すと元のまま（`arrRotate_zero`）、続けて回すと回す数を足したもの（`arrRotate_arrRotate`）、
  `n` 回してから `-n` 回すと元に戻る（`arrRotate_neg`）
-/

namespace SpinelSem

set_option linter.unusedSimpArgs false

/-! ## 評価 -/

/-- **`rotate`**: 1つ回した新しい配列を返す。 -/
theorem arr_rotate_run {mode : IntMode} {st : St} {a : Nat} {xs : List Value} (h : arrGet st.heap a = some xs) :
    arraySendO mode a "rotate" [] st = allocO "Array" (.arr (arrRotate xs 1)) st := by
  simp [arraySendO, h]

/-- **`rotate(n)`**: `n` が int64 に収まれば、`n` 回した新しい配列を返す。 -/
theorem arr_rotate_n_run {mode : IntMode} {st : St} {a : Nat} {xs : List Value} (h : arrGet st.heap a = some xs)
    {n : Int} (hn : inInt64 n = true) :
    arraySendO mode a "rotate" [.int n] st = allocO "Array" (.arr (arrRotate xs n)) st := by
  simp [arraySendO, h, hn]

/-- `rotate(n)`・`rotate!(n)` の `n` が int64 に収まらなければ RangeError。 -/
theorem arr_rotate_big {mode : IntMode} {st : St} {a : Nat} {xs : List Value} (h : arrGet st.heap a = some xs)
    {n : Int} (hn : inInt64 n = false) :
    arraySendO mode a "rotate" [.int n] st = (.error rotateLongErr, st) ∧
      arraySendO mode a "rotate!" [.int n] st = (.error rotateLongErr, st) := by
  constructor <;> simp [arraySendO, h, hn]

/-- **`rotate!`**: 1つ回した列をその番地に書き、配列そのものを返す。 -/
theorem arr_rotate_bang_run {mode : IntMode} {st : St} {a : Nat} {xs : List Value} (h : arrGet st.heap a = some xs) :
    arraySendO mode a "rotate!" [] st = (.ok (.ref "Array" a), st.setHeap a (.arr (arrRotate xs 1))) := by
  simp [arraySendO, h]

/-- **`rotate!(n)`**: `n` が int64 に収まれば、`n` 回した列をその番地に書き、配列そのものを返す。 -/
theorem arr_rotate_bang_n_run {mode : IntMode} {st : St} {a : Nat} {xs : List Value} (h : arrGet st.heap a = some xs)
    {n : Int} (hn : inInt64 n = true) :
    arraySendO mode a "rotate!" [.int n] st = (.ok (.ref "Array" a), st.setHeap a (.arr (arrRotate xs n))) := by
  simp [arraySendO, h, hn]

/-! ## `arrRotate` の性質 -/

/-- 回す数（長さで割った余り）は長さより小さい。 -/
theorem rotate_shift_lt {L : Nat} (hL : 0 < L) (n : Int) : (n % (L : Int)).toNat < L := by
  have h1 : 0 ≤ n % (L : Int) := Int.emod_nonneg _ (by omega)
  have h2 : n % (L : Int) < L := Int.emod_lt_of_pos _ (by omega)
  omega

theorem arrRotate_nil (n : Int) : arrRotate [] n = [] := by simp [arrRotate]

/-- **回しても長さは変わらない。** -/
theorem arrRotate_length (xs : List Value) (n : Int) : (arrRotate xs n).length = xs.length := by
  unfold arrRotate
  split
  · simp_all
  · have hL : 0 < xs.length := List.length_pos_iff.2 (by assumption)
    have := rotate_shift_lt hL n
    simp; omega

/-- **回した列は元の列の並べ替え。** -/
theorem arrRotate_perm (xs : List Value) (n : Int) : (arrRotate xs n).Perm xs := by
  unfold arrRotate
  split
  · simp_all
  · have := List.perm_append_comm (l₁ := xs.drop (n % (xs.length : Int)).toNat) (l₂ := xs.take (n % (xs.length : Int)).toNat)
    rwa [List.take_append_drop] at this

/-- **回した列の `i` 番目は、元の列の `(i + n) mod 長さ` 番目。** -/
theorem arrRotate_getElem (xs : List Value) (n : Int) (i : Nat) (hi : i < (arrRotate xs n).length) :
    (arrRotate xs n)[i] = xs[(i + (n % (xs.length : Int)).toNat) % xs.length]'(by
      rw [arrRotate_length] at hi; exact Nat.mod_lt _ (by omega)) := by
  have hL : 0 < xs.length := by rw [arrRotate_length] at hi; omega
  have hne : xs ≠ [] := List.ne_nil_of_length_pos hL
  have hk := rotate_shift_lt hL n
  generalize hkd : (n % (xs.length : Int)).toNat = k at hk
  have hlen : (arrRotate xs n).length = xs.length := arrRotate_length xs n
  have hdef : arrRotate xs n = xs.drop k ++ xs.take k := by simp [arrRotate, hne, hkd]
  have hi' : i < xs.length := by omega
  simp only [hdef]
  by_cases hik : i < xs.length - k
  · rw [List.getElem_append_left (by simp; omega)]
    simp only [List.getElem_drop]
    congr 1
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.getElem_take, List.length_drop]
    congr 1
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- 回す数の余りを Int で言い直したもの。 -/
theorem rotate_shift_cast {L : Nat} (hL : 0 < L) (i : Nat) (n : Int) :
    (((i + (n % (L : Int)).toNat) % L : Nat) : Int) = ((i : Int) + n) % L := by
  have h1 : 0 ≤ n % (L : Int) := Int.emod_nonneg _ (by omega)
  rw [Int.natCast_emod, Int.natCast_add, Int.toNat_of_nonneg h1, Int.add_emod_emod]

/-- 2つの列が同じ長さで、どの番目も等しければ等しい（`List.ext_getElem` を回した列に使う形）。 -/
theorem arrRotate_ext {xs ys : List Value} (hl : ys.length = xs.length)
    (he : ∀ i (h1 : i < ys.length) (h2 : i < xs.length), ys[i] = xs[i]) : ys = xs :=
  List.ext_getElem hl he

/-- **0 回すと元のまま。** -/
theorem arrRotate_zero (xs : List Value) : arrRotate xs 0 = xs := by
  unfold arrRotate
  split
  · simp_all
  · simp

/-- **続けて回すと、回す数を足したもの。** -/
theorem arrRotate_arrRotate (xs : List Value) (a b : Int) : arrRotate (arrRotate xs a) b = arrRotate xs (a + b) := by
  by_cases hne : xs = []
  · subst hne; simp [arrRotate_nil]
  have hL : 0 < xs.length := List.length_pos_iff.2 hne
  apply arrRotate_ext (by simp [arrRotate_length])
  intro i h1 h2
  have hl1 : (arrRotate xs a).length = xs.length := arrRotate_length xs a
  rw [arrRotate_getElem, arrRotate_getElem, arrRotate_getElem]
  congr 1
  apply Int.ofNat_inj.1
  rw [rotate_shift_cast hL, hl1, rotate_shift_cast hL, rotate_shift_cast hL, Int.emod_add_emod]
  congr 1; omega

/-- **`n` 回してから `-n` 回すと元に戻る。** -/
theorem arrRotate_neg (xs : List Value) (n : Int) : arrRotate (arrRotate xs n) (-n) = xs := by
  rw [arrRotate_arrRotate, show n + -n = 0 by omega, arrRotate_zero]

end SpinelSem
