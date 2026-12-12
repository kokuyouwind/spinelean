import SpinelSem.ElemsEachSetLemmas

/-!
# 整数のキーに同じキーを2度以上書く Hash の組

docs/decisions/2026-12-12-ewo-enumr-hash-memo-rewrite.md。`h[k] = v` を、キー `f 0`, `f 1`, … の順に繰り返したあとの
Hash の組 `setL [] (fun j => .int (f j)) w 0 i`（`ElemsEachSetLemmas`）を、キーの関数 `f` の言葉で言い直す。
同じキーが2度来ると `hashInsert` は値だけを置き換えるので、組の数は「それまでに出ていないキー」の数になり、キー `k` の値は最後に
`k` を書いた位置の値になる。

- `lastHit f k i`: `j < i` のうち `f j = k` となる最後の `j`
- `distinctCnt f i`: `f 0`, …, `f (i - 1)` のうち違うものの数
- `hitCnt f k i`: `j < i` のうち `f j = k` となる `j` の数
- `lookup_setL_int`・`length_setL_int`・`lookup_setL_cnt`: 組の列の検索と長さ
- `distinctCnt_fmod`: 続いた整数を `k` で割った余り（`Int.fmod`）の違うものの数は、整数の数と `k` の小さいほう
-/

namespace SpinelSem

theorem keyNorm_eq_int {v : Value} {k : Int} : keyNorm v = .int k ↔ v = .int k := by
  cases v <;> simp [keyNorm]
  split <;> simp

private theorem beq_int_false {a : Value} {k : Int} (h : a ≠ .int k) : (Value.int k == a) = false := by
  simp; exact fun h' => h h'.symm

/-- キー `k` の組の値を置き換えても、ほかのキー `k'` の検索は変わらない。 -/
theorem lookup_map_set_ne (es : List (Value × Value)) {k k' : Int} (v : Value) (hk : k ≠ k') :
    (es.map fun p => if p.1 = .int k then (p.1, v) else p).lookup (.int k') = es.lookup (.int k') := by
  induction es with
  | nil => rfl
  | cons p es ih =>
    obtain ⟨a, b⟩ := p
    by_cases ha : a = .int k
    · subst ha
      have hb := beq_int_false (a := .int k) (k := k') (by simp; omega)
      simp only [List.map_cons, ite_true, List.lookup, hb, ih]
    · simp only [List.map_cons, ha, ite_false, List.lookup, ih]

/-- 整数のキーの `hashInsert` のあとの検索: 書いたキーなら書いた値、ほかのキーなら元のまま。 -/
theorem lookup_hashInsert_int (es : List (Value × Value)) (k k' : Int) (v : Value) :
    (hashInsert es (.int k) v).lookup (.int k') = if k = k' then some v else es.lookup (.int k') := by
  unfold hashInsert
  simp only [hashLookup_int, show keyNorm (.int k) = .int k from rfl, keyNorm_eq_int]
  split
  · rename_i h
    by_cases hk : k = k'
    · subst hk
      simp only [ite_true]
      induction es with
      | nil => simp [List.lookup] at h
      | cons p es ih =>
        obtain ⟨a, b⟩ := p
        by_cases ha : a = .int k
        · subst ha; simp
        · have hb := beq_int_false ha
          simp only [List.lookup, hb] at h
          simp only [List.map_cons, ha, ite_false, List.lookup, hb, ih h]
    · simp only [hk, ite_false]; exact lookup_map_set_ne es v hk
  · rename_i h
    by_cases hk : k = k'
    · subst hk
      have hn : es.lookup (.int k) = none := Option.not_isSome_iff_eq_none.1 h
      simp [List.lookup_append, hn, List.lookup]
    · have hb : (Value.int k' == Value.int k) = false := by simp; omega
      simp only [List.lookup_append, hk, ite_false]
      cases hl : es.lookup (.int k') <;> simp [List.lookup, hb]

/-- 整数のキーの `hashInsert` のあとの組の数: 新しいキーなら1つ増え、あるキーなら変わらない。 -/
theorem length_hashInsert_int (es : List (Value × Value)) (k : Int) (v : Value) :
    (hashInsert es (.int k) v).length = es.length + if (es.lookup (.int k)).isSome then 0 else 1 := by
  unfold hashInsert
  simp only [hashLookup_int]
  split <;> simp_all

/-- **最後に `k` を書いた位置**: `j < i` のうち `f j = k` となる最後の `j`。 -/
def lastHit (f : Nat → Int) (k : Int) : Nat → Option Nat
  | 0 => none
  | i + 1 => if f i = k then some i else lastHit f k i

theorem lastHit_eq_none {f : Nat → Int} {k : Int} {i : Nat} : lastHit f k i = none ↔ ∀ j < i, f j ≠ k := by
  induction i with
  | zero => simp [lastHit]
  | succ i ih =>
    simp only [lastHit]
    split
    · rename_i h; simp only [reduceCtorEq, false_iff]; exact fun hall => hall i (by omega) h
    · rename_i h; rw [ih]
      exact ⟨fun hall j hj => if hji : j < i then hall j hji else by
          have : j = i := by omega
          subst this; exact h,
        fun hall j hj => hall j (by omega)⟩

/-- **違うキーの数**: `f 0`, …, `f (i - 1)` のうち、それより前に出ていないものの数。 -/
def distinctCnt (f : Nat → Int) : Nat → Nat
  | 0 => 0
  | i + 1 => distinctCnt f i + if (lastHit f (f i) i).isSome then 0 else 1

/-- **キー `k` を書いた回数**: `j < i` のうち `f j = k` となる `j` の数。 -/
def hitCnt (f : Nat → Int) (k : Int) : Nat → Nat
  | 0 => 0
  | i + 1 => hitCnt f k i + if f i = k then 1 else 0

/-- 組の列の、整数のキー `k` の検索は、最後に `k` を書いた位置の値。 -/
theorem lookup_setL_int (f : Nat → Int) (w : Nat → Value) (i : Nat) (k : Int) :
    (setL [] (fun j => .int (f j)) w 0 i).lookup (.int k) = (lastHit f k i).map w := by
  induction i with
  | zero => simp [lastHit]
  | succ i ih =>
    rw [setL_succ, lookup_hashInsert_int, ih]
    simp only [Nat.zero_add, lastHit]
    split <;> simp

/-- 組の列の長さは、違うキーの数。 -/
theorem length_setL_int (f : Nat → Int) (w : Nat → Value) (i : Nat) :
    (setL [] (fun j => .int (f j)) w 0 i).length = distinctCnt f i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [setL_succ, length_hashInsert_int, ih]
    simp only [Nat.zero_add, lookup_setL_int, distinctCnt, Option.isSome_map]

/-- 書いた回数を値にした組の列（`h[k] += 1` の形）: キー `k` の検索の値は、既定値 0 で補えば `k` を書いた回数。 -/
theorem lookup_setL_cnt (f : Nat → Int) (i : Nat) (k : Int) :
    ((setL [] (fun j => .int (f j)) (fun j => .int (hitCnt f (f j) (j + 1))) 0 i).lookup (.int k)).getD (.int 0) =
      .int (hitCnt f k i) := by
  induction i with
  | zero => simp [hitCnt]
  | succ i ih =>
    rw [setL_succ, lookup_hashInsert_int]
    simp only [Nat.zero_add]
    by_cases hk : f i = k
    · subst hk; simp
    · simp only [hk, ite_false, ih]; simp [hitCnt, hk]

theorem hitCnt_eq_zero {f : Nat → Int} {k : Int} {i : Nat} : hitCnt f k i = 0 ↔ ∀ j < i, f j ≠ k := by
  induction i with
  | zero => simp [hitCnt]
  | succ i ih =>
    simp only [hitCnt]
    by_cases h : f i = k
    · simp only [h, ite_true]
      exact ⟨fun h' => by omega, fun hall => absurd h (hall i (by omega))⟩
    · simp only [h, ite_false, Nat.add_zero, ih]
      exact ⟨fun hall j hj => if hji : j < i then hall j hji else by
          have : j = i := by omega
          subst this; exact h,
        fun hall j hj => hall j (by omega)⟩

theorem hitCnt_le (f : Nat → Int) (k : Int) (i : Nat) : hitCnt f k i ≤ i := by
  induction i with
  | zero => simp [hitCnt]
  | succ i ih => simp only [hitCnt]; split <;> omega

/-- 書いた回数が 1 より大きいことは、前にも同じキーを書いたこと。 -/
theorem hitCnt_succ_gt_one (f : Nat → Int) (i : Nat) : 1 < hitCnt f (f i) (i + 1) ↔ (lastHit f (f i) i).isSome := by
  have h1 := (hitCnt_eq_zero (f := f) (k := f i) (i := i)).trans lastHit_eq_none.symm
  simp only [hitCnt, ite_true]
  cases hl : lastHit f (f i) i <;> simp_all <;> omega

/-- 続いた整数の余り: `0 < j - i < k` なら、`(lo + i)` と `(lo + j)` の `k` で割った余りは違う。 -/
theorem fmod_consec_ne {lo k : Int} {i j : Nat} (hk : 0 < k) (hij : i < j) (hjk : (j : Int) < i + k) :
    (lo + i).fmod k ≠ (lo + j).fmod k := by
  rw [Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt hk), Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt hk)]
  intro h
  have h1 : ((lo + j) - (lo + i)) % k = 0 := by rw [Int.sub_emod, h, Int.sub_self, Int.zero_emod]
  rw [show (lo + j) - (lo + i) = ((j : Int) - i) by omega, Int.emod_eq_of_lt (by omega) (by omega)] at h1
  omega

/-- 続いた整数の余り: `(lo + i + k)` と `(lo + i)` の `k` で割った余りは同じ。 -/
theorem fmod_add_self {lo k : Int} (i : Int) (hk : 0 < k) : (lo + i + k).fmod k = (lo + i).fmod k := by
  rw [Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt hk), Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt hk)]
  simp

/-- **続いた整数の余りの違うものの数**: `lo, lo + 1, …, lo + i - 1` を `k` で割った余り（`Int.fmod`、`0 < k`）の違うものの数は、
`i` と `k` の小さいほう。 -/
theorem distinctCnt_fmod {lo k : Int} (hk : 0 < k) (i : Nat) :
    distinctCnt (fun j => (lo + j).fmod k) i = min i k.toNat := by
  induction i with
  | zero => simp [distinctCnt]
  | succ i ih =>
    simp only [distinctCnt, ih]
    by_cases hik : (i : Int) < k
    · have hn : lastHit (fun j => (lo + j).fmod k) ((lo + i).fmod k) i = none :=
        lastHit_eq_none.2 fun j hj => fmod_consec_ne hk hj (by omega)
      simp only [hn, Option.isSome_none, Bool.false_eq_true, ite_false]
      omega
    · have hs : (lastHit (fun j => (lo + j).fmod k) ((lo + i).fmod k) i).isSome := by
        cases hn : lastHit (fun j => (lo + j).fmod k) ((lo + i).fmod k) i with
        | some _ => rfl
        | none =>
          have := lastHit_eq_none.1 hn (i - k.toNat) (by omega)
          refine absurd ?_ this
          have := fmod_add_self (lo := lo) ((i - k.toNat : Nat) : Int) hk
          rw [show lo + ((i - k.toNat : Nat) : Int) + k = lo + i by omega] at this
          exact this.symm
      simp only [hs, ite_true]
      omega

end SpinelSem
