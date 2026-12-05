import SpinelSem.HeapLemmas
import SpinelSem.RubyMLemmas

/-!
# 段階101: `Array#first(n)`・`last(n)` の一般の補題

docs/decisions/2026-12-05-array-first-last.md。意味論は段階100 の `aryFirstLastN`（CRuby 4.0.4 の `ary_take_first_or_last_n` の写し）。

- `arr_first_n_run`・`arr_last_n_run`: `0 <= n`（long に収まる）なら、先頭・末尾の `n` 個の新しい配列（番地はいまのヒープの長さ）。
  元の配列は変えない
- `arr_first_neg_run`・`arr_last_neg_run`: 負の `n` は ArgumentError「negative array size」で、状態は変えない
- `dispatch_first_n`・`dispatch_last_n`: メソッド呼び出し（`dispatch`）の形
- 結果の列の性質: `lastN`（末尾の `n` 個）の長さ・`reverse` との関係・`first(n)` と `last(len - n)` をつなぐと元の列
-/

namespace SpinelSem

/-- `last(n)` が返す列: 末尾の `n` 個（`n` が長さより大きければ全部）。 -/
abbrev lastN (xs : List Value) (n : Nat) : List Value := xs.drop (xs.length - n)

section Run
variable {mode : IntMode} {a : Nat} {xs : List Value} {st : St}

/-- **`xs.first(n)`**（`0 <= n`、long に収まる）: 先頭の `n` 個の新しい配列。状態はヒープの末尾が伸びるだけ。 -/
theorem arr_first_n_run (h : arrGet st.heap a = some xs) {n : Nat} (hn : n ≤ 9223372036854775807) :
    arraySendO mode a "first" [.int n] st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (xs.take n)] }) := by
  have h1 : ¬ ((n : Int) < -9223372036854775808 ∨ 9223372036854775807 < (n : Int)) := by omega
  have h2 : ¬ (n : Int) < 0 := by omega
  simp [arraySendO, h, arraySendMore, aryFirstLastN, h1, h2, allocO]

/-- **`xs.last(n)`**（`0 <= n`、long に収まる）: 末尾の `n` 個の新しい配列。状態はヒープの末尾が伸びるだけ。 -/
theorem arr_last_n_run (h : arrGet st.heap a = some xs) {n : Nat} (hn : n ≤ 9223372036854775807) :
    arraySendO mode a "last" [.int n] st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (lastN xs n)] }) := by
  have h1 : ¬ ((n : Int) < -9223372036854775808 ∨ 9223372036854775807 < (n : Int)) := by omega
  have h2 : ¬ (n : Int) < 0 := by omega
  simp [arraySendO, h, arraySendMore, aryFirstLastN, h1, h2, allocO, lastN]

/-- **負の `n` の `xs.first(n)`**（long に収まる）: ArgumentError で、状態は変えない。 -/
theorem arr_first_neg_run (h : arrGet st.heap a = some xs) {n : Int} (hneg : n < 0) (hlo : -9223372036854775808 ≤ n) :
    arraySendO mode a "first" [.int n] st = (.error (.exc "ArgumentError" "negative array size"), st) := by
  have h1 : ¬ (n < -9223372036854775808 ∨ 9223372036854775807 < n) := by omega
  simp [arraySendO, h, arraySendMore, aryFirstLastN, h1, hneg]

/-- **負の `n` の `xs.last(n)`**（long に収まる）: ArgumentError で、状態は変えない。 -/
theorem arr_last_neg_run (h : arrGet st.heap a = some xs) {n : Int} (hneg : n < 0) (hlo : -9223372036854775808 ≤ n) :
    arraySendO mode a "last" [.int n] st = (.error (.exc "ArgumentError" "negative array size"), st) := by
  have h1 : ¬ (n < -9223372036854775808 ∨ 9223372036854775807 < n) := by omega
  simp [arraySendO, h, arraySendMore, aryFirstLastN, h1, hneg]

end Run

section Dispatch
variable {call : Callee} {c : Ctx} {st : St} {a : Nat} {xs : List Value}

/-- メソッド呼び出しの形の `xs.first(n)`。 -/
theorem dispatch_first_n (h : arrGet st.heap a = some xs) {n : Nat} (hn : n ≤ 9223372036854775807) :
    dispatch call (.ref "Array" a) "first" [.int n] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (xs.take n)] }) := by
  rw [dispatch_array]; exact arr_first_n_run h hn

/-- メソッド呼び出しの形の `xs.last(n)`。 -/
theorem dispatch_last_n (h : arrGet st.heap a = some xs) {n : Nat} (hn : n ≤ 9223372036854775807) :
    dispatch call (.ref "Array" a) "last" [.int n] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (lastN xs n)] }) := by
  rw [dispatch_array]; exact arr_last_n_run h hn

/-- メソッド呼び出しの形の、負の `n` の `xs.first(n)`。 -/
theorem dispatch_first_neg (h : arrGet st.heap a = some xs) {n : Int} (hneg : n < 0) (hlo : -9223372036854775808 ≤ n) :
    dispatch call (.ref "Array" a) "first" [.int n] c st = (.error (.exc "ArgumentError" "negative array size"), st) := by
  rw [dispatch_array]; exact arr_first_neg_run h hneg hlo

/-- メソッド呼び出しの形の、負の `n` の `xs.last(n)`。 -/
theorem dispatch_last_neg (h : arrGet st.heap a = some xs) {n : Int} (hneg : n < 0) (hlo : -9223372036854775808 ≤ n) :
    dispatch call (.ref "Array" a) "last" [.int n] c st = (.error (.exc "ArgumentError" "negative array size"), st) := by
  rw [dispatch_array]; exact arr_last_neg_run h hneg hlo

end Dispatch

/-! ## 結果の列の性質 -/

theorem lastN_length (xs : List Value) (n : Nat) : (lastN xs n).length = min n xs.length := by
  simp [lastN]; omega

/-- 末尾の `n` 個は、逆順にした列の先頭の `n` 個を逆順にしたもの。 -/
theorem lastN_eq_reverse (xs : List Value) (n : Nat) : lastN xs n = (xs.reverse.take n).reverse := by
  simp [lastN, List.take_reverse]

/-- 長さ以上の `n` なら全部。 -/
theorem lastN_of_le (xs : List Value) {n : Nat} (h : xs.length ≤ n) : lastN xs n = xs := by
  simp [lastN, Nat.sub_eq_zero_of_le h]

/-- `xs.first(n)` と `xs.last(xs.size - n)` をつなぐと元の列（`n` が長さ以下のとき）。 -/
theorem take_append_lastN (xs : List Value) {n : Nat} (h : n ≤ xs.length) : xs.take n ++ lastN xs (xs.length - n) = xs := by
  have e : xs.length - (xs.length - n) = n := by omega
  simp [lastN, e]

/-- 末尾の `n` 個の `i` 番目は、元の列の `len - n + i` 番目（引き算は 0 で止まる）。 -/
theorem lastN_getElem? (xs : List Value) (n i : Nat) : (lastN xs n)[i]? = xs[xs.length - n + i]? := by
  simp [lastN, List.getElem?_drop]

end SpinelSem
