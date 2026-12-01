import SpinelSem.EnumLemmas

/-!
# BalasRuby 段階19: count・min・max・sort・inject の仕様の証明に使う補題

docs/decisions/2026-12-01-count-sort-inject.md。

- `intsOf?_ints`・`arr_count_run`・`arr_min_run`・`arr_max_run`・`arr_sort_run`: ブロックなしの配列のメソッドを状態に当てた形
- `intSort_perm`・`intSort_sorted`: `sort` の並べ方（挿入ソート）は並べ替えで、小さい順
- `foldl_max_mem`・`le_foldl_max` など: `max`・`min` は要素のどれかで、どの要素以上（以下）
- `count_arr_pure`: 状態を変えないブロックの `count { ... }`
- `injFold`・`injectO_pure`: 状態を変えないブロックの `inject`（途中の値の左からの畳み込み）
-/

set_option linter.unusedSimpArgs false

namespace SpinelSem

/-! ## 要素がすべて Integer の配列 -/

@[simp] theorem intsOf?_ints (ns : List Int) : intsOf? (ints ns) = some ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp only [ints, List.map_cons] at ih ⊢; simp [intsOf?, ih]

section Run
variable {mode : IntMode} {st : St}

theorem arr_count_run {a : Nat} {ys : List Value} (h : arrGet st.heap a = some ys) :
    arraySendO mode a "count" [] st = (.ok (.int ys.length), st) := by
  simp [arraySendO, h]

theorem arr_min_run {a : Nat} {ns : List Int} (h : arrGet st.heap a = some (ints ns)) :
    arraySendO mode a "min" [] st = (.ok (intsMin ns), st) := by
  simp [arraySendO, h]

theorem arr_max_run {a : Nat} {ns : List Int} (h : arrGet st.heap a = some (ints ns)) :
    arraySendO mode a "max" [] st = (.ok (intsMax ns), st) := by
  simp [arraySendO, h]

/-- `ary.sort`（整数の配列）: 小さい順に並べた新しい配列をヒープの末尾に置いて返す。 -/
theorem arr_sort_run {a : Nat} {ns : List Int} (h : arrGet st.heap a = some (ints ns)) :
    arraySendO mode a "sort" [] st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (ints (intSort ns))] }) := by
  simp only [arraySendO, h, intsOf?_ints, allocO]
  rfl

end Run

/-! ## sort（挿入ソート） -/

theorem intInsert_perm (x : Int) : ∀ ys : List Int, (intInsert x ys).Perm (x :: ys)
  | [] => .refl _
  | y :: ys => by
    unfold intInsert
    split
    · exact .refl _
    · exact ((intInsert_perm x ys).cons y).trans (.swap x y ys)

theorem intSort_perm : ∀ ns : List Int, (intSort ns).Perm ns
  | [] => .refl _
  | n :: ns => (intInsert_perm n _).trans ((intSort_perm ns).cons n)

theorem intInsert_sorted (x : Int) : ∀ ys : List Int, ys.Pairwise (· ≤ ·) → (intInsert x ys).Pairwise (· ≤ ·)
  | [], _ => by simp [intInsert]
  | y :: ys, h => by
    unfold intInsert
    split
    · rename_i hxy
      refine List.Pairwise.cons (fun z hz => ?_) h
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hxy
      · exact Int.le_trans hxy (List.rel_of_pairwise_cons h hz)
    · rename_i hxy
      have hs := intInsert_sorted x ys h.of_cons
      refine List.Pairwise.cons (fun z hz => ?_) hs
      rcases List.mem_cons.1 ((intInsert_perm x ys).mem_iff.1 hz) with rfl | hz
      · omega
      · exact List.rel_of_pairwise_cons h hz

/-- `sort` の並べ方は小さい順。 -/
theorem intSort_sorted : ∀ ns : List Int, (intSort ns).Pairwise (· ≤ ·)
  | [] => .nil
  | n :: ns => intInsert_sorted n _ (intSort_sorted ns)

@[simp] theorem intSort_length (ns : List Int) : (intSort ns).length = ns.length := (intSort_perm ns).length_eq

/-! ## max・min -/

theorem foldl_max_mem : ∀ (n : Int) (ns : List Int), ns.foldl max n ∈ n :: ns
  | n, [] => by simp
  | n, m :: ns => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 (foldl_max_mem (max n m) ns) with h | h
    · rw [h]; rcases Int.le_total n m with hle | hle
      · rw [Int.max_eq_right hle]; simp
      · rw [Int.max_eq_left hle]; simp
    · simp [h]

theorem le_foldl_max : ∀ (n : Int) (ns : List Int), ∀ x ∈ n :: ns, x ≤ ns.foldl max n
  | n, [], x, hx => by simp at hx ⊢; omega
  | n, m :: ns, x, hx => by
    simp only [List.foldl_cons]
    have ih := le_foldl_max (max n m) ns
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Int.le_trans (Int.le_max_left _ _) (ih _ (List.mem_cons_self ..))
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact Int.le_trans (Int.le_max_right _ _) (ih _ (List.mem_cons_self ..))
      · exact ih _ (List.mem_cons_of_mem _ hx)

theorem foldl_min_mem : ∀ (n : Int) (ns : List Int), ns.foldl min n ∈ n :: ns
  | n, [] => by simp
  | n, m :: ns => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 (foldl_min_mem (min n m) ns) with h | h
    · rw [h]; rcases Int.le_total n m with hle | hle
      · rw [Int.min_eq_left hle]; simp
      · rw [Int.min_eq_right hle]; simp
    · simp [h]

theorem foldl_min_le : ∀ (n : Int) (ns : List Int), ∀ x ∈ n :: ns, ns.foldl min n ≤ x
  | n, [], x, hx => by simp at hx ⊢; omega
  | n, m :: ns, x, hx => by
    simp only [List.foldl_cons]
    have ih := foldl_min_le (min n m) ns
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Int.le_trans (ih _ (List.mem_cons_self ..)) (Int.min_le_left _ _)
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact Int.le_trans (ih _ (List.mem_cons_self ..)) (Int.min_le_right _ _)
      · exact ih _ (List.mem_cons_of_mem _ hx)

/-! ## count { ... } -/

/-- `ary.count { ... }`（状態を変えないブロック）: ブロックの値が真の要素の数。状態を変えない。 -/
theorem count_arr_pure {mode : IntMode} {blk : List Value → St → Outcome Value} {b : Nat} {ys : List Value}
    {g : Value → Value} {st : St} {n : Nat} (ha : arrGet st.heap b = some ys)
    (hb : ∀ x ∈ ys, blk [x] st = (.ok (g x), st)) (hn : ys.length < n) :
    blockSendO mode blk n (.ref "Array" b) "count" [] st = (.ok (.int (ys.countP (fun x => (g x).truthy))), st) := by
  have h := blockLoop_arr_pure ha hb n 0 (by omega)
  simp [blockSendO, h, countTruthy, List.countP_map, Function.comp_def]

/-! ## inject -/

/-- `inject` の途中の値の左からの畳み込み（ブロックの値を `g` で書く）。初期値がなければ最初の要素から始める。 -/
def injFold (g : Value → Value → Value) : Option Value → List Value → Option Value
  | acc, [] => acc
  | none, x :: xs => injFold g (some x) xs
  | some m, x :: xs => injFold g (some (g m x)) xs

theorem injFold_snoc (g : Value → Value → Value) :
    ∀ (acc : Option Value) (l : List Value) (x : Value),
      injFold g acc (l ++ [x]) = some (match injFold g acc l with | none => x | some m => g m x)
  | none, [], _ => rfl
  | some _, [], _ => rfl
  | none, y :: l, x => injFold_snoc g (some y) l x
  | some m, y :: l, x => injFold_snoc g (some (g m y)) l x

/-- 状態を変えないブロックの `inject` の繰り返し（`i` 回目から）。ブロックは、`i` 回目の前の途中の値が `m` のとき
`m` と `i` 番目の要素で `g` の値を返せばよい（途中の値についての前提は、そこまでの畳み込みの値でだけ要る）。 -/
theorem injLoop_pure {blk : List Value → St → Outcome Value} {next : Nat → St → Option Value} {ys : List Value}
    {g : Value → Value → Value} {init : Option Value} {st : St}
    (hn : ∀ i, next i st = ys[i]?)
    (hb : ∀ i (hi : i < ys.length) m, injFold g init (ys.take i) = some m → blk [m, ys[i]] st = (.ok (g m ys[i]), st)) :
    ∀ n i, ys.length - i < n → i ≤ ys.length →
      injLoop blk next i n (injFold g init (ys.take i)) st = (.ok ((injFold g init ys).getD .nil), st)
  | 0, _, h, _ => by omega
  | n + 1, i, h, hi => by
    by_cases hlt : i < ys.length
    · have hx : next i st = some ys[i] := by rw [hn]; simp [hlt]
      have ih := injLoop_pure hn hb n (i + 1) (by omega) (by omega)
      rw [List.take_succ_eq_append_getElem hlt, injFold_snoc] at ih
      cases hA : injFold g init (ys.take i) with
      | none =>
        rw [hA] at ih
        simp only [injLoop, hx]
        exact ih
      | some m =>
        rw [hA] at ih
        simp only [injLoop, hx, hb i hlt m hA, bindO_ok]
        exact ih
    · have hl : i = ys.length := by omega
      subst hl
      have hx : next ys.length st = none := by rw [hn]; simp
      simp [injLoop, hx, List.take_length]

/-- 状態を変えないブロックの `inject`（初期値 `init`。なければ none）: 畳み込みの値（空で初期値がなければ nil）を返し、状態を変えない。 -/
theorem injectO_pure {blk : List Value → St → Outcome Value} {next : Nat → St → Option Value} {ys : List Value}
    {g : Value → Value → Value} {init : Option Value} {st : St} {bound : Nat}
    (hn : ∀ i, next i st = ys[i]?)
    (hb : ∀ i (hi : i < ys.length) m, injFold g init (ys.take i) = some m → blk [m, ys[i]] st = (.ok (g m ys[i]), st))
    (hbound : ys.length < bound) :
    injectO blk next bound init st = (.ok ((injFold g init ys).getD .nil), st) := by
  have h := injLoop_pure hn hb bound 0 (by omega) (by omega)
  simp only [List.take_zero] at h
  have h0 : injFold g init [] = init := by cases init <;> rfl
  rw [h0] at h
  simp [injectO, h]

/-- 配列の `i` 回目は、いまの配列の `i` 番目。 -/
theorem arrNext_eq {b : Nat} {ys : List Value} {st : St} (ha : arrGet st.heap b = some ys) (i : Nat) :
    arrNext b i st = ys[i]? := by
  simp [arrNext, ha]

/-- `1..n`（n は自然数）の `i` 回目は、`1 + i`（n 個まで）。 -/
theorem rangeNext_one (n : Nat) (i : Nat) (st : St) :
    rangeNext 1 n false i st = ((List.range n).map (fun k : Nat => Value.int (1 + k)))[i]? := by
  simp only [rangeNext, Bool.false_eq_true, ite_false, List.getElem?_map, List.getElem?_range]
  by_cases h : i < n
  · simp [h]; omega
  · simp [h]; omega

end SpinelSem
