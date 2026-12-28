import SpinelSem.HashLemmas
import SpinelSem.SumLoopLemmas

/-!
# map・select・reject・sum の仕様の証明に使う補題

docs/decisions/2026-12-01-map-select-sum.md。どれも「状態を変えないブロック」（引数から値を計算するだけのブロック）についての規則で、
ブロックの値を関数 `g` で書く。

- `sumInts_ints`: `sum` の足し算は、途中の和が Integer の範囲に収まれば Lean の `List.sum`
- `select_arr_pure`・`reject_arr_pure`・`sum_arr_pure`: 配列の `select`・`reject`・ブロックつきの `sum`
- `select_hash_pure`・`sum_hash_pure`: Hash の `select`（写しを回す）・ブロックつきの `sum`（`each` の数を増やして回す）
- `rangeSumE_cruby`・`rangeSumE_spinel`: `(a..b).sum(s)`
-/


namespace SpinelSem

/-! ## sum の足し算 -/

/-- 初期値 `a` に `ys` を左から足す。途中の和（`ys` の先頭 `i` 個までの和に `a` を足したもの）がどれも収まるなら、結果は `a + ys.sum`。 -/
theorem sumInts_ints {mode : IntMode} : ∀ (a : Int) (ys : List Int), (∀ i, Fits mode (a + (ys.take i).sum)) →
    sumInts mode (.int a) (ints ys) = .ok (.int (a + ys.sum))
  | a, [], _ => by simp [sumInts, ints]
  | a, y :: ys, h => by
    have h1 : Fits mode (a + y) := by simpa using h 1
    have ih := sumInts_ints (a + y) ys (fun i => by
      have := h (i + 1)
      simp only [List.take_succ_cons, List.sum_cons] at this
      rwa [Int.add_assoc])
    simp only [ints, List.map_cons] at ih ⊢
    simp only [sumInts, checkArgs_of_fits h1, ih, List.sum_cons, Int.add_assoc]

/-! ## 残す値の印 -/

@[simp] theorem selPicks_nil : selPicks [] = [] := rfl
@[simp] theorem selPicks_mark (xs : List Value) (rs : List Value) : selPicks (selMark xs :: rs) = xs :: selPicks rs := by
  simp [selPicks, selMark, List.map_map, Function.comp_def]
@[simp] theorem selPicks_nilv (rs : List Value) : selPicks (.nil :: rs) = selPicks rs := by
  simp [selPicks]

theorem selVals_map {α : Type} (xs : List α) (f : α → Value) (p : α → Bool) :
    selVals (xs.map (fun x => if p x then selMark [f x] else .nil)) = (xs.filter p).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold selVals at ih ⊢
    by_cases hp : p x
    · rw [List.map_cons, ite_eq_left_of_eq_true _ _ (eq_true hp), selPicks_mark, List.filter_cons_of_pos hp, List.filterMap_cons, ih]; rfl
    · rw [List.map_cons, ite_eq_right_of_eq_false _ _ (eq_false hp), selPicks_nilv, List.filter_cons_of_neg hp, ih]

theorem selPairs_map (es : List (Value × Value)) (p : Value × Value → Bool) :
    selPairs (es.map (fun e => if p e then selMark [e.1, e.2] else .nil)) = es.filter p := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    unfold selPairs at ih ⊢
    by_cases hp : p e
    · rw [List.map_cons, ite_eq_left_of_eq_true _ _ (eq_true hp), selPicks_mark, List.filter_cons_of_pos hp, List.filterMap_cons, ih]
    · rw [List.map_cons, ite_eq_right_of_eq_false _ _ (eq_false hp), selPicks_nilv, List.filter_cons_of_neg hp, ih]

/-! ## 配列 -/

/-- 状態を変えないブロックで配列を回すと、ブロックの値を集める。 -/
theorem blockLoop_arr_pure {blk : List Value → St → Outcome Value} {b : Nat} {ys : List Value} {g : Value → Value}
    {st : St} (ha : arrGet st.heap b = some ys) (hb : ∀ x ∈ ys, blk [x] st = (.ok (g x), st)) :
    ∀ n i, ys.length - i < n → blockLoop blk (arrNext b) i n st = (.ok ((ys.drop i).map g), st)
  | 0, _, h => by omega
  | n + 1, i, h => by
    by_cases hi : i < ys.length
    · have hx : arrNext b i st = some ys[i] := by simp [arrNext, ha, hi]
      have ih := blockLoop_arr_pure ha hb n (i + 1) (by omega)
      simp only [blockLoop, hx, hb _ (List.getElem_mem hi), bindO_ok, ih]
      rw [List.drop_eq_getElem_cons hi]; rfl
    · have hx : arrNext b i st = none := by simp [arrNext, ha]; omega
      simp [blockLoop, hx, List.drop_eq_nil_of_le (by omega : ys.length ≤ i)]

/-- `select` の繰り返し（添字を渡し、ブロックの後で要素を読み直す）。状態を変えないブロックなら、渡した要素を残す。 -/
theorem blockLoop_arr_select {blk : List Value → St → Outcome Value} {b : Nat} {ys : List Value} {g : Value → Value}
    {st : St} (ha : arrGet st.heap b = some ys) (hb : ∀ x ∈ ys, blk [x] st = (.ok (g x), st)) :
    ∀ n i, ys.length - i < n →
      blockLoop (postBlk blk (arrIdxPre b) (arrSelPost b)) (arrIdxNext b) i n st =
        (.ok ((ys.drop i).map (fun x => if (g x).truthy then selMark [x] else .nil)), st)
  | 0, _, h => by omega
  | n + 1, i, h => by
    by_cases hi : i < ys.length
    · have hx : arrNext b i st = some ys[i] := by simp [arrNext, ha, hi]
      have ih := blockLoop_arr_select ha hb n (i + 1) (by omega)
      have hpre : arrIdxPre b [.int i] st = some [ys[i]] := by simp [arrIdxPre, hx]
      have hpost : arrSelPost b [.int i] [ys[i]] (g ys[i]) st =
          (if (g ys[i]).truthy then selMark [ys[i]] else .nil) := by
        unfold arrSelPost; split <;> simp [hx]
      have hp : postBlk blk (arrIdxPre b) (arrSelPost b) [.int i] st =
          (.ok (if (g ys[i]).truthy then selMark [ys[i]] else .nil), st) := by
        simp only [postBlk, hpre, hb _ (List.getElem_mem hi), bindO_ok, hpost]
      have hn : arrIdxNext b i st = some (.int i) := by simp [arrIdxNext, hx]
      simp only [blockLoop, hn, hp, bindO_ok, ih]
      rw [List.drop_eq_getElem_cons hi]; rfl
    · have hx : arrNext b i st = none := by simp [arrNext, ha]; omega
      simp [blockLoop, arrIdxNext, hx, List.drop_eq_nil_of_le (by omega : ys.length ≤ i)]

/-- `reject` の繰り返し（渡した要素を、ブロックの値が偽なら残す）。 -/
theorem blockLoop_arr_reject {blk : List Value → St → Outcome Value} {b : Nat} {ys : List Value} {g : Value → Value}
    {st : St} (ha : arrGet st.heap b = some ys) (hb : ∀ x ∈ ys, blk [x] st = (.ok (g x), st)) (n : Nat)
    (hn : ys.length < n) :
    blockLoop (postBlk blk preId (keepPost false)) (arrNext b) 0 n st =
      (.ok (ys.map (fun x => if !(g x).truthy then selMark [x] else .nil)), st) := by
  have hb' : ∀ x ∈ ys, postBlk blk preId (keepPost false) [x] st =
      (.ok (if !(g x).truthy then selMark [x] else .nil), st) := by
    intro x hx
    simp only [postBlk, preId, hb x hx, bindO_ok, keepPost]
    cases (g x).truthy <;> simp
  have := blockLoop_arr_pure (g := fun x => if !(g x).truthy then selMark [x] else .nil) ha hb' n 0 (by omega)
  simpa using this

/-- `ary.select { ... }`（状態を変えないブロック）: ブロックの値が真の要素だけの新しい配列を、ヒープの末尾に置いて返す。 -/
theorem select_arr_pure {mode : IntMode} {blk : List Value → St → Outcome Value} {b : Nat} {ys : List Value}
    {g : Value → Value} {st : St} {n : Nat} (ha : arrGet st.heap b = some ys)
    (hb : ∀ x ∈ ys, blk [x] st = (.ok (g x), st)) (hn : ys.length < n) :
    blockSendO mode blk n (.ref "Array" b) "select" [] st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (ys.filter (fun x => (g x).truthy))] }) := by
  have h := blockLoop_arr_select ha hb n 0 (by omega)
  simp only [List.drop_zero] at h
  have hv := selVals_map ys id (fun x => (g x).truthy)
  simp only [id] at hv
  simp [blockSendO, h, hv, allocO]

/-- `ary.reject { ... }`（状態を変えないブロック）: ブロックの値が偽の要素だけの新しい配列。 -/
theorem reject_arr_pure {mode : IntMode} {blk : List Value → St → Outcome Value} {b : Nat} {ys : List Value}
    {g : Value → Value} {st : St} {n : Nat} (ha : arrGet st.heap b = some ys)
    (hb : ∀ x ∈ ys, blk [x] st = (.ok (g x), st)) (hn : ys.length < n) :
    blockSendO mode blk n (.ref "Array" b) "reject" [] st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (ys.filter (fun x => !(g x).truthy))] }) := by
  have h := blockLoop_arr_reject ha hb n hn
  have hv := selVals_map ys id (fun x => !(g x).truthy)
  simp only [id] at hv
  simp only [blockSendO, h, catchBrkO_ok]
  rw [hv]
  simp [allocO]

/-- `ary.sum { ... }`（状態を変えないブロック）: ブロックの値を 0 に足した値（足し算が成功するとき）。 -/
theorem sum_arr_pure {mode : IntMode} {blk : List Value → St → Outcome Value} {b : Nat} {ys : List Value}
    {g : Value → Value} {st : St} {n : Nat} {v : Value} (ha : arrGet st.heap b = some ys)
    (hb : ∀ x ∈ ys, blk [x] st = (.ok (g x), st)) (hn : ys.length < n) (hs : sumInts mode (.int 0) (ys.map g) = .ok v) :
    blockSendO mode blk n (.ref "Array" b) "sum" [] st = (.ok v, st) := by
  have h := sumIterO_of_blockLoop (k := blockSumO mode (.int 0)) (blockLoop_arr_pure ha hb n 0 (by omega))
  rw [show blockSumO mode (.int 0) _ st = (.ok v, st) by simp [blockSumO, hs]] at h
  exact sumStopO_of_iter h

/-! ## Hash -/

/-- Hash の `select` の繰り返し（写し `es` を回す）。 -/
theorem blockLoop_hash_select {blk : List Value → St → Outcome Value} {es : List (Value × Value)}
    {g : Value × Value → Value} {st : St} (keep : Bool) (hb : ∀ e ∈ es, blk [e.1, e.2] st = (.ok (g e), st)) :
    ∀ n i, es.length - i < n →
      blockLoop (postBlk blk (snapPre es) (keepPost keep)) (timesNext es.length) i n st =
        (.ok ((es.drop i).map (fun e => if (g e).truthy = keep then selMark [e.1, e.2] else .nil)), st)
  | 0, _, h => by omega
  | n + 1, i, h => by
    by_cases hi : i < es.length
    · have hx : timesNext es.length i st = some (.int i) := by simp [timesNext]; omega
      have ih := blockLoop_hash_select keep hb n (i + 1) (by omega)
      have hp : postBlk blk (snapPre es) (keepPost keep) [.int i] st =
          (.ok (if (g es[i]).truthy = keep then selMark [es[i].1, es[i].2] else .nil), st) := by
        simp [postBlk, snapPre, List.getElem?_eq_getElem hi, hb _ (List.getElem_mem hi), keepPost]
      simp only [blockLoop, hx, hp, bindO_ok, ih]
      rw [List.drop_eq_getElem_cons hi]; rfl
    · have hx : timesNext es.length i st = none := by simp [timesNext]; omega
      simp [blockLoop, hx, List.drop_eq_nil_of_le (by omega : es.length ≤ i)]

/-- `h.select { |k, v| ... }`（状態を変えないブロック）: ブロックの値が真の組だけの新しい Hash（既定値は nil）を、
ヒープの末尾に置いて返す。元の Hash は変えない。 -/
theorem select_hash_pure {mode : IntMode} {blk : List Value → St → Outcome Value} {a : Nat}
    {es : List (Value × Value)} {d : Value} {m : Nat} {g : Value × Value → Value} {st : St} {n : Nat}
    (ha : hashGet st.heap a = some (es, d, m)) (hb : ∀ e ∈ es, blk [e.1, e.2] st = (.ok (g e), st))
    (hn : es.length < n) :
    blockSendO mode blk n (.ref "Hash" a) "select" [] st =
      (.ok (.ref "Hash" st.heap.length),
        { st with heap := st.heap ++ [.hash (es.filter (fun e => (g e).truthy)) .nil 0] }) := by
  have h := blockLoop_hash_select true hb n 0 (by omega)
  simp only [List.drop_zero] at h
  have hv := selPairs_map es (fun e => (g e).truthy = true)
  simp only [decide_eq_true_eq] at hv
  simp [blockSendO, hashSelO, ha, h, hv, allocO]

/-- 状態を変えないブロックで Hash の組を回す（`each` の数を増やした状態 `s` で）。 -/
theorem blockLoop_hash_pure {blk : List Value → St → Outcome Value} {a : Nat} {es : List (Value × Value)} {d : Value}
    {m : Nat} {g : Value × Value → Value} {s : St} (ha : hashGet s.heap a = some (es, d, m))
    (hb : ∀ e ∈ es, blk [e.1, e.2] s = (.ok (g e), s)) :
    ∀ n i, es.length - i < n →
      blockLoop (hashSkipW es a (hashEntryBlk blk a)) (timesNext es.length) i n s = (.ok ((es.drop i).map g), s)
  | 0, _, h => by omega
  | n + 1, i, h => by
    by_cases hi : i < es.length
    · have hx : timesNext es.length i s = some (.int i) := by simp [timesNext]; omega
      have ih := blockLoop_hash_pure ha hb n (i + 1) (by omega)
      have he : hashSkipW es a (hashEntryBlk blk a) [.int i] s = (.ok (g es[i]), s) := by
        simp [hashSkipW, hashSkipArg, hashEntryBlk, hashEntry?, ha, List.getElem?_eq_getElem hi, hb _ (List.getElem_mem hi)]
      simp only [blockLoop, hx, he, bindO_ok, ih]
      rw [List.drop_eq_getElem_cons hi]; rfl
    · have hx : timesNext es.length i s = none := by simp [timesNext]; omega
      simp [blockLoop, hx, List.drop_eq_nil_of_le (by omega : es.length ≤ i)]

theorem hashGet_iterSet' {st : St} {a : Nat} {es : List (Value × Value)} {d : Value} {n : Nat} (f : Nat → Nat)
    (ha : st.heap[a]? = some (.hash es d n)) : hashGet (hashIterSet f a st).heap a = some (es, d, f n) := by
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.1 ha
  simp [hashIterSet, heq, St.setHeap, hashGet, hlt]

/-- `h.sum { |k, v| ... }`（状態を変えないブロック。ブロックは `each` の数を1つ増やした状態で動く）:
ブロックの値を 0 に足した値（足し算が成功するとき）。状態は元のまま。 -/
theorem sum_hash_pure {mode : IntMode} {blk : List Value → St → Outcome Value} {a : Nat}
    {es : List (Value × Value)} {d : Value} {m : Nat} {g : Value × Value → Value} {st : St} {n : Nat} {v : Value}
    (ha : st.heap[a]? = some (.hash es d m))
    (hb : ∀ e ∈ es, blk [e.1, e.2] (hashIterSet (· + 1) a st) = (.ok (g e), hashIterSet (· + 1) a st))
    (hn : es.length < n) (hs : sumInts mode (.int 0) (es.map g) = .ok v) :
    blockSendO mode blk n (.ref "Hash" a) "sum" [] st = (.ok v, st) := by
  have h := blockLoop_hash_pure (hashGet_iterSet' (· + 1) ha) hb n 0 (by omega)
  simp only [List.drop_zero] at h
  have hk : (fun rs s => blockSumO mode (.int 0) (hashDropSkips es a rs s) s) (es.map g) (hashIterSet (· + 1) a st) =
      (.ok v, hashIterSet (· + 1) a st) := by
    simp only [hashDropSkips, hashGetF, hashGet_iterSet' (· + 1) ha, Option.map_some, if_true, blockSumO, hs]
  simp only [blockSendO, hashSumIterO, hashGetF, hashGet_of_eq ha]
  have h2 := (sumStopO_of_blockLoop (k := fun rs s => blockSumO mode (.int 0) (hashDropSkips es a rs s) s) h
    (fun m e => by have h3 := (congrArg Prod.fst hk).symm.trans e; cases h3)).trans hk
  simp only [h2, hashIterSet_back ha]

/-! ## Range -/

/-- CRuby モードの `(a..b).sum(s)`（`x` なら `a...b`）は閉じた式。 -/
theorem rangeSumE_cruby (a b : Int) (x : Bool) (s : Int) :
    rangeSumE .cruby a b x s = .ok (.int (s + intRangeSum a (if x then b - 1 else b))) := rfl

/-- 1 から n までの和は、n が 1 より小さければ 0、そうでなければ n(n+1)/2。 -/
theorem intRangeSum_one (n : Int) : intRangeSum 1 n = if n < 1 then 0 else n * (n + 1) / 2 := by
  unfold intRangeSum
  by_cases h : n < 1
  · simp [h]
  · simp only [h, ite_false]
    congr 1
    rw [Int.add_comm 1 n]
    congr 1
    omega

/-- `(1..n).sum`: CRuby モードか、n が 2^30 以下なら（Spinel モード）、n(n+1)/2（n が 1 より小さければ 0）。 -/
theorem rangeSumE_one (mode : IntMode) (n : Int) (hm : mode = .cruby ∨ n ≤ 2 ^ 30) :
    rangeSumE mode 1 n false 0 = .ok (.int (if n < 1 then 0 else n * (n + 1) / 2)) := by
  rcases hm with h | h
  · subst h; simp [rangeSumE_cruby, intRangeSum_one]
  · cases mode with
    | cruby => simp [rangeSumE_cruby, intRangeSum_one]
    | spinel =>
      have hb : 0 ≤ intRangeSum 1 n ∧ intRangeSum 1 n ≤ 2 ^ 30 * (2 ^ 30 + 1) / 2 := by
        rw [intRangeSum_one]
        by_cases h1 : n < 1
        · simp [h1]
        · simp only [h1, ite_false]
          have hp0 : 0 ≤ n * (n + 1) := Int.mul_nonneg (by omega) (by omega)
          have hp1 : n * (n + 1) ≤ 2 ^ 30 * (2 ^ 30 + 1) :=
            Int.mul_le_mul h (by omega) (by omega) (by decide)
          generalize n * (n + 1) = P at hp0 hp1
          constructor <;> omega
      have hlen : n - 1 + 1 ≤ spinelRangeSumMax := by unfold spinelRangeSumMax; omega
      have hfit : inInt64 (intRangeSum 1 n) = true := by
        simp only [inInt64, int64Min, int64Max, Bool.and_eq_true]
        exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
      have hfit0 : inInt64 (0 + intRangeSum 1 n) = true := by simpa using hfit
      simp only [rangeSumE, ite_false, show ¬ (1 : Int) < 0 by decide, Bool.false_eq_true]
      rw [ite_eq_left ⟨hlen, by decide, hfit, by decide, hfit0⟩, intRangeSum_one]
      simp

end SpinelSem
