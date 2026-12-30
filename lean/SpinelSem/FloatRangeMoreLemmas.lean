import SpinelSem.FloatRangeLemmas

/-!
# Float の Range の残り

docs/decisions/2026-12-05-float-range-more.md。意味論の対象外にしていた3つ（`cover?` に Range を渡す形、`minmax`、
始まりが Integer で終わりが Float の Range の繰り返し）の補題。

- `coverRangeR_int`: CRuby の `r_cover_range_p` を写した `coverRangeR` は、両端が Integer なら段階の前からある
  `rangeCoverRange` と同じ値
- `dispatch_frange_cover_range`・`dispatch_range_cover_frange`: `cover?` に Range を渡すと `coverRangeR`
- `frangeIn`・`blockLoop_frange_inv`・`each_frange_inv`: `(a..hi).each { ... }`（`a` は Integer、`hi` は Float）は、
  `frangeIn` が真の間 `a`, `a + 1`, ... を渡し、受け手を返す（Integer の Range の `each_range_inv` と同じ形）
- `frangeIn_of_lt`: `frangeIn` は前に向かって閉じている（`a + j` を渡すなら、それより前の `a + i` も渡す）
-/

namespace SpinelSem

/-! ## `cover?` に Range を渡す形 -/

theorem cmp_lt_iff (p q : Int) : compare p q = .lt ↔ p < q := Int.compare_eq_lt
theorem cmp_gt_iff (p q : Int) : compare p q = .gt ↔ q < p := Int.compare_eq_gt
theorem cmp_cases (p q : Int) :
    (compare p q = .lt ∧ p < q) ∨ (compare p q = .eq ∧ p = q) ∨ (compare p q = .gt ∧ q < p) := by
  rcases Int.lt_trichotomy p q with h | h | h
  · exact .inl ⟨(cmp_lt_iff p q).2 h, h⟩
  · subst h; exact .inr (.inl ⟨by simp, rfl⟩)
  · exact .inr (.inr ⟨(cmp_gt_iff p q).2 h, h⟩)
theorem ord_facts : ((Ordering.lt != .lt) = false ∧ (Ordering.eq != .lt) = true ∧ (Ordering.gt != .lt) = true) ∧
    ((Ordering.lt != .gt) = true ∧ (Ordering.eq != .gt) = true ∧ (Ordering.gt != .gt) = false) ∧
    ((Ordering.lt == .lt) = true ∧ (Ordering.eq == .lt) = false ∧ (Ordering.gt == .lt) = false) ∧
    ((Ordering.lt == .gt) = false ∧ (Ordering.eq == .gt) = false ∧ (Ordering.gt == .gt) = true) := by decide
theorem cmp_ne_lt (p q : Int) : (compare p q != .lt) = decide (q ≤ p) := by
  rcases cmp_cases p q with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> simp only [ord_facts] <;> simp <;> omega
theorem cmp_eq_lt (p q : Int) : (compare p q == .lt) = decide (p < q) := by
  rcases cmp_cases p q with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> simp only [ord_facts] <;> simp <;> omega
theorem cmp_eq_gt (p q : Int) : (compare p q == .gt) = decide (q < p) := by
  rcases cmp_cases p q with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> simp only [ord_facts] <;> simp <;> omega
theorem cmp_ne_gt (p q : Int) : (compare p q != .gt) = decide (p ≤ q) := by
  rcases cmp_cases p q with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> simp only [ord_facts] <;> simp <;> omega
/-- **両端が Integer なら `coverRangeR` は `rangeCoverRange`**（2026-12-05 に入れた Integer の Range どうしの `cover?` と、
CRuby の `r_cover_range_p` をそのまま写したものが一致する）。 -/
theorem coverRangeR_int (a b c d : Int) (x y : Bool) :
    coverRangeR (.int a) (.int b) x (.int c) (.int d) y = rangeCoverRange a b x c d y := by
  have hr : ∀ p q : Int, rLess (.int p) (.int q) = compare p q := fun _ _ => rfl
  cases x <;> cases y <;>
    simp only [coverRangeR, rangeCoverRange, hr, cmp_ne_lt, cmp_eq_lt, cmp_eq_gt, cmp_ne_gt, rangeEndsMax,
      Bool.false_eq_true, ite_false, ite_true, beq_self_eq_true, Bool.false_and, Bool.or_false, Bool.true_and]
  · by_cases h1 : d ≤ c
    · have h2 : ¬ c < d := by omega
      simp [h1]; omega
    · have hm : rangeMax c d true = .int (d - 1) := by
        simp only [rangeMax, rangeSize, ite_true]; rw [ite_eq_right_iff.mpr (by omega)]
      by_cases h3 : d ≤ b
      · have h4 : ¬ d < c := by omega
        have h5 : ¬ c = d := by omega
        have h6 : d - 1 ≤ b := by omega
        simp [h1, h3, h4, h5, h6]
      · simp only [hm, RangeEnd.toValue, numOrd, Option.getD_some, cmp_ne_lt]
        have h4 : ¬ d < c := by omega
        have h5 : ¬ c = d := by omega
        simp [h1, h3, h4, h5]
  · by_cases h1 : d ≤ c
    · simp [h1]; omega
    · have h4 : ¬ d < c := by omega
      have h5 : ¬ c = d := by omega
      simp [h1, h4, h5]

section Run
variable {c : Ctx} {st : St}

/-- Float の Range の `cover?` に Range を渡すと `coverRangeR`。受け手の端が数（`nil` でない）という前提をつけた
（端のない Range の `cover?(Range)` は意味論の対象外にした）。端が String でない前提をつけた（String の Range は `srangeSend`）。
渡す Range の端も数のとき（端がないか String なら `coverRangeAny`）。 -/
theorem dispatch_frange_cover_range (call : Callee) (lo hi c' d' : RangeEnd) (x y : Bool)
    (hlo : lo ≠ .nil := by simp) (hn : hi ≠ .nil := by simp) (hls : lo.isStr = false := by simp)
    (hhs : hi.isStr = false := by simp)
    (hc : c' ≠ .nil := by simp) (hd : d' ≠ .nil := by simp) (hcs : c'.isStr = false := by simp)
    (hds : d'.isStr = false := by simp) :
    dispatch call (.frange lo hi x) "cover?" [.frange c' d' y] c st = (.ok (.bool (coverRangeR lo hi x c' d' y)), st) := by
  rw [dispatch_frange (f := "cover?") (vs := [.frange c' d' y])]; simp [liftE, frangeSend, hlo, hn, hls, hhs, hc, hd, hcs, hds]

/-- Integer の Range の `cover?` に Float の Range を渡すと `coverRangeR`（渡す Range の端が数のとき）。 -/
theorem dispatch_range_cover_frange (call : Callee) (a b : Int) (c' d' : RangeEnd) (x y : Bool)
    (hc : c' ≠ .nil := by simp) (hd : d' ≠ .nil := by simp) (hcs : c'.isStr = false := by simp)
    (hds : d'.isStr = false := by simp) :
    dispatch call (.range a b x) "cover?" [.frange c' d' y] c st =
      (.ok (.bool (coverRangeR (.int a) (.int b) x c' d' y)), st) := by
  rw [dispatch_range (f := "cover?")]
  cases c' <;> cases d' <;> simp_all [liftE, evalSend, rangeCoverArg, RangeEnd.isNil, RangeEnd.isStr]

/-- Range を要素として比べる `include?`・`===` は false（`<=>` が nil）。端が String でない前提をつけた
（終わりのない String の Range の `include?` は TypeError）。 -/
theorem dispatch_frange_include_range (call : Callee) (lo hi c' d' : RangeEnd) (x y : Bool)
    (hls : lo.isStr = false := by simp) (hhs : hi.isStr = false := by simp) (hb : ¬ (lo = .nil ∧ hi = .nil) := by simp) :
    dispatch call (.frange lo hi x) "include?" [.frange c' d' y] c st = (.ok (.bool false), st) := by
  rw [dispatch_frange (f := "include?") (vs := [.frange c' d' y])]
  cases lo <;> cases hi <;> simp_all [liftE, frangeSend, RangeEnd.isStr, RangeEnd.isNil, frangeCover, frangeCover.frangeCoverN, Except.map]

end Run

/-! ## `minmax` -/

theorem builtinEnumTarget_rangeMinmax :
    builtinEnumTarget? "Range#minmax" = some (enumMinmaxM "Range" true, false) := by
  kernel_rfl

theorem hasProcRet_rangeMinmaxE : (enumMinmaxE true "Range").hasProcRet = false := by decide

/-- **Float の Range の `minmax`（ブロックなし）**: CRuby の `range_minmax` と同じく `min` と `max` を呼び、その2つの新しい配列を
返す（繰り返さない）。`max` が値 `m` のとき。端が String でない前提をつけた（String の Range は `srangeSend`）。 -/
theorem frange_minmax_call {ms : Methods} {k : Nat} {lo hi : RangeEnd} {x : Bool} {c : Ctx} {st : St} {m : Value}
    (hms : NoDef ms "Range#minmax") (hmax : frangeMax lo hi x = .ok m) (hlo : lo ≠ .nil := by simp)
    (hls : lo.isStr = false := by simp) (hhs : hi.isStr = false := by simp) :
    table ms (k + 1) (methodKey "Range" "minmax") [.frange lo hi x] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr [frangeMin lo hi x, m]] }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_rangeMinmax, invokeBuiltinO, invokeDefO, Methods.find?]
  simp [enumMinmaxM, enumMethod, withHomeO, catchRetO, Expr.hasProcRet, Expr.hasProcRetList, hasProcRet_rangeMinmaxE]
  simp [rubym, denote, selfVal, evalSelf, liftE, List.lookup, selfKey, denoteArgs_nil, denoteArgs_cons,
    arrLit, allocO, blockGivenM_run, blockMarker]
  have hmin : ∀ (call : Callee) (s : St), dispatch call (.frange lo hi x) "min" [] c s = (.ok (frangeMin lo hi x), s) :=
    fun call s => by rw [dispatch_frange (f := "min") (vs := [])]; simp [liftE, frangeSend, hlo, hls, hhs]
  have hmx : ∀ (call : Callee) (s : St), dispatch call (.frange lo hi x) "max" [] c s = (.ok m, s) :=
    fun call s => by rw [dispatch_frange (f := "max") (vs := [])]; simp [liftE, frangeSend, hmax, hls, hhs]
  simp [hmin, hmx, bindO, Expr.hasProcRet, Expr.hasProcRetList, enumR, Env.set, Env.lookup, List.lookup]

/-! ## 始まりが Integer で終わりが Float の Range の `each` -/

theorem ordLe_some_compare (a b : Int) : ordLe (some (compare a b)) = decide (a ≤ b) := by
  rcases Int.lt_trichotomy a b with h | h | h
  · simp [ordLe, Int.compare_eq_lt.mpr h, Int.le_of_lt h]
  · subst h; simp [ordLe]
  · have h1 : compare a b = .gt := Int.compare_eq_gt.mpr h
    simp [ordLe, h1, Int.not_le.2 h]
theorem ordLt_some_compare (a b : Int) : ordLt (some (compare a b)) = decide (a < b) := by
  rcases Int.lt_trichotomy a b with h | h | h
  · simp [ordLt, Int.compare_eq_lt.mpr h, h]
  · subst h; simp [ordLt]
  · have h1 : compare a b = .gt := Int.compare_eq_gt.mpr h
    simp [ordLt, h1, Int.lt_asymm h]
/-- Integer と Float の比べ方は Integer について単調: `P` が「比べる相手を小さくしても保たれる」性質なら、`n ≤ n'` で `n'` について
成り立てば `n` についても成り立つ。 -/
theorem cmpIntFloat_mono {n n' : Int} {f : Float.Model} (h : n ≤ n') (P : Option Ordering → Bool)
    (hP : ∀ a b a' : Int, a ≤ a' → P (some (compare a' b)) = true → P (some (compare a b)) = true)
    (h' : P (cmpIntFloat n' f) = true) : P (cmpIntFloat n f) = true := by
  unfold cmpIntFloat at h' ⊢
  split at h' <;> try assumption
  · exact hP n 0 n' h h'
  · unfold cmpIntFinite at h' ⊢
    split at h' <;> rename_i he <;> simp only [he, ite_true, ite_false]
    · exact hP _ _ _ h h'
    · exact hP _ _ _ (Int.mul_le_mul_of_nonneg_right h (Int.pow_nonneg (by decide))) h'


/-- `(a..hi).each` が `i` 回目に `a + i` を渡すか（`frangeNext` の条件。端を含まなければ `a + i < hi`、含めば `a + i <= hi`。
Integer と Float は正確に比べる）。終わりのない Range（`hi = nil`）はいつも渡す。 -/
def frangeIn (a : Int) (hi : RangeEnd) (x : Bool) (i : Nat) : Bool :=
  if hi = .nil then true
  else if x then ordLt (numOrd (.int (a + i)) hi.toValue) else ordLe (numOrd (.int (a + i)) hi.toValue)

theorem frangeNext_eq (a : Int) (hi : RangeEnd) (x : Bool) (i : Nat) (s : St) :
    frangeNext a hi x i s = if frangeIn a hi x i then some (.int (a + i)) else none := by
  unfold frangeNext frangeIn
  by_cases h : hi = .nil <;> simp [h]

/-- 始まりが Integer で終わりが Float の Range の繰り返しの不変条件。`a + i` を渡すのが `i < N` のときで（`hlt`）、`N` 回目は
渡さない（`hge`）とする。各回のブロックが `a + i` を受け取って成功し、`I (i + 1)` を保つなら、繰り返しは `I N` で終わる。 -/
theorem blockLoop_frange_inv {blk : List Value → St → Outcome Value} {a : Int} {hi : RangeEnd} {x : Bool} {N : Nat}
    (hlt : ∀ i, i < N → frangeIn a hi x i = true) (hge : frangeIn a hi x N = false)
    (I : Nat → St → Prop)
    (hstep : ∀ i, i < N → ∀ s, I i s → ∃ v s', blk [.int (a + i)] s = (.ok v, s') ∧ I (i + 1) s') :
    ∀ n i s, N - i < n → i ≤ N → I i s →
      ∃ ws s', blockLoop blk (frangeNext a hi x) i n s = (.ok ws, s') ∧ I N s' := by
  intro n
  induction n with
  | zero => intro i s h; omega
  | succ n ih =>
    intro i s hn hi hI
    by_cases hl : i < N
    · obtain ⟨v, s1, h1, hI1⟩ := hstep i hl s hI
      obtain ⟨ws, s2, h2, hI2⟩ := ih (i + 1) s1 (by omega) (by omega) hI1
      refine ⟨v :: ws, s2, ?_, hI2⟩
      simp [blockLoop, frangeNext_eq, hlt i hl, h1, h2]
    · have hi' : i = N := by omega
      subst hi'
      exact ⟨[], s, by simp [blockLoop, frangeNext_eq, hge], hI⟩

/-- **`(a..hi).each { ... }`（`a` は Integer、`hi` は Float）**: 上の不変条件で、Range そのものを返す（CRuby の `range_each_func`）。
`N` が上限より少ないこと。 -/
theorem each_frange_inv {mode : IntMode} {blk : List Value → St → Outcome Value} {a : Int} {hi : RangeEnd} {x : Bool} {N : Nat}
    {bound : Nat} {st : St}
    (hlt : ∀ i, i < N → frangeIn a hi x i = true) (hge : frangeIn a hi x N = false)
    (I : Nat → St → Prop)
    (hstep : ∀ i, i < N → ∀ s, I i s → ∃ v s', blk [.int (a + i)] s = (.ok v, s') ∧ I (i + 1) s')
    (hbound : N < bound) (h0 : I 0 st) :
    ∃ s', blockSendO mode blk bound (.frange (.int a) hi x) "each" [] st = (.ok (.frange (.int a) hi x), s') ∧ I N s' := by
  obtain ⟨ws, s', h, hI⟩ := blockLoop_frange_inv hlt hge I hstep bound 0 st (by omega) (by omega) h0
  refine ⟨s', ?_, hI⟩
  show stepMoreO mode blk bound (.frange (.int a) hi x) "each" [] st = _
  simp [stepMoreO, h, catchBrkO]

/-- **`frangeIn` は前に向かって閉じている**: `a + j` を渡すなら、`i ≤ j` の `a + i` も渡す（Integer と Float の比べ方は
Integer について単調）。`each_frange_inv` の `hlt` は `N - 1` 回目だけを確かめれば足りる。 -/
theorem frangeIn_of_le {a : Int} {hi : RangeEnd} {x : Bool} {i j : Nat} (hij : i ≤ j) (hj : frangeIn a hi x j = true) :
    frangeIn a hi x i = true := by
  have hle : a + (i : Int) ≤ a + (j : Int) := by omega
  have hlt : ∀ b a' b' : Int, a' ≤ b' → ordLt (some (compare b' b)) = true → ordLt (some (compare a' b)) = true := by
    intro b a' b' h1 h2; rw [ordLt_some_compare] at h2 ⊢; simp at h2 ⊢; omega
  have hle' : ∀ b a' b' : Int, a' ≤ b' → ordLe (some (compare b' b)) = true → ordLe (some (compare a' b)) = true := by
    intro b a' b' h1 h2; rw [ordLe_some_compare] at h2 ⊢; simp at h2 ⊢; omega
  unfold frangeIn at hj ⊢
  cases x <;> cases hi <;> simp only [ite_true, Bool.false_eq_true, ite_false, numOrd, RangeEnd.toValue] at hj ⊢ <;>
    try (simp [ordLe, ordLt] at hj; done)
  · exact hle' _ _ _ hle hj
  · exact cmpIntFloat_mono hle ordLe (fun a0 b0 a1 h1 h2 => hle' b0 a0 a1 h1 h2) hj
  · exact hlt _ _ _ hle hj
  · exact cmpIntFloat_mono hle ordLt (fun a0 b0 a1 h1 h2 => hlt b0 a0 a1 h1 h2) hj

end SpinelSem
