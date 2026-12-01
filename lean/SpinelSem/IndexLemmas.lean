import SpinelSem.FoldLemmas
import SpinelSem.ReturnLemmas

/-!
# BalasRuby 段階20: each_with_index の仕様の証明に使う補題

docs/decisions/2026-12-01-each-with-index.md。

- `blockLoop_idx_arr_inv`・`each_with_index_arr_inv`: 配列の `each_with_index` の繰り返しの不変条件
  （各回のブロックに要素と添字の2つが渡る。ヒープの配列が変わらないこと）
- `blockLoop_idx_arr_stop`・`each_with_index_arr_stop`: `j` 回目のブロックが（`break` 以外で）止まると、`each_with_index` も同じ失敗で止まる
- `idxSum`: 添字つきの和 `Σ g i xs[i]`（`idxSum_take_succ` で1つずつ伸ばす）
-/

set_option linter.unusedSimpArgs false

namespace SpinelSem

section Loop
variable {mode : IntMode}

/-- 配列 `ys`（番地 `b`）についての `each_with_index` の繰り返しの不変条件。各回のブロック（要素と添字を受ける）が成功して
`I (i + 1)` を保ち、ヒープの配列が変わらないなら、繰り返しは `I ys.length` で終わる。 -/
theorem blockLoop_idx_arr_inv {blk : List Value → St → Outcome Value} {b : Nat} {ys : List Value}
    (I : Nat → St → Prop) (hh : ∀ i s, I i s → arrGet s.heap b = some ys)
    (hstep : ∀ i (hi : i < ys.length) s, I i s → ∃ v s', blk [ys[i], .int i] s = (.ok v, s') ∧ I (i + 1) s') :
    ∀ n i s, ys.length - i < n → i ≤ ys.length → I i s →
      ∃ ws s', blockLoop (postBlk blk (idxPairPre (arrNext b)) valPost) (idxNext (arrNext b)) i n s = (.ok ws, s') ∧
        I ys.length s' := by
  intro n
  induction n with
  | zero => intro i s h; omega
  | succ n ih =>
    intro i s hn hi hI
    have hb := hh i s hI
    by_cases hlt : i < ys.length
    · obtain ⟨v, s1, h1, hI1⟩ := hstep i hlt s hI
      obtain ⟨ws, s2, h2, hI2⟩ := ih (i + 1) s1 (by omega) (by omega) hI1
      refine ⟨v :: ws, s2, ?_, hI2⟩
      simp [blockLoop, idxNext, idxPairPre, postBlk, valPost, arrNext, hb, List.getElem?_eq_getElem hlt, h1, h2]
    · have hi' : i = ys.length := by omega
      subst hi'
      refine ⟨[], s, ?_, hI⟩
      simp [blockLoop, idxNext, arrNext, hb]

/-- `ary.each_with_index { |x, i| ... }`: 上の不変条件で、配列を返す。 -/
theorem each_with_index_arr_inv {blk : List Value → St → Outcome Value} {b : Nat} {ys : List Value} {bound : Nat} {st : St}
    (I : Nat → St → Prop) (hh : ∀ i s, I i s → arrGet s.heap b = some ys)
    (hstep : ∀ i (hi : i < ys.length) s, I i s → ∃ v s', blk [ys[i], .int i] s = (.ok v, s') ∧ I (i + 1) s')
    (hbound : ys.length < bound) (h0 : I 0 st) :
    ∃ s', blockSendO mode blk bound (.ref "Array" b) "each_with_index" [] st = (.ok (.ref "Array" b), s') ∧
      I ys.length s' := by
  obtain ⟨ws, s', h, hI⟩ := blockLoop_idx_arr_inv I hh hstep bound 0 st (by omega) (by omega) h0
  exact ⟨s', by simp [blockSendO, eachIdxO, h], hI⟩

/-- 配列の `each_with_index` の繰り返しで、`j` 回目にブロックが失敗する形。`j` 回目より前は不変条件を保って成功する。 -/
theorem blockLoop_idx_arr_stop {blk : List Value → St → Outcome Value} {b : Nat} {ys : List Value}
    (I : Nat → St → Prop) (hh : ∀ i s, I i s → arrGet s.heap b = some ys) {j : Nat} (hj : j < ys.length)
    (hstep : ∀ i (hi : i < j) s, I i s → ∃ v s', blk [ys[i]'(Nat.lt_trans hi hj), .int i] s = (.ok v, s') ∧ I (i + 1) s')
    (R : Error → St → Prop)
    (hstop : ∀ s, I j s → ∃ e s', blk [ys[j], .int j] s = (.error e, s') ∧ R e s') :
    ∀ n i s, j - i < n → i ≤ j → I i s →
      ∃ e s', blockLoop (postBlk blk (idxPairPre (arrNext b)) valPost) (idxNext (arrNext b)) i n s = (.error e, s') ∧
        R e s' := by
  intro n
  induction n with
  | zero => intro i s h; omega
  | succ n ih =>
    intro i s hn hi hI
    have hb := hh i s hI
    by_cases hlt : i < j
    · have hil : i < ys.length := by omega
      obtain ⟨v, s1, h1, hI1⟩ := hstep i hlt s hI
      obtain ⟨e, s2, h2, hR⟩ := ih (i + 1) s1 (by omega) (by omega) hI1
      have h1' : blk [ys[i], .int i] s = (.ok v, s1) := h1
      exact ⟨e, s2, by simp [blockLoop, idxNext, idxPairPre, postBlk, arrNext, hb, List.getElem?_eq_getElem hil, h1', h2], hR⟩
    · obtain rfl : i = j := by omega
      obtain ⟨e, s', h, hR⟩ := hstop s hI
      exact ⟨e, s', by simp [blockLoop, idxNext, idxPairPre, postBlk, arrNext, hb, List.getElem?_eq_getElem hj, h], hR⟩

/-- `ary.each_with_index { ... }` のブロックが `j` 回目に（`break` 以外の失敗、たとえば `return` で）止まるなら、
`each_with_index` も同じ失敗で止まる。 -/
theorem each_with_index_arr_stop {blk : List Value → St → Outcome Value} {b : Nat} {ys : List Value} {bound : Nat}
    {st : St} (I : Nat → St → Prop) (hh : ∀ i s, I i s → arrGet s.heap b = some ys) {j : Nat} (hj : j < ys.length)
    (hstep : ∀ i (hi : i < j) s, I i s → ∃ v s', blk [ys[i]'(Nat.lt_trans hi hj), .int i] s = (.ok v, s') ∧ I (i + 1) s')
    (R : Error → St → Prop)
    (hstop : ∀ s, I j s → ∃ e s', blk [ys[j], .int j] s = (.error e, s') ∧ (∀ v, e ≠ .brk v) ∧ R e s')
    (hbound : ys.length < bound) (h0 : I 0 st) :
    ∃ e s', blockSendO mode blk bound (.ref "Array" b) "each_with_index" [] st = (.error e, s') ∧ R e s' := by
  obtain ⟨e, s', h, hb, hR⟩ := blockLoop_idx_arr_stop I hh hj hstep (fun e s => (∀ v, e ≠ .brk v) ∧ R e s) hstop
    bound 0 st (by omega) (by omega) h0
  refine ⟨e, s', ?_, hR⟩
  simp only [blockSendO, eachIdxO, h]
  cases e with
  | brk v => exact absurd rfl (hb v)
  | _ => rfl

end Loop

/-! ## 添字つきの和 -/

/-- `Σ_{i < xs.length} g (k + i) xs[i]`（`k` から数えた添字）。 -/
def idxSumFrom (g : Nat → Int → Int) : Nat → List Int → Int
  | _, [] => 0
  | k, x :: xs => g k x + idxSumFrom g (k + 1) xs

/-- 0 から数えた添字つきの和 `Σ g i xs[i]`。 -/
def idxSum (g : Nat → Int → Int) (xs : List Int) : Int := idxSumFrom g 0 xs

theorem idxSumFrom_append (g : Nat → Int → Int) : ∀ (k : Nat) (xs : List Int) (y : Int),
    idxSumFrom g k (xs ++ [y]) = idxSumFrom g k xs + g (k + xs.length) y
  | k, [], y => by simp [idxSumFrom]
  | k, x :: xs, y => by
    simp only [List.cons_append, idxSumFrom, idxSumFrom_append g (k + 1) xs y, List.length_cons]
    rw [show k + 1 + xs.length = k + (xs.length + 1) by omega]
    omega

/-- 添字つきの和を1つ伸ばす。 -/
theorem idxSum_take_succ (g : Nat → Int → Int) (xs : List Int) {i : Nat} (hi : i < xs.length) :
    idxSum g (xs.take (i + 1)) = idxSum g (xs.take i) + g i xs[i] := by
  simp only [idxSum]
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, idxSumFrom_append]
  have : (xs.take i).length = i := by simp; omega
  rw [this, Nat.zero_add]

end SpinelSem
