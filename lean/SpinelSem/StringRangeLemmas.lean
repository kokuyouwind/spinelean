import SpinelSem.FloatRangeLemmas

/-!
# String の Range の `each` と `String#upto`

docs/decisions/2026-12-06-string-range.md。String の Range の `each`（と `String#upto`）は、CRuby の `rb_str_upto_each` を写した
`StrWalk` の状態を進めて文字列を渡す（`strUptoO`・`walkLoop`）。

- `StrWalk.vals`: 状態から最後まで渡す文字列の並び（上限の回数までに終われば）
- `walkLoop_inv`・`strUptoO_inv`: 渡す文字列の並び `ss` の `j` 番目でブロックが不変条件を進めれば、`each` は受け手を返して
  `I ss.length` で終わる
- `chr_vals`: 1文字どうしの Range（`"a".."e"`）は、文字の番号を1つずつ進めた1文字の文字列を渡す（`charSpan`）
- `num_vals`: 数字だけの端の Range（`"08".."11"`）は、数を1つずつ進め、始まりの桁数に 0 で埋めた文字列を渡す
- `strWalkInit_chr`・`strWalkInit_num`: どちらの歩き方になるか（`rb_str_upto_each` の最初の場合分け）
-/

namespace SpinelSem

/-- 状態 `w` から（`n` 回までに）最後まで渡す文字列の並び。`n` 回で終わらないか、意味論の対象外の `succ` に出会えば none。 -/
def StrWalk.vals : StrWalk → Nat → Option (List String)
  | _, 0 => none
  | w, n + 1 =>
    match w.step with
    | .error _ => none
    | .ok none => some []
    | .ok (some (s, w')) => (w'.vals n).map (s :: ·)

/-- **String の Range の繰り返しの不変条件**: 状態 `w` が渡す文字列の並びを `ss` とする。`i + j` 回目の不変条件のもとで、
ブロックが `ss[j]` を受け取って成功し不変条件を進めれば、繰り返しは成功して `I (i + ss.length)` で終わる。 -/
theorem walkLoop_inv {blk : List Value → St → Outcome Value} (I : Nat → St → Prop) :
    ∀ (n : Nat) (w : StrWalk) (ss : List String) (i : Nat) (st : St), w.vals n = some ss →
      (∀ j (hj : j < ss.length) s, I (i + j) s → ∃ v s', blk [.str ss[j]] s = (.ok v, s') ∧ I (i + j + 1) s') →
      I i st → ∃ vs s', walkLoop blk w n st = (.ok vs, s') ∧ I (i + ss.length) s'
  | 0, _, _, _, _, h, _, _ => by simp [StrWalk.vals] at h
  | n + 1, w, ss, i, st, h, hstep, h0 => by
    simp only [StrWalk.vals] at h
    cases hw : w.step with
    | error e => simp [hw] at h
    | ok o =>
      cases o with
      | none =>
        simp only [hw, Option.some.injEq] at h
        subst h
        exact ⟨[], st, by simp [walkLoop, hw], by simpa using h0⟩
      | some p =>
        obtain ⟨s, w'⟩ := p
        simp only [hw, Option.map_eq_some_iff] at h
        obtain ⟨ss', hv, rfl⟩ := h
        obtain ⟨v, s1, hb, h1⟩ := hstep 0 (by simp) st (by simpa using h0)
        have hstep' : ∀ j (hj : j < ss'.length) s', I (i + 1 + j) s' →
            ∃ v s'', blk [.str ss'[j]] s' = (.ok v, s'') ∧ I (i + 1 + j + 1) s'' := by
          intro j hj s' hI
          have := hstep (j + 1) (by simp; omega) s' (by rw [show i + (j + 1) = i + 1 + j by omega]; exact hI)
          simpa [show i + (j + 1) + 1 = i + 1 + j + 1 by omega] using this
        obtain ⟨vs, s2, hl, h2⟩ := walkLoop_inv I n w' ss' (i + 1) s1 hv hstep' (by simpa using h1)
        refine ⟨v :: vs, s2, ?_, ?_⟩
        · simp only [List.getElem_cons_zero] at hb
          simp [walkLoop, hw, hb, hl, bindO_ok]
        · simpa [show i + (ss'.length + 1) = i + 1 + ss'.length by omega] using h2

/-- **String の Range の `each`・`String#upto` の不変条件**: 最初の状態が `w` で、渡す文字列の並びが `ss` なら、各回のブロックが
`ss[j]` を受け取って成功し不変条件を進めるとき、受け手を返して `I ss.length` で終わる。 -/
theorem strUptoO_inv {blk : List Value → St → Outcome Value} {bound : Nat} {recv : Value} {b : String} {e : Option String}
    {x : Bool} {st : St} {w : StrWalk} {ss : List String} (I : Nat → St → Prop)
    (hw : strWalkInit b e x = .ok w) (hv : w.vals bound = some ss)
    (hstep : ∀ j (hj : j < ss.length) s, I j s → ∃ v s', blk [.str ss[j]] s = (.ok v, s') ∧ I (j + 1) s')
    (h0 : I 0 st) : ∃ s', strUptoO blk bound recv b e x st = (.ok recv, s') ∧ I ss.length s' := by
  obtain ⟨vs, s', hl, hI⟩ := walkLoop_inv I bound w ss 0 st hv (by simpa using hstep) h0
  exact ⟨s', by simp [strUptoO, hw, hl, catchBrkO], by simpa using hI⟩

/-! ## 1文字どうしの Range -/

/-- 文字の番号 `c` から `c + k` までの1文字の文字列（`k + 1` 個）。 -/
def charSpan (c k : Nat) : List String := (List.range (k + 1)).map fun i => String.singleton (Char.ofNat (c + i))

theorem charSpan_succ (c k : Nat) : charSpan c (k + 1) = String.singleton (Char.ofNat c) :: charSpan (c + 1) k := by
  unfold charSpan
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp]
  congr 2
  omega

/-- **1文字どうしの Range が渡す文字列**: 端を含む `c..c+k` は、文字の番号を1つずつ進めた1文字の文字列 `charSpan c k` を渡す。 -/
theorem chr_vals : ∀ (k c n : Nat), k + 1 < n → (StrWalk.chr c (c + k) false).vals n = some (charSpan c k)
  | _, _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, c, n + 1, h => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [StrWalk.vals, StrWalk.step, charSpan]
  | k + 1, c, n + 1, h => by
    have ih := chr_vals k (c + 1) n (by omega)
    have hne : (c == c + (k + 1)) = false := by simp
    rw [show c + 1 + k = c + (k + 1) by omega] at ih
    simp [StrWalk.vals, StrWalk.step, hne, ih, charSpan_succ]

/-- `rb_str_upto_each` の最初の場合分け: 両端が ASCII の1文字なら、文字の番号で進める（終わりが始まりより前なら空）。
両端が ASCII でない1文字の Range は、CRuby が `succ` で進むので意味論の対象外（docs/decisions/2026-12-17-utf8-strings.md）。 -/
theorem strWalkInit_chr (a b : Char) (x : Bool) (ha : a.toNat < 128) (hb : b.toNat < 128) :
    strWalkInit (String.singleton a) (some (String.singleton b)) x =
      .ok (if b.toNat < a.toNat || (x && a == b) then .stop else .chr a.toNat b.toNat x) := by
  simp [strWalkInit, ha, hb]

/-! ## 数字だけの端の Range -/

/-- **数字だけの端の Range が渡す文字列**: `b` から `e` まで（端を含む）、数を1つずつ進めて `w` 桁に 0 で埋めた文字列を渡す
（`e < b` なら空）。 -/
theorem num_vals (w : Nat) (e : Int) : ∀ (k : Nat) (b : Int) (n : Nat), (e - b + 1).toNat = k → k < n →
    (StrWalk.num b (some e) w false).vals n = some ((List.range k).map fun i : Nat => padNum w (b + (i : Int)))
  | _, _, 0, _, h => absurd h (Nat.not_lt_zero _)
  | 0, b, n + 1, hk, _ => by
    have hlt : ¬ b ≤ e := by omega
    simp [StrWalk.vals, StrWalk.step, hlt]
  | k + 1, b, n + 1, hk, hn => by
    have hle : b ≤ e := by omega
    have ih := num_vals w e k (b + 1) n (by omega) (by omega)
    simp only [StrWalk.vals, StrWalk.step, hle, Bool.false_eq_true, false_and, not_false_eq_true, and_self, ite_true, ih,
      Option.map_some]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 2
    · simp
    · apply List.map_congr_left
      intro i _
      simp only [Function.comp]
      congr 1
      omega

/-- `rb_str_upto_each` の2つ目の場合分け: 両端が1文字でなく、どちらも数字だけなら、数で進める（始まりの桁数に 0 で埋める）。 -/
theorem strWalkInit_num (a b : String) (x : Bool) (ha : allDigits a.toList = true) (hb : allDigits b.toList = true)
    (h1 : ¬ (a.length = 1 ∧ b.length = 1)) :
    strWalkInit a (some b) x = .ok (.num (digitsVal a.toList) (some (digitsVal b.toList)) a.length x) := by
  have hn : ∀ c d, a.toList = [c] → b.toList = [d] → False := by
    intro c d hc hd
    apply h1
    constructor
    · rw [← String.length_toList, hc]; rfl
    · rw [← String.length_toList, hd]; rfl
  unfold strWalkInit
  dsimp only
  split
  · next c d hc hd => exact (hn c d hc hd).elim
  · simp [ha, hb, String.length_toList]

/-! ## 呼び出しの形 -/

/-- 両端が String なら String の Range ができる。 -/
theorem rangeM_str (x : Bool) (a b : String) : rangeM x (.str a) (.str b) c st = (.ok (.frange (.str a) (.str b) x), st) := rfl

/-- String の Range の `each` は `strUptoO` で回す。 -/
theorem blockSendO_srange_each (mode : IntMode) (blk : List Value → St → Outcome Value) (bound : Nat) (a b : String) (x : Bool)
    (st : St) : blockSendO mode blk bound (.frange (.str a) (.str b) x) "each" [] st =
      strUptoO blk bound (.frange (.str a) (.str b) x) a (some b) x st := rfl

end SpinelSem
