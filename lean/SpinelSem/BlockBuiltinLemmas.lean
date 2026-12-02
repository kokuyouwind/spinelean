import SpinelSem.RangeLemmas
import SpinelSem.BuiltinLemmas

/-!
# 段階35: ブロックつきの組み込みメソッド upto・downto・each_char・each_slice の仕様の証明の補題

docs/decisions/2026-12-02-block-builtins.md。

- `n.upto(m) { |i| ... }`: `(n..m).each` と同じ繰り返し（`rangeNext n m false`）で、受け手 `n` を返す（`upto_inv`）
- `n.downto(m) { |i| ... }`: i 回目にブロックへ `n - i` を渡し、`downLen n m` 回で終わる（`downto_inv`）
- `s.each_char { |c| ... }`: i 回目にブロックへ i 文字目（1文字の String）を渡し、受け手を返す（`each_char_inv`）
- `ary.each_slice(k) { |sl| ... }`: ブロックが配列を書き換えないとき、i 回目にブロックへ `i * k` 番目から k 個の新しい配列を渡す
  （`each_slice_inv`。新しい配列はヒープの末尾に置かれる）

どれも `blockLoop` の不変条件の形で、`(a..b).each` の `each_range_inv` と同じ使い方をする。
-/

namespace SpinelSem

section Dispatch
variable {c : Ctx} {st : St}

/-- String へのブロックつきの呼び出しは、組み込みのメソッド（`each_char`）。 -/
theorem sendBlock_str (call : Callee) (s : String) (f : String) (vs : List Value) (blk : Block) :
    sendBlock call (.str s) f vs blk c st = blockSendO c.mode (fun ws s' => blk.run ws c s') c.fuel (.str s) f vs st := rfl

end Dispatch

variable {mode : IntMode}

/-! ## upto -/

/-- `n.upto(m) { ... }`: 各回のブロックが `n + i` を受け取って成功し、`I (i + 1)` を保つなら、`I (rangeLen n m false)` で終わり、
受け手 `n` を返す（回数 `rangeLen n m false` が上限より少ないこと）。 -/
theorem upto_inv {blk : List Value → St → Outcome Value} {n m : Int} {bound : Nat} {st : St}
    (I : Nat → St → Prop)
    (hstep : ∀ i, i < rangeLen n m false → ∀ s, I i s → ∃ v s', blk [.int (n + i)] s = (.ok v, s') ∧ I (i + 1) s')
    (hbound : rangeLen n m false < bound) (h0 : I 0 st) :
    ∃ s', blockSendO mode blk bound (.int n) "upto" [.int m] st = (.ok (.int n), s') ∧ I (rangeLen n m false) s' := by
  obtain ⟨ws, s', h, hI⟩ := blockLoop_range_inv I hstep bound 0 st (by omega) (by omega) h0
  exact ⟨s', by simp [blockSendO, h], hI⟩

/-! ## downto -/

/-- `n.downto(m)` の回数。 -/
def downLen (n m : Int) : Nat := (n - m + 1).toNat

theorem downNext_lt {n m : Int} {i : Nat} (h : i < downLen n m) (s : St) : downNext n m i s = some (.int (n - i)) := by
  unfold downLen at h
  unfold downNext
  simp only [ite_eq_left_iff]
  omega

theorem downNext_ge {n m : Int} {i : Nat} (h : downLen n m ≤ i) (s : St) : downNext n m i s = none := by
  unfold downLen at h
  unfold downNext
  simp only [ite_eq_right_iff]
  omega

/-- `downto` の繰り返しの不変条件（`blockLoop_range_inv` と同じ形で、i 回目は `n - i`）。 -/
theorem blockLoop_down_inv {blk : List Value → St → Outcome Value} {n m : Int}
    (I : Nat → St → Prop)
    (hstep : ∀ i, i < downLen n m → ∀ s, I i s → ∃ v s', blk [.int (n - i)] s = (.ok v, s') ∧ I (i + 1) s') :
    ∀ k i s, downLen n m - i < k → i ≤ downLen n m → I i s →
      ∃ ws s', blockLoop blk (downNext n m) i k s = (.ok ws, s') ∧ I (downLen n m) s' := by
  intro k
  induction k with
  | zero => intro i s h; omega
  | succ k ih =>
    intro i s hk hi hI
    by_cases hlt : i < downLen n m
    · obtain ⟨v, s1, h1, hI1⟩ := hstep i hlt s hI
      obtain ⟨ws, s2, h2, hI2⟩ := ih (i + 1) s1 (by omega) (by omega) hI1
      refine ⟨v :: ws, s2, ?_, hI2⟩
      simp [blockLoop, downNext_lt hlt, h1, h2]
    · have hi' : i = downLen n m := by omega
      subst hi'
      exact ⟨[], s, by simp [blockLoop, downNext_ge (Nat.le_refl _)], hI⟩

/-- `n.downto(m) { ... }`: 上の不変条件で、受け手 `n` を返す。 -/
theorem downto_inv {blk : List Value → St → Outcome Value} {n m : Int} {bound : Nat} {st : St}
    (I : Nat → St → Prop)
    (hstep : ∀ i, i < downLen n m → ∀ s, I i s → ∃ v s', blk [.int (n - i)] s = (.ok v, s') ∧ I (i + 1) s')
    (hbound : downLen n m < bound) (h0 : I 0 st) :
    ∃ s', blockSendO mode blk bound (.int n) "downto" [.int m] st = (.ok (.int n), s') ∧ I (downLen n m) s' := by
  obtain ⟨ws, s', h, hI⟩ := blockLoop_down_inv I hstep bound 0 st (by omega) (by omega) h0
  exact ⟨s', by simp [blockSendO, h], hI⟩

/-! ## each_char -/

theorem charNext_lt {s : String} {i : Nat} (h : i < (strChars s).length) (st : St) :
    charNext s i st = some (.str ((strChars s)[i]'h)) := by
  simp [charNext, List.getElem?_eq_getElem h]

theorem charNext_ge {s : String} {i : Nat} (h : (strChars s).length ≤ i) (st : St) : charNext s i st = none := by
  simp [charNext, List.getElem?_eq_none h]

/-- `each_char` の繰り返しの不変条件（i 回目は i 文字目）。 -/
theorem blockLoop_char_inv {blk : List Value → St → Outcome Value} {s : String}
    (I : Nat → St → Prop)
    (hstep : ∀ i (h : i < (strChars s).length) st, I i st →
      ∃ v st', blk [.str ((strChars s)[i]'h)] st = (.ok v, st') ∧ I (i + 1) st') :
    ∀ k i st, (strChars s).length - i < k → i ≤ (strChars s).length → I i st →
      ∃ ws st', blockLoop blk (charNext s) i k st = (.ok ws, st') ∧ I (strChars s).length st' := by
  intro k
  induction k with
  | zero => intro i st h; omega
  | succ k ih =>
    intro i st hk hi hI
    by_cases hlt : i < (strChars s).length
    · obtain ⟨v, s1, h1, hI1⟩ := hstep i hlt st hI
      obtain ⟨ws, s2, h2, hI2⟩ := ih (i + 1) s1 (by omega) (by omega) hI1
      refine ⟨v :: ws, s2, ?_, hI2⟩
      simp [blockLoop, charNext_lt hlt, h1, h2]
    · have hi' : i = (strChars s).length := by omega
      subst hi'
      exact ⟨[], st, by simp [blockLoop, charNext_ge (Nat.le_refl _)], hI⟩

/-- `s.each_char { |c| ... }`: 上の不変条件で、受け手 `s` を返す。 -/
theorem each_char_inv {blk : List Value → St → Outcome Value} {s : String} {bound : Nat} {st : St}
    (I : Nat → St → Prop)
    (hstep : ∀ i (h : i < (strChars s).length) st, I i st →
      ∃ v st', blk [.str ((strChars s)[i]'h)] st = (.ok v, st') ∧ I (i + 1) st')
    (hbound : (strChars s).length < bound) (h0 : I 0 st) :
    ∃ st', blockSendO mode blk bound (.str s) "each_char" [] st = (.ok (.str s), st') ∧ I (strChars s).length st' := by
  obtain ⟨ws, s', h, hI⟩ := blockLoop_char_inv I hstep bound 0 st (by omega) (by omega) h0
  exact ⟨s', by simp [blockSendO, h], hI⟩

/-! ## each_slice -/

/-- `xs.each_slice(k)` の回数（k 個ずつに分けた数。最後は k 個より少なくてよい）。 -/
def sliceLen (n k : Nat) : Nat := (n + k - 1) / k

/-- `xs.each_slice(k)` の i 回目に渡す要素。 -/
def sliceAt (xs : List Value) (k i : Nat) : List Value := (xs.drop (i * k)).take k

theorem lt_sliceLen_iff {n k i : Nat} (hk : 0 < k) : i < sliceLen n k ↔ i * k < n := by
  unfold sliceLen
  rw [Nat.lt_div_iff_mul_lt hk]
  constructor <;> intro h <;> omega

/-- `each_slice` の繰り返しの不変条件。配列 `a` の中身はいつも `xs`（ブロックが書き換えない）とし、i 回目のブロックは
ヒープの末尾に置いた新しい配列 `sliceAt xs k i` を受け取る。 -/
theorem blockLoop_slice_inv {blk : List Value → St → Outcome Value} {a k : Nat} {xs : List Value} (hk : 0 < k)
    (I : Nat → St → Prop) (harr : ∀ i s, I i s → arrGet s.heap a = some xs)
    (hstep : ∀ i, i < sliceLen xs.length k → ∀ s, I i s →
      ∃ v s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr (sliceAt xs k i)] } = (.ok v, s') ∧
        I (i + 1) s') :
    ∀ n i s, sliceLen xs.length k - i < n → i ≤ sliceLen xs.length k → I i s →
      ∃ ws s', blockLoop (sliceBlk blk a k) (sliceNext a k) i n s = (.ok ws, s') ∧ I (sliceLen xs.length k) s' := by
  intro n
  induction n with
  | zero => intro i s h; omega
  | succ n ih =>
    intro i s hn hi hI
    have ha := harr i s hI
    by_cases hlt : i < sliceLen xs.length k
    · obtain ⟨v, s1, h1, hI1⟩ := hstep i hlt s hI
      obtain ⟨ws, s2, h2, hI2⟩ := ih (i + 1) s1 (by omega) (by omega) hI1
      refine ⟨v :: ws, s2, ?_, hI2⟩
      have hnx : sliceNext a k i s = some (.int i) := by
        simp [sliceNext, ha, (lt_sliceLen_iff hk).1 hlt]
      have hb : sliceBlk blk a k [.int (i : Int)] s = (.ok v, s1) := by
        simp only [sliceBlk, ha, Int.toNat_natCast, allocO, bindO_ok]
        exact h1
      simp [blockLoop, hnx, hb, h2]
    · have hi' : i = sliceLen xs.length k := by omega
      subst hi'
      have hnx : sliceNext a k (sliceLen xs.length k) s = none := by
        have : ¬ sliceLen xs.length k * k < xs.length := fun h => by
          have := (lt_sliceLen_iff hk).2 h
          omega
        simp [sliceNext, ha, this]
      exact ⟨[], s, by simp [blockLoop, hnx], hI⟩

/-- `ary.each_slice(k) { |sl| ... }`（k は正）: 上の不変条件で、受け手を返す。 -/
theorem each_slice_inv {blk : List Value → St → Outcome Value} {a : Nat} {k : Nat} {xs : List Value} {bound : Nat}
    {st : St} (hk : 0 < k)
    (I : Nat → St → Prop) (harr : ∀ i s, I i s → arrGet s.heap a = some xs)
    (hstep : ∀ i, i < sliceLen xs.length k → ∀ s, I i s →
      ∃ v s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr (sliceAt xs k i)] } = (.ok v, s') ∧
        I (i + 1) s')
    (hbound : sliceLen xs.length k < bound) (h0 : I 0 st) :
    ∃ s', blockSendO mode blk bound (.ref "Array" a) "each_slice" [.int k] st = (.ok (.ref "Array" a), s') ∧
      I (sliceLen xs.length k) s' := by
  obtain ⟨ws, s', h, hI⟩ := blockLoop_slice_inv hk I harr hstep bound 0 st (by omega) (by omega) h0
  exact ⟨s', by simp [blockSendO, eachSliceO, Int.toNat_natCast, h]; omega, hI⟩

/-- `each_slice` の大きさが正でなければ ArgumentError。 -/
theorem each_slice_nonpos {blk : List Value → St → Outcome Value} {a : Nat} {k : Int} {bound : Nat} {st : St}
    (hk : k ≤ 0) :
    blockSendO mode blk bound (.ref "Array" a) "each_slice" [.int k] st =
      (.error (.exc "ArgumentError" "invalid slice size"), st) := by
  simp [blockSendO, eachSliceO, hk]

/-- 先頭から n 回ぶんの部分をつなぐと、先頭の `n * k` 個。 -/
theorem sliceAt_flatten_take (xs : List Value) (k : Nat) :
    ∀ n, ((List.range n).map (sliceAt xs k)).flatten = xs.take (n * k)
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.flatten_append, sliceAt_flatten_take xs k n]
    simp [sliceAt, Nat.succ_mul, List.take_add]

theorem le_sliceLen_mul (n : Nat) {k : Nat} (hk : 0 < k) : n ≤ sliceLen n k * k := by
  unfold sliceLen
  have h1 := Nat.div_add_mod (n + k - 1) k
  have h2 := Nat.mod_lt (n + k - 1) hk
  rw [Nat.mul_comm] at h1
  generalize (n + k - 1) / k * k = t at h1 ⊢
  omega

/-- 分けた部分をつなぐと元に戻る。 -/
theorem sliceAt_join {xs : List Value} {k : Nat} (hk : 0 < k) :
    ((List.range (sliceLen xs.length k)).map (sliceAt xs k)).flatten = xs := by
  rw [sliceAt_flatten_take]
  exact List.take_of_length_le (le_sliceLen_mul _ hk)

/-- 最後の回のほかは、ちょうど k 個。 -/
theorem sliceAt_length {xs : List Value} {k i : Nat} (h : (i + 1) * k ≤ xs.length) : (sliceAt xs k i).length = k := by
  simp [sliceAt, Nat.succ_mul] at h ⊢
  omega

end SpinelSem
