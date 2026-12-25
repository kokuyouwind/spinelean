import SpinelSem.RangeLemmas

/-!
# ブロックつきの組み込みメソッド upto・downto・each_char・each_slice の仕様の証明の補題

docs/decisions/2026-12-02-block-builtins.md。

- `n.upto(m) { |i| ... }`: `(n..m).each` と同じ繰り返し（`rangeNext n m false`）で、受け手 `n` を返す（`upto_inv`）
- `n.downto(m) { |i| ... }`: i 回目にブロックへ `n - i` を渡し、`downLen n m` 回で終わる（`downto_inv`）
- `s.each_char { |c| ... }`: i 回目にブロックへ i 文字目（1文字の String）を渡し、受け手を返す（`each_char_inv`）
- `ary.each_slice(k) { |sl| ... }`: ブロックが配列を書き換えないとき、i 回目にブロックへ `i * k` 番目から k 個の新しい配列を渡す
  （`each_slice_inv`。新しい配列はヒープの末尾に置かれる）。区切りの大きさは呼んだ時点の長さで抑え（`sliceCap`）、満ちていない
  最後の区切りのあとは終わる（`sliceBlk`）が、配列を書き換えなければ区切りは変わらない（`sliceCap_spec`・`sliceLoop_stops`）

どれも `blockLoop` の不変条件の形で、`(a..b).each` の `each_range_inv` と同じ使い方をする。
-/

namespace SpinelSem

section Dispatch
variable {c : Ctx} {st : St}

/-- String へのブロックつきの呼び出しは、組み込みのメソッド（`each_char`）。 -/
theorem sendBlock_str (call : Callee) (s : String) (f : String) (vs : List Value) (blk : Block) :
    sendBlock call (.str s) f vs blk c st = blockSendO c.mode (fun ws s' => blk.run ws c s') c.fuel (.str s) f vs st := by
  simp only [sendBlock, pairBlockName_str]; rfl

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

/-- **`each_slice` の繰り返し（途中で止まりうる形）**。配列 `a` の中身はいつも `xs`（ブロックが書き換えない）とし、i 回目の
ブロックはヒープの末尾に置いた新しい配列 `sliceAt xs k i` を受け取って、不変条件を `I (i + 1)` に進めるか、失敗 `e` で
`Q e` を満たして終わる。満ちていない最後の区切りのあとは `break` と同じ形で終わる（`sliceBlk`）ので、結果は `catchBrkO` を
通した形で言う: 回し切れば `recv` を返し、失敗 `e` で終われば `catchBrkO` に `e` を渡したのと同じ。 -/
theorem sliceLoop_stops {blk : List Value → St → Outcome Value} {recv : Value} {a k : Nat} {xs : List Value}
    (hk : 0 < k) (I : Nat → St → Prop) (Q : Error → St → Prop) (harr : ∀ i s, I i s → arrGet s.heap a = some xs)
    (hstep : ∀ i, i < sliceLen xs.length k → ∀ s, I i s →
      (∃ v s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr (sliceAt xs k i)] } = (.ok v, s') ∧
        I (i + 1) s') ∨
      (∃ e s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr (sliceAt xs k i)] } = (.error e, s') ∧
        Q e s')) :
    ∀ n i s, sliceLen xs.length k - i < n → i ≤ sliceLen xs.length k → I i s →
      (∃ s', catchBrkO (blockLoop (sliceBlk blk recv a k) (sliceNext a k) i n s) (fun _ st' => (.ok recv, st')) =
        (.ok recv, s') ∧ I (sliceLen xs.length k) s') ∨
      (∃ e s', catchBrkO (blockLoop (sliceBlk blk recv a k) (sliceNext a k) i n s) (fun _ st' => (.ok recv, st')) =
        catchBrkO ((.error e, s') : Outcome (List Value)) (fun _ st' => (.ok recv, st')) ∧ Q e s') := by
  intro n
  induction n with
  | zero => intro i s h; omega
  | succ n ih =>
    intro i s hn hi hI
    have ha := harr i s hI
    by_cases hlt : i < sliceLen xs.length k
    · have hnx : sliceNext a k i s = some (.int i) := by
        simp [sliceNext, ha, (lt_sliceLen_iff hk).1 hlt]
      have hsl : ((xs.drop (i * k)).take k).length = min k (xs.length - i * k) := by simp
      by_cases hfull : xs.length - i * k < k
      · -- 満ちていない最後の区切り: ブロックが成功したら `break` と同じ形で終わる
        have hlast : i + 1 = sliceLen xs.length k := by
          have : ¬ (i + 1 < sliceLen xs.length k) := fun h => by
            have := (lt_sliceLen_iff hk).1 h
            rw [Nat.succ_mul] at this
            omega
          omega
        have hpart : ((xs.drop (i * k)).take k).length < k := by rw [hsl]; omega
        rcases hstep i hlt s hI with ⟨v, s1, h1, hI1⟩ | ⟨e, s1, h1, hQ⟩
        · have hb : sliceBlk blk recv a k [.int (i : Int)] s = (.error (.brk recv), s1) := by
            simp only [sliceBlk, arrGetF, ha, Int.toNat_natCast, allocO, bindO_ok, hpart, ite_true]
            simp only [sliceAt] at h1
            simp [h1]
          exact .inl ⟨s1, by simp [blockLoop, hnx, hb], hlast ▸ hI1⟩
        · have hb : sliceBlk blk recv a k [.int (i : Int)] s = (.error e, s1) := by
            simp only [sliceBlk, arrGetF, ha, Int.toNat_natCast, allocO, bindO_ok, hpart, ite_true]
            simp only [sliceAt] at h1
            simp [h1]
          exact .inr ⟨e, s1, by simp [blockLoop, hnx, hb], hQ⟩
      · have hpart : ¬ ((xs.drop (i * k)).take k).length < k := by rw [hsl]; omega
        rcases hstep i hlt s hI with ⟨v, s1, h1, hI1⟩ | ⟨e, s1, h1, hQ⟩
        · have hb : sliceBlk blk recv a k [.int (i : Int)] s = (.ok v, s1) := by
            simp only [sliceBlk, arrGetF, ha, Int.toNat_natCast, allocO, bindO_ok, hpart, ite_false]
            exact h1
          rcases ih (i + 1) s1 (by omega) (by omega) hI1 with ⟨s2, h2, hI2⟩ | ⟨e, s2, h2, hQ⟩
          · refine .inl ⟨s2, ?_, hI2⟩
            rw [← h2]
            simp only [blockLoop, hnx, hb, bindO_ok]
            cases blockLoop (sliceBlk blk recv a k) (sliceNext a k) (i + 1) n s1 with
            | mk r s3 => cases r <;> rfl
          · refine .inr ⟨e, s2, ?_, hQ⟩
            rw [← h2]
            simp only [blockLoop, hnx, hb, bindO_ok]
            cases blockLoop (sliceBlk blk recv a k) (sliceNext a k) (i + 1) n s1 with
            | mk r s3 => cases r <;> rfl
        · have hb : sliceBlk blk recv a k [.int (i : Int)] s = (.error e, s1) := by
            simp only [sliceBlk, arrGetF, ha, Int.toNat_natCast, allocO, bindO_ok, hpart, ite_false]
            exact h1
          exact .inr ⟨e, s1, by simp [blockLoop, hnx, hb], hQ⟩
    · have hi' : i = sliceLen xs.length k := by omega
      subst hi'
      have hnx : sliceNext a k (sliceLen xs.length k) s = none := by
        have : ¬ sliceLen xs.length k * k < xs.length := fun h => by
          have := (lt_sliceLen_iff hk).2 h
          omega
        simp [sliceNext, ha, this]
      exact .inl ⟨s, by simp [blockLoop, hnx], hI⟩

/-- **区切りの大きさを呼んだ時点の長さで抑えても変わらない**（`sliceCap`）: 配列 `a` の中身が `xs` なら、抑えた大きさも正で、
区切りの数と各区切りの中身は抑える前と同じ（抑えるのは区切りが1つになるときだけで、そのときの区切りは `xs` 全体）。 -/
theorem sliceCap_spec {a k : Nat} {xs : List Value} {st : St} (hk : 0 < k) (ha : arrGet st.heap a = some xs) :
    0 < sliceCap a k st ∧ sliceLen xs.length (sliceCap a k st) = sliceLen xs.length k ∧
      ∀ i, i < sliceLen xs.length k → sliceAt xs (sliceCap a k st) i = sliceAt xs k i := by
  unfold sliceCap
  simp only [arrGetF, ha]
  split
  · rename_i h
    obtain ⟨h1, h2⟩ := h
    have hl1 : sliceLen xs.length xs.length = 1 := by
      unfold sliceLen
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    have hl2 : sliceLen xs.length k = 1 := by
      unfold sliceLen
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    refine ⟨h2, by rw [hl1, hl2], ?_⟩
    intro i hi
    have : i = 0 := by omega
    subst this
    simp [sliceAt, List.take_of_length_le, Nat.le_of_lt h1]
  · exact ⟨hk, rfl, fun _ _ => rfl⟩

/-- **途中で止まりうる組み込みの `ary.each_slice(k) { ... }`**（`k` は正）の、`blockSendO` を開く前の形: 区切りの大きさを
`sliceCap` で抑えたうえで `sliceLoop_stops` を当てる。 -/
theorem eachSliceO_stops {blk : List Value → St → Outcome Value} {recv : Value} {a k : Nat} {xs : List Value}
    {bound : Nat} {st : St} (hk : 0 < k) (I : Nat → St → Prop) (Q : Error → St → Prop)
    (harr : ∀ i s, I i s → arrGet s.heap a = some xs)
    (hstep : ∀ i, i < sliceLen xs.length k → ∀ s, I i s →
      (∃ v s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr (sliceAt xs k i)] } = (.ok v, s') ∧
        I (i + 1) s') ∨
      (∃ e s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr (sliceAt xs k i)] } = (.error e, s') ∧
        Q e s'))
    (hbound : sliceLen xs.length k < bound) (h0 : I 0 st) (hkl : (k : Int) ≤ 9223372036854775807 := by omega) :
    (∃ s', eachSliceO blk bound recv a k st = (.ok recv, s') ∧ I (sliceLen xs.length k) s') ∨
    (∃ e s', eachSliceO blk bound recv a k st =
      catchBrkO ((.error e, s') : Outcome (List Value)) (fun _ st' => (.ok recv, st')) ∧ Q e s') := by
  obtain ⟨hk', hlen, hat⟩ := sliceCap_spec (st := st) hk (harr 0 st h0)
  have hstep' : ∀ i, i < sliceLen xs.length (sliceCap a k st) → ∀ s, I i s →
      (∃ v s', blk [.ref "Array" s.heap.length]
          { s with heap := s.heap ++ [.arr (sliceAt xs (sliceCap a k st) i)] } = (.ok v, s') ∧ I (i + 1) s') ∨
      (∃ e s', blk [.ref "Array" s.heap.length]
          { s with heap := s.heap ++ [.arr (sliceAt xs (sliceCap a k st) i)] } = (.error e, s') ∧ Q e s') := by
    intro i hi s hs
    rw [hlen] at hi
    rw [hat i hi]
    exact hstep i hi s hs
  have hkz : ¬ ((k : Int) ≤ 0) := by omega
  have hkl' : ¬ ((k : Int) > 9223372036854775807) := by omega
  have hunf : eachSliceO blk bound recv a k st = catchBrkO (blockLoop (sliceBlk blk recv a (sliceCap a k st))
      (sliceNext a (sliceCap a k st)) 0 bound st) (fun _ st' => (.ok recv, st')) := by
    simp only [eachSliceO, hkz, hkl', ite_false, Int.toNat_natCast]
  rw [hunf]
  rcases sliceLoop_stops (recv := recv) hk' I Q harr hstep' bound 0 st (by omega) (by omega) h0 with
    ⟨s', h, hI⟩ | ⟨e, s', h, hQ⟩
  · exact .inl ⟨s', h, hlen ▸ hI⟩
  · exact .inr ⟨e, s', h, hQ⟩

/-- `ary.each_slice(k) { |sl| ... }`（k は正）: ブロックが配列を書き換えないとき、i 回目にブロックへ `sliceAt xs k i` の新しい
配列を渡す不変条件で、受け手を返す。 -/
theorem each_slice_inv {blk : List Value → St → Outcome Value} {a : Nat} {k : Nat} {xs : List Value} {bound : Nat}
    {st : St} (hk : 0 < k)
    (I : Nat → St → Prop) (harr : ∀ i s, I i s → arrGet s.heap a = some xs)
    (hstep : ∀ i, i < sliceLen xs.length k → ∀ s, I i s →
      ∃ v s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr (sliceAt xs k i)] } = (.ok v, s') ∧
        I (i + 1) s')
    (hbound : sliceLen xs.length k < bound) (h0 : I 0 st) (hkl : (k : Int) ≤ 9223372036854775807 := by omega) :
    ∃ s', blockSendO mode blk bound (.ref "Array" a) "each_slice" [.int k] st = (.ok (.ref "Array" a), s') ∧
      I (sliceLen xs.length k) s' := by
  rcases eachSliceO_stops (recv := .ref "Array" a) (Q := fun _ _ => False) hk I harr
      (fun i hi s hs => .inl (hstep i hi s hs)) hbound h0 with ⟨s', h, hI⟩ | ⟨_, _, _, hQ⟩
  · exact ⟨s', by simpa [blockSendO] using h, hI⟩
  · exact hQ.elim

/-- `each_slice` の大きさが正でなければ（`long` に収まるとき） ArgumentError。 -/
theorem each_slice_nonpos {blk : List Value → St → Outcome Value} {a : Nat} {k : Int} {bound : Nat} {st : St}
    (hk : k ≤ 0) (hkl : -9223372036854775808 ≤ k := by omega) :
    blockSendO mode blk bound (.ref "Array" a) "each_slice" [.int k] st =
      (.error (.exc "ArgumentError" "invalid slice size"), st) := by
  simp [blockSendO, eachSliceO, hk, (inInt64_iff k).2 (by omega)]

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
