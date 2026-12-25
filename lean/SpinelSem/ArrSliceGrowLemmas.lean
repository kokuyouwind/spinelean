import SpinelSem.LogicLemmas

/-!
# ブロックが受け手の配列を伸ばす組み込みの `Array#each_slice`

docs/decisions/2026-12-10-array-slice-grow.md。CRuby の `each_slice` は `Enumerable#each_slice` で、区切りの大きさを呼んだ時点の
`size` で抑え（`limit_by_enum_size`）、`each` で要素を集めて満ちるたびにブロックを呼ぶ。`each` は毎回いまの長さを読み直すので、
満ちた区切りのブロックが足した要素も続けて回る。意味論はそれを `sliceCap`・`sliceNext`（毎回いまの配列を読む）で写す。

- `sliceLoop_grow`: どの回でもいまの配列が区切り1つぶん以上あり（満ちた区切り）、`N` 回目のあとは配列が `N` 個の区切りに
  収まっていれば、ブロックが配列を書き換えても `N` 回で終わって受け手を返す
- `eachSliceO_grow`: それを、区切りの大きさを `sliceCap` で抑えた `eachSliceO` に当てた形
- `sliceLoop_growL`・`eachSliceO_growL`: 満ちていない最後の区切りのブロックが配列を伸ばしてもそこで終わる形（上の2つはその系。
  docs/decisions/2026-12-10-array-slice-pad-last.md）
- `sliceCap_single`: 要素が1つの配列では、区切りの大きさはいつも 1
- `sliceLoop_outOfFuel`・`eachSliceO_outOfFuel`: 上限の回数まで、どの回でもいまの配列に満ちた区切りがあってブロックが成功すれば、
  繰り返しは終わらずに上限で尽きる（`.outOfFuel`）。どの上限でもそうなら、意味論でも終わらない
  （docs/decisions/2026-12-10-hash-cons-last-add.md）
-/

namespace SpinelSem

/-- **ブロックが受け手を書き換える `each_slice` の繰り返し**（満ちていない最後の区切りまで）: `i < N` 回目には、いまの配列 `zs` が
`i * k + k` 個以上あり、ブロックはその `i * k` 番目から k 個の新しい配列を受け取って不変条件を `I (i + 1)` に進める。`I N` では
配列が `N * k` 個以下で `P` が成り立つか、`N * k` 個より多く `N * k + k` 個より少なく、満ちていない最後の区切りを受け取った
ブロックが成功して `P` を成り立たせる。最後の区切りのブロックが配列を伸ばしても、そこで終わって受け手を返す。 -/
theorem sliceLoop_growL {blk : List Value → St → Outcome Value} {recv : Value} {a k : Nat} (hk : 0 < k) (N : Nat)
    (I : Nat → St → Prop) (P : St → Prop)
    (hstep : ∀ i, i < N → ∀ s, I i s → ∃ zs, arrGet s.heap a = some zs ∧ i * k + k ≤ zs.length ∧
      ∃ v s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr ((zs.drop (i * k)).take k)] } =
        (.ok v, s') ∧ I (i + 1) s')
    (hend : ∀ s, I N s → ∃ zs, arrGet s.heap a = some zs ∧ ((zs.length ≤ N * k ∧ P s) ∨
      (N * k < zs.length ∧ zs.length < N * k + k ∧
        ∃ v s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr ((zs.drop (N * k)).take k)] } =
          (.ok v, s') ∧ P s'))) :
    ∀ n i s, N - i < n → i ≤ N → I i s →
      ∃ s', catchBrkO (blockLoop (sliceBlk blk recv a k) (sliceNext a k) i n s) (fun _ st' => (.ok recv, st')) =
        (.ok recv, s') ∧ P s' := by
  intro n
  induction n with
  | zero => intro i s h; omega
  | succ n ih =>
    intro i s hn hi hI
    by_cases hlt : i < N
    · obtain ⟨zs, ha, hlen, v, s1, h1, hI1⟩ := hstep i hlt s hI
      have hnx : sliceNext a k i s = some (.int i) := by
        have : i * k < zs.length := by omega
        simp [sliceNext, ha, this]
      have hpart : ¬ ((zs.drop (i * k)).take k).length < k := by simp; omega
      have hb : sliceBlk blk recv a k [.int (i : Int)] s = (.ok v, s1) := by
        simp only [sliceBlk, arrGetF, ha, Int.toNat_natCast, allocO, bindO_ok, hpart, ite_false]
        exact h1
      obtain ⟨s2, h2, hI2⟩ := ih (i + 1) s1 (by omega) (by omega) hI1
      refine ⟨s2, ?_, hI2⟩
      rw [← h2]
      simp only [blockLoop, hnx, hb, bindO_ok]
      cases blockLoop (sliceBlk blk recv a k) (sliceNext a k) (i + 1) n s1 with
      | mk r s3 => cases r <;> rfl
    · have hi' : i = N := by omega
      subst hi'
      obtain ⟨zs, ha, ⟨hlen, hP⟩ | ⟨hlo, hhi, v, s1, h1, hP⟩⟩ := hend s hI
      · have hnx : sliceNext a k i s = none := by
          have : ¬ i * k < zs.length := by omega
          simp [sliceNext, ha, this]
        exact ⟨s, by simp [blockLoop, hnx], hP⟩
      · have hnx : sliceNext a k i s = some (.int i) := by
          simp [sliceNext, ha, hlo]
        have hpart : ((zs.drop (i * k)).take k).length < k := by simp; omega
        have hb : sliceBlk blk recv a k [.int (i : Int)] s = (.error (.brk recv), s1) := by
          simp only [sliceBlk, arrGetF, ha, Int.toNat_natCast, allocO, bindO_ok, hpart, ite_true]
          rw [h1]; rfl
        exact ⟨s1, by simp [blockLoop, hnx, hb], hP⟩

/-- **ブロックが受け手を書き換える `each_slice` の繰り返し**（満ちた区切りだけの形）: `sliceLoop_growL` の、`N` 回のあとに配列が
`N * k` 個以下の場合。 -/
theorem sliceLoop_grow {blk : List Value → St → Outcome Value} {recv : Value} {a k : Nat} (hk : 0 < k) (N : Nat)
    (I : Nat → St → Prop)
    (hstep : ∀ i, i < N → ∀ s, I i s → ∃ zs, arrGet s.heap a = some zs ∧ i * k + k ≤ zs.length ∧
      ∃ v s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr ((zs.drop (i * k)).take k)] } =
        (.ok v, s') ∧ I (i + 1) s')
    (hend : ∀ s, I N s → ∃ zs, arrGet s.heap a = some zs ∧ zs.length ≤ N * k) :
    ∀ n i s, N - i < n → i ≤ N → I i s →
      ∃ s', catchBrkO (blockLoop (sliceBlk blk recv a k) (sliceNext a k) i n s) (fun _ st' => (.ok recv, st')) =
        (.ok recv, s') ∧ I N s' :=
  sliceLoop_growL hk N I (I N) hstep (fun s hI => by
    obtain ⟨zs, ha, hlen⟩ := hend s hI
    exact ⟨zs, ha, .inl ⟨hlen, hI⟩⟩)

/-- **ブロックが受け手を書き換える組み込みの `ary.each_slice(k) { ... }`**（満ちていない最後の区切りまで）: 呼んだ時点の区切りの
大きさ `sliceCap a k st` が `k'` のとき、`sliceLoop_growL` の前提（大きさ `k'` で言ったもの）のもとで受け手を返し、`P` が成り立つ。 -/
theorem eachSliceO_growL {blk : List Value → St → Outcome Value} {recv : Value} {a k k' : Nat} {bound : Nat} {st : St}
    (hk : 0 < k) (hcap : sliceCap a k st = k') (hk' : 0 < k') (N : Nat) (I : Nat → St → Prop) (P : St → Prop)
    (hstep : ∀ i, i < N → ∀ s, I i s → ∃ zs, arrGet s.heap a = some zs ∧ i * k' + k' ≤ zs.length ∧
      ∃ v s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr ((zs.drop (i * k')).take k')] } =
        (.ok v, s') ∧ I (i + 1) s')
    (hend : ∀ s, I N s → ∃ zs, arrGet s.heap a = some zs ∧ ((zs.length ≤ N * k' ∧ P s) ∨
      (N * k' < zs.length ∧ zs.length < N * k' + k' ∧
        ∃ v s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr ((zs.drop (N * k')).take k')] } =
          (.ok v, s') ∧ P s')))
    (hbound : N < bound) (h0 : I 0 st) (hkl : (k : Int) ≤ 9223372036854775807 := by omega) :
    ∃ s', eachSliceO blk bound recv a k st = (.ok recv, s') ∧ P s' := by
  have hkz : ¬ ((k : Int) ≤ 0) := by omega
  have hkl' : ¬ ((k : Int) > 9223372036854775807) := by omega
  have hunf : eachSliceO blk bound recv a k st = catchBrkO (blockLoop (sliceBlk blk recv a k')
      (sliceNext a k') 0 bound st) (fun _ st' => (.ok recv, st')) := by
    simp only [eachSliceO, hkz, hkl', ite_false, Int.toNat_natCast, hcap]
  rw [hunf]
  exact sliceLoop_growL hk' N I P hstep hend bound 0 st (by omega) (by omega) h0

/-- **ブロックが受け手を書き換える組み込みの `ary.each_slice(k) { ... }`**: 呼んだ時点の区切りの大きさ `sliceCap a k st` が `k'`
のとき、`sliceLoop_grow` の前提（大きさ `k'` で言ったもの）のもとで、`N` 回で終わって受け手を返す。 -/
theorem eachSliceO_grow {blk : List Value → St → Outcome Value} {recv : Value} {a k k' : Nat} {bound : Nat} {st : St}
    (hk : 0 < k) (hcap : sliceCap a k st = k') (hk' : 0 < k') (N : Nat) (I : Nat → St → Prop)
    (hstep : ∀ i, i < N → ∀ s, I i s → ∃ zs, arrGet s.heap a = some zs ∧ i * k' + k' ≤ zs.length ∧
      ∃ v s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr ((zs.drop (i * k')).take k')] } =
        (.ok v, s') ∧ I (i + 1) s')
    (hend : ∀ s, I N s → ∃ zs, arrGet s.heap a = some zs ∧ zs.length ≤ N * k')
    (hbound : N < bound) (h0 : I 0 st) (hkl : (k : Int) ≤ 9223372036854775807 := by omega) :
    ∃ s', eachSliceO blk bound recv a k st = (.ok recv, s') ∧ I N s' :=
  eachSliceO_growL hk hcap hk' N I (I N) hstep (fun s hI => by
    obtain ⟨zs, ha, hlen⟩ := hend s hI
    exact ⟨zs, ha, .inl ⟨hlen, hI⟩⟩) hbound h0

/-- **要素が1つの配列の区切りの大きさ**: 呼んだ時点の配列が要素1つなら、`each_slice(k)`（`0 < k`）の区切りの大きさは 1。 -/
theorem sliceCap_single {a k : Nat} {x : Value} {st : St} (hk : 0 < k) (ha : arrGet st.heap a = some [x]) :
    sliceCap a k st = 1 := by
  unfold sliceCap
  simp only [arrGetF, ha, List.length_singleton]
  split
  · rfl
  · rename_i h
    omega

/-- **終わらない `each_slice` の繰り返し**: 上限 `B` より前のどの回 `i` でも、いまの配列 `zs` が `i * k + k` 個以上あり（満ちた区切り）、
ブロックがその区切りを受け取って成功し `I (i + 1)` に進めるなら、繰り返しは上限で尽きる（`.outOfFuel`）。 -/
theorem sliceLoop_outOfFuel {blk : List Value → St → Outcome Value} {recv : Value} {a k : Nat} (hk : 0 < k) (B : Nat)
    (I : Nat → St → Prop)
    (hstep : ∀ i, i < B → ∀ s, I i s → ∃ zs, arrGet s.heap a = some zs ∧ i * k + k ≤ zs.length ∧
      ∃ v s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr ((zs.drop (i * k)).take k)] } =
        (.ok v, s') ∧ I (i + 1) s') :
    ∀ n i s, i + n ≤ B → I i s →
      ∃ s', catchBrkO (blockLoop (sliceBlk blk recv a k) (sliceNext a k) i n s) (fun _ st' => (.ok recv, st')) =
        (.error .outOfFuel, s') := by
  intro n
  induction n with
  | zero => intro i s _ _; exact ⟨s, by simp [blockLoop, catchBrkO]⟩
  | succ n ih =>
    intro i s hn hI
    obtain ⟨zs, ha, hlen, v, s1, h1, hI1⟩ := hstep i (by omega) s hI
    have hnx : sliceNext a k i s = some (.int i) := by
      have : i * k < zs.length := by
        have : 0 < i * k + k := by omega
        omega
      simp [sliceNext, ha, this]
    have hpart : ¬ ((zs.drop (i * k)).take k).length < k := by simp; omega
    have hb : sliceBlk blk recv a k [.int (i : Int)] s = (.ok v, s1) := by
      simp only [sliceBlk, arrGetF, ha, Int.toNat_natCast, allocO, bindO_ok, hpart, ite_false]
      exact h1
    obtain ⟨s2, h2⟩ := ih (i + 1) s1 (by omega) hI1
    refine ⟨s2, ?_⟩
    rw [← h2]
    simp only [blockLoop, hnx, hb, bindO_ok]
    cases blockLoop (sliceBlk blk recv a k) (sliceNext a k) (i + 1) n s1 with
    | mk r s3 => cases r <;> rfl

/-- **終わらない組み込みの `ary.each_slice(k) { ... }`**: 呼んだ時点の区切りの大きさ `sliceCap a k st` が `k'` のとき、上限 `bound`
より前のどの回でも満ちた区切りがあってブロックが成功するなら（`sliceLoop_outOfFuel` の前提）、呼び出しは上限で尽きる。 -/
theorem eachSliceO_outOfFuel {blk : List Value → St → Outcome Value} {recv : Value} {a k k' : Nat} {bound : Nat} {st : St}
    (hk : 0 < k) (hcap : sliceCap a k st = k') (hk' : 0 < k') (I : Nat → St → Prop)
    (hstep : ∀ i, i < bound → ∀ s, I i s → ∃ zs, arrGet s.heap a = some zs ∧ i * k' + k' ≤ zs.length ∧
      ∃ v s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr ((zs.drop (i * k')).take k')] } =
        (.ok v, s') ∧ I (i + 1) s')
    (h0 : I 0 st) (hkl : (k : Int) ≤ 9223372036854775807 := by omega) :
    ∃ s', eachSliceO blk bound recv a k st = (.error .outOfFuel, s') := by
  have hkz : ¬ ((k : Int) ≤ 0) := by omega
  have hkl' : ¬ ((k : Int) > 9223372036854775807) := by omega
  have hunf : eachSliceO blk bound recv a k st = catchBrkO (blockLoop (sliceBlk blk recv a k')
      (sliceNext a k') 0 bound st) (fun _ st' => (.ok recv, st')) := by
    simp only [eachSliceO, hkz, hkl', ite_false, Int.toNat_natCast, hcap]
  rw [hunf]
  exact sliceLoop_outOfFuel hk' bound I hstep bound 0 st (by omega) h0

end SpinelSem
