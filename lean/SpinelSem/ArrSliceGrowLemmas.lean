import SpinelSem.BlockBuiltinLemmas

/-!
# ブロックが受け手の配列を伸ばす組み込みの `Array#each_slice`

docs/decisions/2026-12-10-array-slice-grow.md。CRuby の `each_slice` は `Enumerable#each_slice` で、区切りの大きさを呼んだ時点の
`size` で抑え（`limit_by_enum_size`）、`each` で要素を集めて満ちるたびにブロックを呼ぶ。`each` は毎回いまの長さを読み直すので、
満ちた区切りのブロックが足した要素も続けて回る。意味論はそれを `sliceCap`・`sliceNext`（毎回いまの配列を読む）で写す。

- `sliceLoop_grow`: どの回でもいまの配列が区切り1つぶん以上あり（満ちた区切り）、`N` 回目のあとは配列が `N` 個の区切りに
  収まっていれば、ブロックが配列を書き換えても `N` 回で終わって受け手を返す
- `eachSliceO_grow`: それを、区切りの大きさを `sliceCap` で抑えた `eachSliceO` に当てた形
- `sliceCap_single`: 要素が1つの配列では、区切りの大きさはいつも 1
-/

namespace SpinelSem

/-- **ブロックが受け手を書き換える `each_slice` の繰り返し**（満ちた区切りだけの形）: `i < N` 回目には、いまの配列 `zs` が
`i * k + k` 個以上あり、ブロックはその `i * k` 番目から k 個の新しい配列を受け取って不変条件を `I (i + 1)` に進める。
`I N` では配列が `N * k` 個以下。 -/
theorem sliceLoop_grow {blk : List Value → St → Outcome Value} {recv : Value} {a k : Nat} (hk : 0 < k) (N : Nat)
    (I : Nat → St → Prop)
    (hstep : ∀ i, i < N → ∀ s, I i s → ∃ zs, arrGet s.heap a = some zs ∧ i * k + k ≤ zs.length ∧
      ∃ v s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr ((zs.drop (i * k)).take k)] } =
        (.ok v, s') ∧ I (i + 1) s')
    (hend : ∀ s, I N s → ∃ zs, arrGet s.heap a = some zs ∧ zs.length ≤ N * k) :
    ∀ n i s, N - i < n → i ≤ N → I i s →
      ∃ s', catchBrkO (blockLoop (sliceBlk blk recv a k) (sliceNext a k) i n s) (fun _ st' => (.ok recv, st')) =
        (.ok recv, s') ∧ I N s' := by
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
        simp only [sliceBlk, ha, Int.toNat_natCast, allocO, bindO_ok, hpart, ite_false]
        exact h1
      obtain ⟨s2, h2, hI2⟩ := ih (i + 1) s1 (by omega) (by omega) hI1
      refine ⟨s2, ?_, hI2⟩
      rw [← h2]
      simp only [blockLoop, hnx, hb, bindO_ok]
      cases blockLoop (sliceBlk blk recv a k) (sliceNext a k) (i + 1) n s1 with
      | mk r s3 => cases r <;> rfl
    · have hi' : i = N := by omega
      subst hi'
      obtain ⟨zs, ha, hlen⟩ := hend s hI
      have hnx : sliceNext a k i s = none := by
        have : ¬ i * k < zs.length := by omega
        simp [sliceNext, ha, this]
      exact ⟨s, by simp [blockLoop, hnx], hI⟩

/-- **ブロックが受け手を書き換える組み込みの `ary.each_slice(k) { ... }`**: 呼んだ時点の区切りの大きさ `sliceCap a k st` が `k'`
のとき、`sliceLoop_grow` の前提（大きさ `k'` で言ったもの）のもとで、`N` 回で終わって受け手を返す。 -/
theorem eachSliceO_grow {blk : List Value → St → Outcome Value} {recv : Value} {a k k' : Nat} {bound : Nat} {st : St}
    (hk : 0 < k) (hcap : sliceCap a k st = k') (hk' : 0 < k') (N : Nat) (I : Nat → St → Prop)
    (hstep : ∀ i, i < N → ∀ s, I i s → ∃ zs, arrGet s.heap a = some zs ∧ i * k' + k' ≤ zs.length ∧
      ∃ v s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr ((zs.drop (i * k')).take k')] } =
        (.ok v, s') ∧ I (i + 1) s')
    (hend : ∀ s, I N s → ∃ zs, arrGet s.heap a = some zs ∧ zs.length ≤ N * k')
    (hbound : N < bound) (h0 : I 0 st) :
    ∃ s', eachSliceO blk bound recv a k st = (.ok recv, s') ∧ I N s' := by
  have hkz : ¬ ((k : Int) ≤ 0) := by omega
  have hunf : eachSliceO blk bound recv a k st = catchBrkO (blockLoop (sliceBlk blk recv a k')
      (sliceNext a k') 0 bound st) (fun _ st' => (.ok recv, st')) := by
    simp only [eachSliceO, hkz, ite_false, Int.toNat_natCast, hcap]
  rw [hunf]
  exact sliceLoop_grow hk' N I hstep hend bound 0 st (by omega) (by omega) h0

/-- **要素が1つの配列の区切りの大きさ**: 呼んだ時点の配列が要素1つなら、`each_slice(k)`（`0 < k`）の区切りの大きさは 1。 -/
theorem sliceCap_single {a k : Nat} {x : Value} {st : St} (hk : 0 < k) (ha : arrGet st.heap a = some [x]) :
    sliceCap a k st = 1 := by
  unfold sliceCap
  simp only [ha, List.length_singleton]
  split
  · rfl
  · rename_i h
    omega

end SpinelSem
