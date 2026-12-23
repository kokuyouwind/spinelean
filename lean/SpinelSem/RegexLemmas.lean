import SpinelSem.EvalEqns

/-! # 正規表現の補題

正規表現（docs/decisions/2026-12-13-regexp.md）の探し方と MatchData の添字の性質。探し方は左端から1つずつ位置を進める
（Onigmo の leftmost-first）。`reSearchFrom_leftmost` は、返した当たりの左端より左のどの位置でも当たらないことを示す。
-/

namespace SpinelSem

/-- **探し方は左端の当たり**: `reSearchFrom` が当たり caps を返すなら、caps の全体は位置 `i + k`（k は探した数より小さい）
から始まる `reMatchAt` の当たりで、`i` から `i + k` の手前までのどの位置から始めても当たらない（決めない `stuck` でもない）。 -/
theorem reSearchFrom_leftmost (n : ReNode) (ng : Nat) (cx : ReCtx) :
    ∀ (cnt i : Nat) (caps : ReCaps), reSearchFrom n ng cx cnt i = some (some caps) →
      ∃ k j c, k < cnt ∧ reMatchAt n ng cx (i + k) = .ok j c ∧ caps = c.set 0 (some (i + k, j)) ∧
        ∀ k' < k, reMatchAt n ng cx (i + k') = .fail := by
  intro cnt
  induction cnt with
  | zero => intro i caps h; simp [reSearchFrom] at h
  | succ cnt ih =>
    intro i caps h
    unfold reSearchFrom at h
    cases hm : reMatchAt n ng cx i with
    | ok j c =>
      rw [hm] at h
      simp only [Option.some.injEq] at h
      exact ⟨0, j, c, Nat.zero_lt_succ _, by simpa using hm, by simpa using h.symm, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
    | stuck => rw [hm] at h; simp at h
    | fail =>
      rw [hm] at h
      obtain ⟨k, j, c, hk, hmk, hc, hpre⟩ := ih (i + 1) caps h
      have e : i + (k + 1) = i + 1 + k := by omega
      refine ⟨k + 1, j, c, Nat.succ_lt_succ hk, by rw [e]; exact hmk, by rw [e]; exact hc, ?_⟩
      intro k' hk'
      cases k' with
      | zero => simpa using hm
      | succ k'' =>
        have e' : i + (k'' + 1) = i + 1 + k'' := by omega
        rw [e']
        exact hpre k'' (Nat.lt_of_succ_lt_succ hk')

/-- **探し始めが文字列の終わりより後ろなら当たらない**（`index(re, pos)`・`match?(re, pos)` の pos が長さより大きいとき）。 -/
theorem reSearch_past_end (n : ReNode) (ng : Nat) (cx : ReCtx) (start : Nat) (h : cx.s.length < start) :
    reSearch n ng cx start = some none := by
  simp [reSearch, h]

/-- **`m[-size]` は nil**（CRuby の `rb_reg_nth_match`: 負の添字は組の数を足して 0 以下なら nil。全体の文字列ではない）。 -/
theorem mdNth_neg_size (s : String) (caps : ReCaps) : mdNth s caps (-(caps.length : Int)) = .nil := by
  unfold mdNth
  by_cases h : caps.length = 0
  · simp [h]
  · have h0 : 0 < caps.length := by omega
    simp [h0]
    omega

/-- **`m[i]`（0 ≤ i < 組の数）は組 i の文字列**（当たっていない組は nil）。 -/
theorem mdNth_nat (s : String) (caps : ReCaps) (g : Nat) (hg : g < caps.length) :
    mdNth s caps g = mdGroup s caps g := by
  unfold mdNth
  have h1 : ¬ ((g : Int) < 0) := by omega
  have h2 : (g : Int) < caps.length := by omega
  simp [h1, h2]

end SpinelSem
