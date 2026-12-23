import SpinelSem.RegexOps

/-! # 正規表現の続きの補題

docs/decisions/2026-12-13-regexp-more.md。後ろから探す照合（`rindex(re)`・`rpartition(re)`）が返すのは、探し始めから左へ見て
最初に当たる始まり（それより右のどの始まりからも当たらない）こと、`split` の limit が 1 なら全体、Hash・ブロックで置き換える
`gsub` の組み立てが当たりのないとき元の文字列のままであること、名前つきの組の番号が名前の位置を指すこと。
-/

namespace SpinelSem

/-- **後ろから探すと、右端の当たりの始まり**: `reSearchBack` が当たり caps を返すなら、caps の全体は位置 `b ≤ i` から始まる
`reMatchAt` の当たりで、`b` より右で `i` までのどの位置から始めても当たらない（決めない `stuck` でもない）。 -/
theorem reSearchBack_rightmost (n : ReNode) (ng : Nat) (cx : ReCtx) :
    ∀ (i : Nat) (caps : ReCaps), reSearchBack n ng cx i = some (some caps) →
      ∃ b j c, b ≤ i ∧ reMatchAt n ng cx b = .ok j c ∧ caps = c.set 0 (some (b, j)) ∧
        ∀ b', b < b' → b' ≤ i → reMatchAt n ng cx b' = .fail := by
  intro i
  induction i with
  | zero =>
    intro caps h
    unfold reSearchBack at h
    cases hm : reMatchAt n ng cx 0 with
    | ok j c =>
      rw [hm] at h
      simp only [Option.some.injEq] at h
      exact ⟨0, j, c, Nat.le_refl _, hm, h.symm, fun b' h1 h2 => absurd h2 (by omega)⟩
    | stuck => rw [hm] at h; simp at h
    | fail => rw [hm] at h; simp at h
  | succ i ih =>
    intro caps h
    unfold reSearchBack at h
    cases hm : reMatchAt n ng cx (i + 1) with
    | ok j c =>
      rw [hm] at h
      simp only [Option.some.injEq] at h
      exact ⟨i + 1, j, c, Nat.le_refl _, hm, h.symm, fun b' h1 h2 => absurd h2 (by omega)⟩
    | stuck => rw [hm] at h; simp at h
    | fail =>
      rw [hm] at h
      obtain ⟨b, j, c, hb, hmb, hc, hpost⟩ := ih caps h
      refine ⟨b, j, c, Nat.le_succ_of_le hb, hmb, hc, ?_⟩
      intro b' h1 h2
      by_cases e : b' = i + 1
      · rw [e]; exact hm
      · exact hpost b' h1 (by omega)

/-- **後ろから探して当たらないなら、`i` から左のどの始まりからも当たらない**。 -/
theorem reSearchBack_none (n : ReNode) (ng : Nat) (cx : ReCtx) :
    ∀ i : Nat, reSearchBack n ng cx i = some none → ∀ b ≤ i, reMatchAt n ng cx b = .fail := by
  intro i
  induction i with
  | zero =>
    intro h b hb
    unfold reSearchBack at h
    have e : b = 0 := by omega
    subst e
    cases hm : reMatchAt n ng cx 0 <;> rw [hm] at h <;> simp at h ⊢
  | succ i ih =>
    intro h b hb
    unfold reSearchBack at h
    cases hm : reMatchAt n ng cx (i + 1) with
    | ok j c => rw [hm] at h; simp at h
    | stuck => rw [hm] at h; simp at h
    | fail =>
      rw [hm] at h
      by_cases e : b = i + 1
      · rw [e]; exact hm
      · exact ih h b (by omega)

/-- **limit が 1 の `split` は全体**（空の文字列なら空の配列。CRuby の `rb_str_split_m` の `lim == 1`）。 -/
theorem reSplitN_one (p : ReProg) (s : List Char) : reSplitN p s 1 = some (if s.isEmpty then [] else [s]) := by
  simp [reSplitN]

/-- **当たりがなければ、置き換えの組み立ては元の文字列**（`gsub` のブロック・Hash で、ブロックを呼ばずに複製を返す）。 -/
theorem reGsubPieces_nil (s : List Char) : reGsubPieces s 0 [] = s := by
  simp [reGsubPieces]

/-- **名前つきの組の番号は名前の位置**: `reNameIdx` が番号 g を返すなら、名前の並びの `g - 1` 番目がその名前。 -/
theorem reNameIdx_get (names : List String) (nm : String) (g : Nat) (h : reNameIdx names nm = some g) :
    0 < g ∧ names[g - 1]? = some nm := by
  unfold reNameIdx at h
  cases hi : names.idxOf? nm with
  | none => rw [hi] at h; simp at h
  | some i =>
    rw [hi] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    refine ⟨Nat.succ_pos _, ?_⟩
    simp only [Nat.add_sub_cancel]
    obtain ⟨hl, he, -⟩ := List.idxOf?_eq_some_iff.mp hi
    rw [List.getElem?_eq_getElem hl, he]

end SpinelSem
