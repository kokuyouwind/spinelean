import SpinelSem.Eval

/-!
# `chunk_while`・`slice_when` の区切りのモデル

docs/decisions/2026-12-03-slice-each.md・docs/decisions/2026-12-04-yield-protocol.md。`xs.slice_when { |a, b| ... }`・
`xs.chunk_while { |a, b| ... }` がどう区切るかを、意味論の評価とは切り離して、要素の列の上の関数として書いたもの（CRuby の enum.c の
`slicewhen_ii` の手順）。段階61 の `SliceEachLemmas.lean` の前半にあった定義を分けた。評価器がこのモデルどおりに動くことは
`SliceEachLemmas.lean` が示し、区切りの中身の性質（となりどうし・極大性）は `SliceRunLemmas.lean` にある。

- `sliceRuns cut ys`: となりどうし `a`・`b` で `cut a b` が真のところで切った区切りの列（`slice_when` のモデル。`chunk_while` は
  `cut` を Proc の値の否定にしたもの、`sliceCut`）
- 途中の状態 `SliceSt` と手順 `sliceStep`・`sliceAcc`。先頭 `i` 個を見たあとの状態は `sliceAcc_take_prefix`・`sliceAcc_take_succ`
- `sliceRuns_flatten`: 区切りをつなぐと元に戻る。`sliceRuns_ne_nil`: 区切りは空でない。`sliceRuns_length_le`: 区切りの数は要素の数以下
-/

namespace SpinelSem

/-- `slice_when` の途中の状態: ためている区切り（最後の要素と区切りの要素）と、渡し終えた区切り。 -/
abbrev SliceSt := Option (Value × List Value) × List (List Value)

/-- 要素 `x` を1つ進める（`slicewhen_ii`）: ためている区切りがなければ `[x]` で始め、あれば最後の要素 `w` と `x` で `cut w x` が
真なら区切りを渡し終えて `[x]` で始め直し、偽なら区切りに `x` を足す。 -/
def sliceStep (cut : Value → Value → Bool) : SliceSt → Value → SliceSt
  | (none, acc), x => (some (x, [x]), acc)
  | (some (w, s), acc), x => if cut w x then (some (x, [x]), acc ++ [s]) else (some (x, s ++ [x]), acc)

def sliceAcc (cut : Value → Value → Bool) (xs : List Value) : SliceSt := xs.foldl (sliceStep cut) (none, [])

/-- **`slice_when` の区切り**（モデル）: となりどうし `a`・`b` で `cut a b` が真のところで切った区切りの列。 -/
def sliceRuns (cut : Value → Value → Bool) (xs : List Value) : List (List Value) :=
  (sliceAcc cut xs).2 ++ ((sliceAcc cut xs).1.map Prod.snd).toList

/-- `slice_when`（`inv = false`）と `chunk_while`（`inv = true`）で切るところ: Proc の値が `b` のとき、`slice_when` は `b`、
`chunk_while` は `!b` で切る。 -/
def sliceCut (inv : Bool) (g : Value → Value → Bool) (a x : Value) : Bool := if inv then !g a x else g a x

theorem sliceStep_acc (cut : Value → Value → Bool) (st : SliceSt) (x : Value) :
    ∃ more, (sliceStep cut st x).2 = st.2 ++ more := by
  obtain ⟨cur, acc⟩ := st
  cases cur with
  | none => exact ⟨[], by simp [sliceStep]⟩
  | some ws =>
    obtain ⟨w, s⟩ := ws
    by_cases h : cut w x
    · exact ⟨[s], by simp [sliceStep, h]⟩
    · exact ⟨[], by simp [sliceStep, h]⟩

theorem foldl_sliceStep_acc (cut : Value → Value → Bool) (l : List Value) (st : SliceSt) :
    ∃ more, (l.foldl (sliceStep cut) st).2 = st.2 ++ more := by
  induction l generalizing st with
  | nil => exact ⟨[], by simp⟩
  | cons x l ih =>
    obtain ⟨m1, h1⟩ := sliceStep_acc cut st x
    obtain ⟨m2, h2⟩ := ih (sliceStep cut st x)
    exact ⟨m1 ++ m2, by simp [List.foldl, h2, h1]⟩

/-- 先頭 `i` 個で渡し終えた区切りは、全体の区切りの先頭にある。 -/
theorem sliceAcc_take_prefix (cut : Value → Value → Bool) (xs : List Value) (i : Nat) :
    ∃ rest, sliceRuns cut xs = (sliceAcc cut (xs.take i)).2 ++ rest := by
  obtain ⟨m, hm⟩ := foldl_sliceStep_acc cut (xs.drop i) (sliceAcc cut (xs.take i))
  refine ⟨m ++ ((sliceAcc cut xs).1.map Prod.snd).toList, ?_⟩
  have : sliceAcc cut xs = (xs.drop i).foldl (sliceStep cut) (sliceAcc cut (xs.take i)) := by
    simp only [sliceAcc]; rw [← List.foldl_append, List.take_append_drop]
  simp [sliceRuns, this, hm]

theorem sliceAcc_take_succ (cut : Value → Value → Bool) (xs : List Value) (i : Nat) (hi : i < xs.length) :
    sliceAcc cut (xs.take (i + 1)) = sliceStep cut (sliceAcc cut (xs.take i)) xs[i] := by
  simp only [sliceAcc]; rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]; rfl

/-- 段階80: 先頭 `i + 1` 個を見たあと、ためている区切りの最後の要素は `ys[i]`。 -/
theorem sliceAcc_take_cur (cut : Value → Value → Bool) (ys : List Value) (i : Nat) (hi : i < ys.length) :
    ∃ run, (sliceAcc cut (ys.take (i + 1))).1 = some (ys[i], run) := by
  rw [sliceAcc_take_succ cut ys i hi]
  generalize sliceAcc cut (ys.take i) = st
  obtain ⟨cur, acc⟩ := st
  cases cur with
  | none => exact ⟨_, rfl⟩
  | some ws =>
    obtain ⟨w, s⟩ := ws
    by_cases hc : cut w ys[i]
    · exact ⟨[ys[i]], by simp [sliceStep, hc]⟩
    · exact ⟨s ++ [ys[i]], by simp [sliceStep, hc]⟩

/-- 段階80: まだ何も見ていなければ、ためている区切りはない。 -/
theorem sliceAcc_take_zero (cut : Value → Value → Bool) (ys : List Value) : sliceAcc cut (ys.take 0) = (none, []) := by
  simp [sliceAcc]

/-- 段階80: 見た要素が多いほど、渡し終えた区切りは先に伸びる。 -/
theorem sliceAcc_take_acc_mono (cut : Value → Value → Bool) (ys : List Value) {i j : Nat} (hij : i ≤ j) :
    ∃ more, (sliceAcc cut (ys.take j)).2 = (sliceAcc cut (ys.take i)).2 ++ more := by
  have hsplit : ys.take j = ys.take i ++ (ys.take j).drop i := by
    conv => lhs; rw [← List.take_append_drop i (ys.take j)]
    rw [List.take_take, Nat.min_eq_left hij]
  obtain ⟨m, hm⟩ := foldl_sliceStep_acc cut ((ys.take j).drop i) (sliceAcc cut (ys.take i))
  refine ⟨m, ?_⟩
  simp only [sliceAcc] at hm ⊢
  rw [hsplit, List.foldl_append]; exact hm

/-- 状態の中身をつないだもの（渡し終えた区切りと、ためている区切り）。 -/
def sliceFlat (st : SliceSt) : List Value := st.2.flatten ++ ((st.1.map Prod.snd).getD [])

theorem sliceStep_flat (cut : Value → Value → Bool) (st : SliceSt) (x : Value) :
    sliceFlat (sliceStep cut st x) = sliceFlat st ++ [x] := by
  obtain ⟨cur, acc⟩ := st
  cases cur with
  | none => simp [sliceStep, sliceFlat]
  | some ws =>
    obtain ⟨w, s⟩ := ws
    by_cases h : cut w x <;> simp [sliceStep, sliceFlat, h]

theorem foldl_sliceStep_flat (cut : Value → Value → Bool) (l : List Value) (st : SliceSt) :
    sliceFlat (l.foldl (sliceStep cut) st) = sliceFlat st ++ l := by
  induction l generalizing st with
  | nil => simp
  | cons x l ih => simp [List.foldl, ih, sliceStep_flat]

/-- **区切りをつなぐと元の列に戻る。** -/
theorem sliceRuns_flatten (cut : Value → Value → Bool) (xs : List Value) : (sliceRuns cut xs).flatten = xs := by
  have := foldl_sliceStep_flat cut xs (none, [])
  simp only [sliceFlat, List.flatten_nil, Option.map_none, Option.getD_none, List.append_nil, List.nil_append] at this
  have h2 : (sliceRuns cut xs).flatten = sliceFlat (sliceAcc cut xs) := by
    simp only [sliceRuns, sliceFlat]
    cases (sliceAcc cut xs).1 <;> simp
  rw [h2]; simpa [sliceFlat, sliceAcc] using this

/-- 区切りの長さの和は要素の数。 -/
theorem sliceRuns_sum_length (cut : Value → Value → Bool) (xs : List Value) :
    ((sliceRuns cut xs).map List.length).sum = xs.length := by
  rw [← List.length_flatten, sliceRuns_flatten]

/-- 状態の区切りはどれも空でない。 -/
def SliceNe (st : SliceSt) : Prop := (∀ r ∈ st.2, r ≠ []) ∧ ∀ w s, st.1 = some (w, s) → s ≠ []

theorem sliceStep_ne (cut : Value → Value → Bool) {st : SliceSt} (h : SliceNe st) (x : Value) :
    SliceNe (sliceStep cut st x) := by
  obtain ⟨cur, acc⟩ := st
  obtain ⟨h1, h2⟩ := h
  cases cur with
  | none => exact ⟨h1, by intro w s hs; simp [sliceStep] at hs; rw [← hs.2]; simp⟩
  | some ws =>
    obtain ⟨w, s⟩ := ws
    by_cases hc : cut w x
    · refine ⟨?_, ?_⟩
      · intro r hr; simp [sliceStep, hc] at hr
        rcases hr with hr | rfl
        · exact h1 r hr
        · exact h2 w r rfl
      · intro w' s' hs; simp [sliceStep, hc] at hs; rw [← hs.2]; simp
    · refine ⟨?_, ?_⟩
      · intro r hr; simp [sliceStep, hc] at hr; exact h1 r hr
      · intro w' s' hs; simp [sliceStep, hc] at hs; rw [← hs.2]; simp

/-- **区切りはどれも空でない。** -/
theorem sliceRuns_ne_nil (cut : Value → Value → Bool) (xs : List Value) : ∀ r ∈ sliceRuns cut xs, r ≠ [] := by
  have key : ∀ (l : List Value) (st : SliceSt), SliceNe st → SliceNe (l.foldl (sliceStep cut) st) := by
    intro l
    induction l with
    | nil => intro st h; exact h
    | cons x l ih => intro st h; exact ih _ (sliceStep_ne cut h x)
  obtain ⟨h1, h2⟩ := key xs (none, []) ⟨by simp, by simp⟩
  intro r hr
  simp only [sliceRuns, List.mem_append] at hr
  rcases hr with hr | hr
  · exact h1 r hr
  · simp only [sliceAcc] at h2 hr
    revert hr h2
    cases (xs.foldl (sliceStep cut) (none, [])).1 with
    | none => simp
    | some ws => obtain ⟨w, s⟩ := ws; intro h2 hr; simp at hr; rw [hr]; exact h2 w s rfl

/-- 区切りの数は要素の数以下。 -/
theorem sliceRuns_length_le (cut : Value → Value → Bool) (xs : List Value) : (sliceRuns cut xs).length ≤ xs.length := by
  have hne := sliceRuns_ne_nil cut xs
  have hs := sliceRuns_sum_length cut xs
  have : ∀ L : List (List Value), (∀ r ∈ L, r ≠ []) → L.length ≤ (L.map List.length).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons r L ih =>
      have hr : r ≠ [] := hL r (by simp)
      have : 1 ≤ r.length := List.length_pos_iff.2 hr
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have := ih (fun r' h => hL r' (by simp [h])); omega
  have := this _ hne; omega

end SpinelSem
