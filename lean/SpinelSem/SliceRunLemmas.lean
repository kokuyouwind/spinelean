import SpinelSem.SliceModel

/-!
# 段階62: 区切りの中身の性質（`sliceRuns` の区切りの中と、区切りをまたぐ並び）

docs/decisions/2026-12-03-slice-runs-contents.md。段階61 の `sliceRuns cut xs`（`slice_when`・`chunk_while` の区切りのモデル。
`SliceModel.lean`）について、区切りの**中身**を使う仕様のための性質を証明する。どれも要素の列の上の性質で、意味論の評価によらない。

- `AdjAll P l`: となりどうしの要素がどれも `P` を満たす（Batteries の `List.Chain'` にあたる。依存を足さないためにここで定める）
- `sliceRuns_adj`: どの区切りの中も、となりどうしで `cut` が偽（切られていない）
- `sliceRuns_infix`: どの区切りも元の列の連続した部分（`xs = l ++ r ++ m`）
- `sliceRuns_covers`: 元の列の連続した空でない部分で、となりどうしで `cut` が偽のものは、どれかの区切りより長くない
  （区切りは「切られていない連続した部分」の中で極大）
- `sliceRuns_bnd`・`sliceRuns_maximal`: となりあう区切りの境目ではいつも `cut` が真で、区切りは両どなりで切れている
  （段階69。区切りの極大性の、もう1つの形）
- `maxLen`: 区切りの長さの最大（`best = r.size if r.size > best` で求めるもの）と、その性質
-/

namespace SpinelSem

/-! ## となりどうしの性質 -/

/-- となりどうしの要素がどれも `P` を満たす。 -/
def AdjAll {α : Type} (P : α → α → Prop) : List α → Prop
  | a :: b :: l => P a b ∧ AdjAll P (b :: l)
  | _ => True

@[simp] theorem adjAll_nil {α : Type} (P : α → α → Prop) : AdjAll P [] := trivial
@[simp] theorem adjAll_single {α : Type} (P : α → α → Prop) (a : α) : AdjAll P [a] := trivial

/-- 末尾に1つ足した列のとなりどうし。 -/
theorem adjAll_concat {α : Type} (P : α → α → Prop) (l : List α) (x : α) :
    AdjAll P (l ++ [x]) ↔ AdjAll P l ∧ ∀ w, l.getLast? = some w → P w x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp [AdjAll]
    | cons b l =>
      simp only [List.cons_append, AdjAll] at ih ⊢
      rw [ih]
      simp only [List.getLast?_cons_cons]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩

/-- 前に別の列をつないだ列のとなりどうしがよければ、後ろの列のとなりどうしもよい。 -/
theorem adjAll_of_append_right {α : Type} (P : α → α → Prop) (l m : List α) (h : AdjAll P (l ++ m)) : AdjAll P m := by
  induction l with
  | nil => simpa using h
  | cons a l ih =>
    apply ih
    cases l with
    | nil => cases m with
      | nil => trivial
      | cons b m => exact h.2
    | cons b l => exact h.2

/-- となりどうしの性質を弱める。 -/
theorem adjAll_imp {α : Type} {P Q : α → α → Prop} (hPQ : ∀ a b, P a b → Q a b) : ∀ l : List α, AdjAll P l → AdjAll Q l
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: b :: l, ⟨h1, h2⟩ => ⟨hPQ _ _ h1, adjAll_imp hPQ (b :: l) h2⟩

/-- 写した列のとなりどうし。 -/
theorem adjAll_map {α β : Type} (P : β → β → Prop) (f : α → β) (l : List α) :
    AdjAll P (l.map f) ↔ AdjAll (fun a b => P (f a) (f b)) l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l => simp only [List.map_cons, AdjAll] at ih ⊢; rw [ih]

/-! ## 末尾に1つ足したときの分け方 -/

/-- `l ++ seg ++ m = xs ++ [x]` なら、`m` が空（`seg` は後ろの部分）か、`seg` は `xs` の中にある。 -/
theorem infix_concat_split {α : Type} {l seg m xs : List α} {x : α} (h : l ++ seg ++ m = xs ++ [x]) :
    (m = [] ∧ l ++ seg = xs ++ [x]) ∨ (∃ m', m = m' ++ [x] ∧ xs = l ++ seg ++ m') := by
  rcases List.eq_nil_or_concat m with rfl | ⟨m', b, rfl⟩
  · left; simpa using h
  · right
    simp only [List.concat_eq_append, ← List.append_assoc] at h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true] at h2
    exact ⟨m', by rw [h2, List.concat_eq_append], h1.symm⟩

/-- `l ++ suf = xs ++ [x]` なら、`suf` は空か、`xs` の後ろの部分に `x` を足したもの。 -/
theorem suffix_concat_split {α : Type} {l suf xs : List α} {x : α} (h : l ++ suf = xs ++ [x]) :
    suf = [] ∨ ∃ L, suf = L ++ [x] ∧ xs = l ++ L := by
  rcases List.eq_nil_or_concat suf with rfl | ⟨L, b, rfl⟩
  · left; rfl
  · right
    simp only [List.concat_eq_append, ← List.append_assoc] at h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true] at h2
    exact ⟨L, by rw [h2, List.concat_eq_append], h1.symm⟩

theorem length_le_of_append_eq {α : Type} {l suf xs : List α} (h : l ++ suf = xs) : suf.length ≤ xs.length := by
  rw [← h]; simp

/-! ## 区切りの中と、区切りの極大性 -/

/-- 切られていない（`cut` が偽の）となりどうし。 -/
def NoCut (cut : Value → Value → Bool) (a b : Value) : Prop := cut a b = false

/-- 状態の不変条件: 区切りの中はどれも切られておらず、ためている区切りの最後は `w`。 -/
def SliceAdj (cut : Value → Value → Bool) (st : SliceSt) : Prop :=
  (∀ r ∈ st.2, AdjAll (NoCut cut) r) ∧ ∀ w s, st.1 = some (w, s) → AdjAll (NoCut cut) s ∧ s.getLast? = some w

theorem sliceStep_adj (cut : Value → Value → Bool) {st : SliceSt} (h : SliceAdj cut st) (x : Value) :
    SliceAdj cut (sliceStep cut st x) := by
  obtain ⟨cur, acc⟩ := st
  obtain ⟨h1, h2⟩ := h
  cases cur with
  | none =>
    refine ⟨h1, ?_⟩
    intro w s hs; simp [sliceStep] at hs; obtain ⟨rfl, rfl⟩ := hs; simp
  | some ws =>
    obtain ⟨w, s⟩ := ws
    obtain ⟨hs1, hs2⟩ := h2 w s rfl
    by_cases hc : cut w x
    · refine ⟨?_, ?_⟩
      · intro r hr; simp [sliceStep, hc] at hr
        rcases hr with hr | rfl
        · exact h1 r hr
        · exact hs1
      · intro w' s' hs; simp [sliceStep, hc] at hs; obtain ⟨rfl, rfl⟩ := hs; simp
    · refine ⟨fun r hr => by simp [sliceStep, hc] at hr; exact h1 r hr, ?_⟩
      intro w' s' hs; simp [sliceStep, hc] at hs; obtain ⟨rfl, rfl⟩ := hs
      refine ⟨(adjAll_concat _ s x).2 ⟨hs1, ?_⟩, by simp⟩
      intro w'' hw''; rw [hs2] at hw''; cases hw''; simpa [NoCut] using hc

/-- **どの区切りの中も、となりどうしで `cut` が偽**（`slice_when` では切る条件が成り立たず、`chunk_while` では Proc の値が真）。 -/
theorem sliceRuns_adj (cut : Value → Value → Bool) (xs : List Value) :
    ∀ r ∈ sliceRuns cut xs, AdjAll (NoCut cut) r := by
  have key : ∀ (l : List Value) (st : SliceSt), SliceAdj cut st → SliceAdj cut (l.foldl (sliceStep cut) st) := by
    intro l
    induction l with
    | nil => intro st h; exact h
    | cons x l ih => intro st h; exact ih _ (sliceStep_adj cut h x)
  obtain ⟨h1, h2⟩ := key xs (none, []) ⟨by simp, by simp⟩
  intro r hr
  simp only [sliceRuns, List.mem_append] at hr
  rcases hr with hr | hr
  · exact h1 r hr
  · simp only [sliceAcc] at h2 hr
    revert hr h2
    cases (xs.foldl (sliceStep cut) (none, [])).1 with
    | none => simp
    | some ws => obtain ⟨w, s⟩ := ws; intro h2 hr; simp at hr; rw [hr]; exact (h2 w s rfl).1

/-- **どの区切りも元の列の連続した部分。** -/
theorem sliceRuns_infix (cut : Value → Value → Bool) (xs : List Value) :
    ∀ r ∈ sliceRuns cut xs, ∃ l m, xs = l ++ r ++ m := by
  intro r hr
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hr
  have := sliceRuns_flatten cut xs
  rw [hAB] at this
  exact ⟨A.flatten, B.flatten, by rw [← this]; simp⟩

/-- 極大性の状態の不変条件（`xs` まで進めた状態 `st`）。 -/
def SliceMax (cut : Value → Value → Bool) (xs : List Value) (st : SliceSt) : Prop :=
  (st.1 = none → xs = []) ∧
  (∀ w s, st.1 = some (w, s) → xs.getLast? = some w ∧ s ≠ [] ∧
    ∀ l suf, xs = l ++ suf → AdjAll (NoCut cut) suf → suf.length ≤ s.length) ∧
  (∀ l seg m, xs = l ++ seg ++ m → seg ≠ [] → AdjAll (NoCut cut) seg →
    ∃ r ∈ st.2 ++ (st.1.map Prod.snd).toList, seg.length ≤ r.length)

theorem sliceStep_max (cut : Value → Value → Bool) {xs : List Value} {st : SliceSt} (h : SliceMax cut xs st) (x : Value) :
    SliceMax cut (xs ++ [x]) (sliceStep cut st x) := by
  obtain ⟨cur, acc⟩ := st
  obtain ⟨h0, h1, h2⟩ := h
  cases cur with
  | none =>
    have hxs : xs = [] := h0 rfl
    subst hxs
    refine ⟨by simp [sliceStep], ?_, ?_⟩
    · intro w s hs; simp [sliceStep] at hs; obtain ⟨rfl, rfl⟩ := hs
      refine ⟨by simp, by simp, ?_⟩
      intro l suf hl _; have := length_le_of_append_eq hl.symm; simpa using this
    · intro l seg m hl hne _
      refine ⟨[x], by simp [sliceStep], ?_⟩
      have : seg.length ≤ ([x] : List Value).length := by
        have := congrArg List.length hl; simp at this; simp; omega
      exact this
  | some ws =>
    obtain ⟨w, s⟩ := ws
    obtain ⟨hlast, hsne, hsuf⟩ := h1 w s rfl
    -- 後ろの部分について: 空でなければ `L ++ [x]`（`L` は `xs` の後ろの部分）
    have hsuf' : ∀ s', (cut w x = true → s' = [x]) → (cut w x = false → s' = s ++ [x]) →
        ∀ l suf, xs ++ [x] = l ++ suf → AdjAll (NoCut cut) suf → suf.length ≤ s'.length := by
      intro s' hs1 hs2 l suf hl had
      rcases suffix_concat_split hl.symm with rfl | ⟨L, rfl, hL⟩
      · simp
      · rcases List.eq_nil_or_concat L with rfl | ⟨L', b, rfl⟩
        · by_cases hc : cut w x
          · rw [hs1 hc]; simp
          · rw [hs2 (by simpa using hc)]; simp
        · have had' := (adjAll_concat _ _ x).1 had
          have hb : (L'.concat b).getLast? = some w := by
            rw [hL, List.getLast?_append] at hlast
            simp only [List.concat_eq_append, List.getLast?_concat, Option.some_or] at hlast ⊢; exact hlast
          have hwx : cut w x = false := had'.2 w hb
          have hle := hsuf l _ hL had'.1
          rw [hs2 hwx]; simp at hle ⊢; omega
    by_cases hc : cut w x
    · refine ⟨by simp [sliceStep, hc], ?_, ?_⟩
      · intro w' s' hs; simp [sliceStep, hc] at hs; obtain ⟨rfl, rfl⟩ := hs
        exact ⟨by simp, by simp, fun l suf hl had => hsuf' [x] (fun _ => rfl) (by simp [hc]) l suf hl had⟩
      · intro l seg m hl hne had
        rcases infix_concat_split hl.symm with ⟨rfl, hl'⟩ | ⟨m', rfl, hxs⟩
        · exact ⟨[x], by simp [sliceStep, hc], hsuf' [x] (fun _ => rfl) (by simp [hc]) l seg hl'.symm had⟩
        · obtain ⟨r, hr, hle⟩ := h2 l seg m' hxs hne had
          refine ⟨r, ?_, hle⟩
          simp [sliceStep, hc] at hr ⊢; rcases hr with hr | rfl
          · simp [hr]
          · simp
    · have hc' : cut w x = false := by simpa using hc
      refine ⟨by simp [sliceStep, hc], ?_, ?_⟩
      · intro w' s' hs; simp [sliceStep, hc] at hs; obtain ⟨rfl, rfl⟩ := hs
        exact ⟨by simp, by simp, fun l suf hl had => hsuf' (s ++ [x]) (by simp [hc]) (fun _ => rfl) l suf hl had⟩
      · intro l seg m hl hne had
        rcases infix_concat_split hl.symm with ⟨rfl, hl'⟩ | ⟨m', rfl, hxs⟩
        · exact ⟨s ++ [x], by simp [sliceStep, hc], hsuf' (s ++ [x]) (by simp [hc]) (fun _ => rfl) l seg hl'.symm had⟩
        · obtain ⟨r, hr, hle⟩ := h2 l seg m' hxs hne had
          simp [sliceStep, hc] at hr ⊢
          rcases hr with hr | rfl
          · exact Or.inl ⟨r, hr, hle⟩
          · exact Or.inr (by omega)

theorem sliceAcc_max (cut : Value → Value → Bool) : ∀ n (xs : List Value), xs.length = n → SliceMax cut xs (sliceAcc cut xs) := by
  intro n
  induction n with
  | zero =>
    intro xs hn
    have : xs = [] := List.length_eq_zero_iff.1 hn
    subst this
    refine ⟨fun _ => rfl, by simp [sliceAcc], ?_⟩
    intro l seg m hl hne _
    have := (congrArg List.length hl).symm
    simp at this
    exact absurd this.2.1 hne
  | succ n ih =>
    intro xs hn
    rcases List.eq_nil_or_concat xs with rfl | ⟨ys, x, rfl⟩
    · simp at hn
    · simp only [List.concat_eq_append, List.length_append, List.length_singleton] at hn ⊢
      have := sliceStep_max cut (ih ys (by omega)) x
      simpa [sliceAcc, List.foldl_append] using this

/-- **区切りの極大性**: 元の列の連続した空でない部分 `seg` で、となりどうしで `cut` が偽のものは、どれかの区切りより長くない。 -/
theorem sliceRuns_covers (cut : Value → Value → Bool) (xs : List Value) :
    ∀ l seg m, xs = l ++ seg ++ m → seg ≠ [] → AdjAll (NoCut cut) seg →
      ∃ r ∈ sliceRuns cut xs, seg.length ≤ r.length := by
  intro l seg m hl hne had
  obtain ⟨-, -, h⟩ := sliceAcc_max cut xs.length xs rfl
  exact h l seg m hl hne had

/-! ## 区切りの境目（区切りの極大性の、両どなりで切れている形） -/

/-- となりあう区切り `r1`・`r2` の境目で切れている: `r1` の最後の要素 `a` と `r2` の最初の要素 `b` で `cut a b` が真。 -/
def SliceBnd (cut : Value → Value → Bool) (r1 r2 : List Value) : Prop :=
  ∃ a b, r1.getLast? = some a ∧ r2.head? = some b ∧ cut a b = true

/-- 境目の状態の不変条件。 -/
def SliceBndSt (cut : Value → Value → Bool) (st : SliceSt) : Prop :=
  (st.1 = none → st.2 = []) ∧ (∀ w s, st.1 = some (w, s) → s.getLast? = some w ∧ s ≠ []) ∧
    AdjAll (SliceBnd cut) (st.2 ++ (st.1.map Prod.snd).toList)

theorem sliceStep_bnd (cut : Value → Value → Bool) {st : SliceSt} (h : SliceBndSt cut st) (x : Value) :
    SliceBndSt cut (sliceStep cut st x) := by
  obtain ⟨cur, acc⟩ := st
  obtain ⟨h0, h1, h2⟩ := h
  cases cur with
  | none =>
    have hacc : acc = [] := h0 rfl
    subst hacc
    refine ⟨by simp [sliceStep], ?_, by simp [sliceStep]⟩
    intro w s hs; simp [sliceStep] at hs; obtain ⟨rfl, rfl⟩ := hs; simp
  | some ws =>
    obtain ⟨w, s⟩ := ws
    obtain ⟨hlast, hne⟩ := h1 w s rfl
    simp only [Option.map_some, Option.toList_some] at h2
    by_cases hc : cut w x
    · refine ⟨by simp [sliceStep, hc], ?_, ?_⟩
      · intro w' s' hs; simp [sliceStep, hc] at hs; obtain ⟨rfl, rfl⟩ := hs; simp
      · simp only [sliceStep, hc, ite_true, Option.map_some, Option.toList_some]
        refine (adjAll_concat _ _ _).2 ⟨h2, ?_⟩
        intro r hr
        simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or] at hr
        cases hr
        exact ⟨w, x, hlast, rfl, hc⟩
    · refine ⟨by simp [sliceStep, hc], ?_, ?_⟩
      · intro w' s' hs; simp [sliceStep, hc] at hs; obtain ⟨rfl, rfl⟩ := hs; simp
      · simp only [sliceStep, hc, Bool.false_eq_true, ite_false, Option.map_some, Option.toList_some]
        obtain ⟨hacc, hb⟩ := (adjAll_concat _ _ _).1 h2
        refine (adjAll_concat _ _ _).2 ⟨hacc, ?_⟩
        intro r hr
        obtain ⟨a, b, ha, hbh, hab⟩ := hb r hr
        refine ⟨a, b, ha, ?_, hab⟩
        rw [List.head?_append, hbh]; rfl

/-- **となりあう区切りの境目では、いつも `cut` が真**（`slice_when` では切る条件が成り立ち、`chunk_while` では Proc の値が偽）。 -/
theorem sliceRuns_bnd (cut : Value → Value → Bool) (xs : List Value) : AdjAll (SliceBnd cut) (sliceRuns cut xs) := by
  have key : ∀ (l : List Value) (st : SliceSt), SliceBndSt cut st → SliceBndSt cut (l.foldl (sliceStep cut) st) := by
    intro l
    induction l with
    | nil => intro st h; exact h
    | cons x l ih => intro st h; exact ih _ (sliceStep_bnd cut h x)
  exact (key xs (none, []) ⟨fun _ => rfl, by simp, by simp⟩).2.2

theorem adjAll_mid {α : Type} {P : α → α → Prop} {a b : α} : ∀ (L1 L2 : List α), AdjAll P (L1 ++ a :: b :: L2) → P a b
  | [], _, h => h.1
  | [_], _, h => adjAll_mid [] _ h.2
  | _ :: c :: L1, L2, h => adjAll_mid (c :: L1) L2 h.2

theorem getLast?_flatten_snoc {A : List (List Value)} {p : List Value} (hp : p ≠ []) :
    (A ++ [p]).flatten.getLast? = p.getLast? := by
  rw [List.flatten_append, List.flatten_singleton, List.getLast?_append]
  cases h : p.getLast? with
  | none => simp [List.getLast?_eq_none_iff] at h; exact absurd h hp
  | some v => simp

theorem head?_flatten_cons {B : List (List Value)} {q : List Value} (hq : q ≠ []) :
    (q :: B).flatten.head? = q.head? := by
  rw [List.flatten_cons, List.head?_append]
  cases h : q.head? with
  | none => simp [List.head?_eq_none_iff] at h; exact absurd h hq
  | some v => simp

/-- **区切りの極大性（両どなりの形）**: どの区切り `r` も、元の列を `l ++ r ++ m` と分けたとき、左どなり（`l` の最後）と `r` の最初、
`r` の最後と右どなり（`m` の最初）で `cut` が真。つまり、区切りはそれ以上どちらにも伸ばせない。 -/
theorem sliceRuns_maximal (cut : Value → Value → Bool) (xs : List Value) :
    ∀ r ∈ sliceRuns cut xs, ∃ l m, xs = l ++ r ++ m ∧
      (∀ a b, l.getLast? = some a → r.head? = some b → cut a b = true) ∧
      (∀ a b, r.getLast? = some a → m.head? = some b → cut a b = true) := by
  intro r hr
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hr
  have hflat := sliceRuns_flatten cut xs
  have hadj := sliceRuns_bnd cut xs
  have hne := sliceRuns_ne_nil cut xs
  rw [hAB] at hflat hadj hne
  refine ⟨A.flatten, B.flatten, by rw [← hflat]; simp, ?_, ?_⟩
  · intro a b ha hb
    rcases List.eq_nil_or_concat A with rfl | ⟨A', p, rfl⟩
    · simp at ha
    · have hp : p ≠ [] := hne p (by simp)
      have hpr : SliceBnd cut p r := adjAll_mid A' B (by simpa using hadj)
      obtain ⟨a', b', ha', hb', hc⟩ := hpr
      simp only [List.concat_eq_append] at ha
      rw [getLast?_flatten_snoc hp, ha'] at ha
      rw [hb'] at hb
      cases ha; cases hb; exact hc
  · intro a b ha hb
    cases B with
    | nil => simp at hb
    | cons q B' =>
      have hq : q ≠ [] := hne q (by simp)
      have hrq : SliceBnd cut r q := adjAll_mid A B' (by simpa using hadj)
      obtain ⟨a', b', ha', hb', hc⟩ := hrq
      rw [head?_flatten_cons hq, hb'] at hb
      rw [ha'] at ha
      cases ha; cases hb; exact hc

/-! ## 区切りの長さの最大 -/

/-- 区切りの長さの最大（空なら 0）。`best = r.size if r.size > best` を左から畳み込んだもの。 -/
def maxLen (L : List (List Value)) : Nat := L.foldl (fun b r => max b r.length) 0

theorem foldl_max_ge (L : List (List Value)) (b : Nat) : b ≤ L.foldl (fun b r => max b r.length) b := by
  induction L generalizing b with
  | nil => simp
  | cons r L ih => simp only [List.foldl_cons]; exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

theorem foldl_max_le_of_mem (L : List (List Value)) (b : Nat) : ∀ r ∈ L, r.length ≤ L.foldl (fun b r => max b r.length) b := by
  induction L generalizing b with
  | nil => simp
  | cons r L ih =>
    intro r' hr'
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hr' with rfl | hr'
    · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge _ _)
    · exact ih _ r' hr'

theorem foldl_max_eq (L : List (List Value)) (b : Nat) :
    L.foldl (fun b r => max b r.length) b = b ∨ ∃ r ∈ L, L.foldl (fun b r => max b r.length) b = r.length := by
  induction L generalizing b with
  | nil => simp
  | cons r L ih =>
    simp only [List.foldl_cons]
    rcases ih (max b r.length) with h | ⟨r', hr', h⟩
    · rw [h]
      rcases Nat.le_total b r.length with hb | hb
      · right; exact ⟨r, by simp, Nat.max_eq_right hb⟩
      · left; exact Nat.max_eq_left hb
    · right; exact ⟨r', by simp [hr'], h⟩

/-- どの区切りも最大より長くない。 -/
theorem le_maxLen (L : List (List Value)) : ∀ r ∈ L, r.length ≤ maxLen L := foldl_max_le_of_mem L 0

/-- 空でなければ、最大はどれかの区切りの長さ。 -/
theorem maxLen_mem (L : List (List Value)) (h : L ≠ []) : ∃ r ∈ L, maxLen L = r.length := by
  rcases foldl_max_eq L 0 with h0 | h1
  · cases L with
    | nil => exact absurd rfl h
    | cons r L => exact ⟨r, by simp, by
        have := foldl_max_le_of_mem (r :: L) 0 r (by simp); simp only [maxLen] at h0 ⊢; omega⟩
  · exact h1

theorem maxLen_take_succ (L : List (List Value)) (i : Nat) (hi : i < L.length) :
    maxLen (L.take (i + 1)) = max (maxLen (L.take i)) L[i].length := by
  simp only [maxLen]; rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]; rfl

theorem maxLen_nil : maxLen [] = 0 := rfl

end SpinelSem
