import SpinelSem.ChunkModel
import SpinelSem.SliceRunLemmas

/-!
# `chunk` の区切りの中身の性質

docs/decisions/2026-12-04-yield-protocol.md。`ChunkModel.lean` の区切りのモデル（`chunkRuns`・`chunkRunsK`）について、区切りの
中身の性質を示す。どれも要素の列の上の関数の性質で、意味論の評価によらない（`chunk_while`・`slice_when` の `SliceRunLemmas.lean` に
あたる）。段階63・64・70・72・74・76 の補題のファイルに分かれていたものを1つに集めた。Ruby のコードの仕様では、`chunk` の
Enumerator の一般の仕様（`ChunkEachLemmas.lean` など）が渡す・返す区切りの列について、その中身を言うのに使う。

| 性質 | キーがふつう（`chunkRuns`） | 特別なキーも扱う（`chunkRunsK`） |
| --- | --- | --- |
| 区切りをつなぐと元の要素の列（特別なキーでは、捨てなかった要素の列） | `chunkRuns_flatten`・`chunkRuns_sum_length` | `chunkRunsK_flatten` |
| どの区切りも空でない | `chunkRuns_ne_nil` | `chunkRunsK_ne_nil` |
| 区切りの中の要素は、その区切りのキーを返した要素 | `chunkRuns_mem_pair` | `chunkRunsK_mem` |
| 区切りの数は要素の数以下 | `chunkRuns_length_le`（`ChunkModel.lean`） | `chunkRunsK_length_le`・`chunkAccK_length_le` |
| となりの区切りのキーは違う | `chunkRuns_keys_adj` | 成り立たない（捨てた要素をはさむと同じキーが並ぶ） |
| 区切りのキーは、どれかの要素のキー | `chunkRuns_key_mem` | （`chunkRunsK_mem` と `chunkRunsK_ne_nil` から従う） |
| 区切りのキーは nil・`:_separator` でない | （キーがふつうなら明らか） | `chunkRunsK_key_not_drop` |
| `:_alone` の区切りは要素1つ | （同上） | `chunkRunsK_alone` |

どの性質も、途中の状態 `ChunkSt` についての不変条件（`ChunkNe`・`ChunkKeys`・`ChunkOkK` など）が手順 `chunkStep`・`chunkStepK` で
保たれることから出る。
-/

namespace SpinelSem

/-! ## キーがふつうのとき（`chunkRuns`） -/

/-- 途中の状態の区切りの要素をつないだもの。 -/
def chunkFlat (st : ChunkSt) : List Value := ((st.2 ++ st.1.toList).map (·.2)).flatten

theorem chunkStep_flat (st : ChunkSt) (kx : Value × Value) : chunkFlat (chunkStep st kx) = chunkFlat st ++ [kx.2] := by
  obtain ⟨cur, acc⟩ := st
  obtain ⟨k, x⟩ := kx
  cases cur with
  | none => simp [chunkStep, chunkFlat]
  | some ws =>
    obtain ⟨w, s⟩ := ws
    by_cases h : w = k <;> simp [chunkStep, chunkFlat, h]

theorem foldl_chunkStep_flat (l : List (Value × Value)) (st : ChunkSt) :
    chunkFlat (l.foldl chunkStep st) = chunkFlat st ++ l.map (·.2) := by
  induction l generalizing st with
  | nil => simp
  | cons kx l ih => simp [List.foldl, ih, chunkStep_flat]

/-- **区切りをつなぐと元の要素の列**。 -/
theorem chunkRuns_flatten (kxs : List (Value × Value)) :
    ((chunkRuns kxs).map (·.2)).flatten = kxs.map (·.2) := by
  have := foldl_chunkStep_flat kxs (none, [])
  simpa [chunkFlat, chunkAcc, chunkRuns] using this

/-- 区切りの長さの和は要素の数。 -/
theorem chunkRuns_sum_length (kxs : List (Value × Value)) :
    ((chunkRuns kxs).map (·.2.length)).sum = kxs.length := by
  have h := congrArg List.length (chunkRuns_flatten kxs)
  rw [List.length_flatten] at h
  simpa [Function.comp_def] using h

/-- 途中の状態のどの区切りも空でない。 -/
def ChunkNe (st : ChunkSt) : Prop := ∀ r ∈ st.2 ++ st.1.toList, r.2 ≠ []

theorem chunkStep_ne {st : ChunkSt} (h : ChunkNe st) (kx : Value × Value) : ChunkNe (chunkStep st kx) := by
  obtain ⟨cur, acc⟩ := st
  obtain ⟨k, x⟩ := kx
  cases cur with
  | none =>
    intro r hr
    simp [chunkStep] at hr
    rcases hr with hr | rfl
    · exact h r (by simp [hr])
    · simp
  | some ws =>
    obtain ⟨w, s⟩ := ws
    by_cases hw : w = k
    · intro r hr
      simp [chunkStep, hw] at hr
      rcases hr with hr | rfl
      · exact h r (by simp [hr])
      · simp
    · intro r hr
      simp [chunkStep, hw] at hr
      rcases hr with hr | rfl | rfl
      · exact h r (by simp [hr])
      · exact h _ (by simp)
      · simp

/-- **どの区切りも空でない**。 -/
theorem chunkRuns_ne_nil (kxs : List (Value × Value)) : ∀ r ∈ chunkRuns kxs, r.2 ≠ [] := by
  have : ∀ (l : List (Value × Value)) st, ChunkNe st → ChunkNe (l.foldl chunkStep st) := by
    intro l
    induction l with
    | nil => intro st h; exact h
    | cons kx l ih => intro st h; exact ih _ (chunkStep_ne h kx)
  have h := this kxs (none, []) (by intro r hr; simp at hr)
  intro r hr
  exact h r (by simpa [chunkRuns, chunkAcc] using hr)

/-- 途中の状態のキーの並びは、となりどうしで違う（ためている区切りがなければ、渡し終えた区切りもない）。 -/
def ChunkKeys (st : ChunkSt) : Prop := AdjAll (· ≠ ·) ((st.2 ++ st.1.toList).map (·.1)) ∧ (st.1 = none → st.2 = [])

theorem chunkStep_keys {st : ChunkSt} (h : ChunkKeys st) (kx : Value × Value) : ChunkKeys (chunkStep st kx) := by
  obtain ⟨cur, acc⟩ := st
  obtain ⟨k, x⟩ := kx
  obtain ⟨hadj, hnone⟩ := h
  cases cur with
  | none =>
    have hacc : acc = [] := hnone rfl
    subst hacc
    simp [ChunkKeys, chunkStep]
  | some ws =>
    obtain ⟨w, s⟩ := ws
    by_cases hw : w = k
    · subst hw
      simpa [ChunkKeys, chunkStep] using hadj
    · simp only [ChunkKeys, chunkStep, hw, ite_false]
      refine ⟨?_, by simp⟩
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.singleton_append] at hadj ⊢
      rw [show acc.map (·.1) ++ w :: [k] = (acc.map (·.1) ++ [w]) ++ [k] by simp, adjAll_concat]
      refine ⟨by simpa using hadj, ?_⟩
      intro v hv
      simp at hv
      subst hv; exact hw

/-- **となりの区切りのキーは違う**（`chunk` は同じキーが続くところをまとめる）。 -/
theorem chunkRuns_keys_adj (kxs : List (Value × Value)) : AdjAll (· ≠ ·) ((chunkRuns kxs).map (·.1)) := by
  have : ∀ (l : List (Value × Value)) st, ChunkKeys st → ChunkKeys (l.foldl chunkStep st) := by
    intro l
    induction l with
    | nil => intro st h; exact h
    | cons kx l ih => intro st h; exact ih _ (chunkStep_keys h kx)
  have h := (this kxs (none, []) (by simp [ChunkKeys])).1
  simpa [chunkRuns, chunkAcc] using h

/-- 途中の状態のどの区切りのキーも、どれかの要素のキー。 -/
def ChunkKeyMem (kxs : List (Value × Value)) (st : ChunkSt) : Prop := ∀ r ∈ st.2 ++ st.1.toList, r.1 ∈ kxs.map (·.1)

theorem chunkStep_keyMem {kxs : List (Value × Value)} {st : ChunkSt} (h : ChunkKeyMem kxs st) {kx : Value × Value}
    (hkx : kx ∈ kxs) : ChunkKeyMem kxs (chunkStep st kx) := by
  obtain ⟨cur, acc⟩ := st
  obtain ⟨k, x⟩ := kx
  have hk : k ∈ kxs.map (·.1) := List.mem_map.2 ⟨(k, x), hkx, rfl⟩
  cases cur with
  | none =>
    intro r hr
    simp [chunkStep] at hr
    rcases hr with hr | rfl
    · exact h r (by simp [hr])
    · exact hk
  | some ws =>
    obtain ⟨w, s⟩ := ws
    by_cases hw : w = k
    · intro r hr
      simp [chunkStep, hw] at hr
      rcases hr with hr | rfl
      · exact h r (by simp [hr])
      · exact hk
    · intro r hr
      simp [chunkStep, hw] at hr
      rcases hr with hr | rfl | rfl
      · exact h r (by simp [hr])
      · exact h _ (by simp)
      · exact hk

/-- **区切りのキーは、どれかの要素のキー**。 -/
theorem chunkRuns_key_mem (kxs : List (Value × Value)) : ∀ r ∈ chunkRuns kxs, r.1 ∈ kxs.map (·.1) := by
  have : ∀ (l : List (Value × Value)), (∀ kx ∈ l, kx ∈ kxs) → ∀ st, ChunkKeyMem kxs st →
      ChunkKeyMem kxs (l.foldl chunkStep st) := by
    intro l
    induction l with
    | nil => intro _ st h; exact h
    | cons kx l ih =>
      intro hl st h
      exact ih (fun y hy => hl y (by simp [hy])) _ (chunkStep_keyMem h (hl kx (by simp)))
  have h := this kxs (fun _ h => h) (none, []) (by intro r hr; simp at hr)
  intro r hr
  exact h r (by simpa [chunkRuns, chunkAcc] using hr)

/-- 途中の状態のどの区切りの要素も、その区切りのキーと組で元の列にある。 -/
def ChunkPairMem (kxs : List (Value × Value)) (st : ChunkSt) : Prop :=
  ∀ r ∈ st.2 ++ st.1.toList, ∀ x ∈ r.2, (r.1, x) ∈ kxs

theorem chunkStep_pairMem {kxs : List (Value × Value)} {st : ChunkSt} (h : ChunkPairMem kxs st) {kx : Value × Value}
    (hkx : kx ∈ kxs) : ChunkPairMem kxs (chunkStep st kx) := by
  obtain ⟨cur, acc⟩ := st
  obtain ⟨k, x⟩ := kx
  cases cur with
  | none =>
    intro r hr y hy
    simp [chunkStep] at hr
    rcases hr with hr | rfl
    · exact h r (by simp [hr]) y hy
    · simp at hy; subst hy; exact hkx
  | some ws =>
    obtain ⟨w, s⟩ := ws
    by_cases hw : w = k
    · subst hw
      intro r hr y hy
      simp [chunkStep] at hr
      rcases hr with hr | rfl
      · exact h r (by simp [hr]) y hy
      · simp at hy
        rcases hy with hy | rfl
        · exact h (w, s) (by simp) y hy
        · exact hkx
    · intro r hr y hy
      simp [chunkStep, hw] at hr
      rcases hr with hr | rfl | rfl
      · exact h r (by simp [hr]) y hy
      · exact h _ (by simp) y hy
      · simp at hy; subst hy; exact hkx

/-- **区切りの要素は、その区切りのキーと組で元の列にある**（区切りの中の要素はどれも区切りのキーを持つ）。 -/
theorem chunkRuns_mem_pair (kxs : List (Value × Value)) : ∀ r ∈ chunkRuns kxs, ∀ x ∈ r.2, (r.1, x) ∈ kxs := by
  have : ∀ (l : List (Value × Value)), (∀ kx ∈ l, kx ∈ kxs) → ∀ st, ChunkPairMem kxs st →
      ChunkPairMem kxs (l.foldl chunkStep st) := by
    intro l
    induction l with
    | nil => intro _ st h; exact h
    | cons kx l ih =>
      intro hl st h
      exact ih (fun y hy => hl y (by simp [hy])) _ (chunkStep_pairMem h (hl kx (by simp)))
  have h := this kxs (fun _ h => h) (none, []) (by intro r hr; simp at hr)
  intro r hr
  exact h r (by simpa [chunkRuns, chunkAcc] using hr)

/-! ## 特別なキーも扱うとき（`chunkRunsK`） -/

theorem chunkStepK_flat (st : ChunkSt) (kx : Value × Value) :
    chunkFlat (chunkStepK st kx) = chunkFlat st ++ (if DropKey kx.1 then [] else [kx.2]) := by
  obtain ⟨cur, acc⟩ := st
  obtain ⟨k, x⟩ := kx
  by_cases hd : DropKey k
  · simp [chunkStepK, hd, chunkFlat]
  by_cases ha : k = .sym "_alone"
  · subst ha; simp [chunkStepK, hd, chunkFlat]
  · simp only [chunkStepK, hd, ha, ite_false]
    simpa using chunkStep_flat (cur, acc) (k, x)

theorem foldl_chunkStepK_flat (l : List (Value × Value)) (st : ChunkSt) :
    chunkFlat (l.foldl chunkStepK st) = chunkFlat st ++ (l.filter (fun kx => !decide (DropKey kx.1))).map (·.2) := by
  induction l generalizing st with
  | nil => simp
  | cons kx l ih =>
    simp only [List.foldl, ih, chunkStepK_flat]
    by_cases hd : DropKey kx.1 <;> simp [hd]

/-- **区切りをつなぐと、捨てなかった要素の列**（キーが nil・`:_separator` の要素だけが消える）。 -/
theorem chunkRunsK_flatten (kxs : List (Value × Value)) :
    ((chunkRunsK kxs).map (·.2)).flatten = (kxs.filter (fun kx => !decide (DropKey kx.1))).map (·.2) := by
  have := foldl_chunkStepK_flat kxs (none, [])
  simpa [chunkFlat, chunkAccK, chunkRunsK] using this

/-- 途中の状態の区切りの性質: キーは nil・`:_separator` でなく、中身は空でなく、`:_alone` の区切りは要素1つ。
ためている区切りのキーは `:_alone` でない。 -/
def ChunkOkK (st : ChunkSt) : Prop :=
  (∀ r ∈ st.2, ¬ DropKey r.1 ∧ r.2 ≠ [] ∧ (r.1 = .sym "_alone" → r.2.length = 1)) ∧
  (∀ r ∈ st.1, ¬ DropKey r.1 ∧ r.2 ≠ [] ∧ r.1 ≠ .sym "_alone")

theorem chunkStepK_ok {st : ChunkSt} (h : ChunkOkK st) (kx : Value × Value) : ChunkOkK (chunkStepK st kx) := by
  obtain ⟨cur, acc⟩ := st
  obtain ⟨k, x⟩ := kx
  obtain ⟨hacc, hcur⟩ := h
  have hcur' : ∀ r ∈ cur.toList, ¬ DropKey r.1 ∧ r.2 ≠ [] ∧ (r.1 = .sym "_alone" → r.2.length = 1) := by
    intro r hr
    have := hcur r (by simpa using hr)
    exact ⟨this.1, this.2.1, fun h' => absurd h' this.2.2⟩
  by_cases hd : DropKey k
  · simp only [chunkStepK, hd, ite_true]
    refine ⟨?_, by simp⟩
    intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · exact hacc r hr
    · exact hcur' r hr
  by_cases ha : k = .sym "_alone"
  · subst ha
    simp only [chunkStepK, hd, ite_false, ite_true]
    refine ⟨?_, by simp⟩
    intro r hr
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with (hr | hr) | rfl
    · exact hacc r hr
    · exact hcur' r hr
    · simp [DropKey]
  · simp only [chunkStepK, hd, ha, ite_false]
    cases cur with
    | none =>
      refine ⟨hacc, ?_⟩
      intro r hr
      simp [chunkStep] at hr
      subst hr
      exact ⟨hd, by simp, ha⟩
    | some ws =>
      obtain ⟨w, s⟩ := ws
      have hws := hcur (w, s) rfl
      by_cases hw : w = k
      · simp only [chunkStep, hw, ite_true]
        refine ⟨hacc, ?_⟩
        intro r hr
        simp at hr
        subst hr
        exact ⟨hd, by simp, ha⟩
      · simp only [chunkStep, hw, ite_false]
        refine ⟨?_, ?_⟩
        · intro r hr
          rcases List.mem_append.1 hr with hr | hr
          · exact hacc r hr
          · simp at hr; subst hr; exact ⟨hws.1, hws.2.1, fun h' => absurd h' hws.2.2⟩
        · intro r hr
          simp at hr
          subst hr
          exact ⟨hd, by simp, ha⟩

theorem chunkRunsK_ok (kxs : List (Value × Value)) :
    ∀ r ∈ chunkRunsK kxs, ¬ DropKey r.1 ∧ r.2 ≠ [] ∧ (r.1 = .sym "_alone" → r.2.length = 1) := by
  have : ∀ (l : List (Value × Value)) st, ChunkOkK st → ChunkOkK (l.foldl chunkStepK st) := by
    intro l
    induction l with
    | nil => intro st h; exact h
    | cons kx l ih => intro st h; exact ih _ (chunkStepK_ok h kx)
  obtain ⟨h1, h2⟩ := this kxs (none, []) ⟨by simp, by simp⟩
  intro r hr
  rcases List.mem_append.1 hr with hr | hr
  · exact h1 r hr
  · have := h2 r (by simpa [chunkAccK] using hr)
    exact ⟨this.1, this.2.1, fun h' => absurd h' this.2.2⟩

/-- **区切りのキーは nil にも `:_separator` にもならない**。 -/
theorem chunkRunsK_key_not_drop (kxs : List (Value × Value)) : ∀ r ∈ chunkRunsK kxs, r.1 ≠ .nil ∧ r.1 ≠ .sym "_separator" :=
  fun r hr => by have := (chunkRunsK_ok kxs r hr).1; simp only [DropKey, not_or] at this; exact this

/-- **どの区切りも空でない**。 -/
theorem chunkRunsK_ne_nil (kxs : List (Value × Value)) : ∀ r ∈ chunkRunsK kxs, r.2 ≠ [] :=
  fun r hr => (chunkRunsK_ok kxs r hr).2.1

/-- **`:_alone` の区切りは要素1つ**。 -/
theorem chunkRunsK_alone (kxs : List (Value × Value)) : ∀ r ∈ chunkRunsK kxs, r.1 = .sym "_alone" → r.2.length = 1 :=
  fun r hr => (chunkRunsK_ok kxs r hr).2.2

/-- 途中の状態のどの区切りも、中の要素とキーの組が `S` に入っている。 -/
def ChunkMemK (S : List (Value × Value)) (st : ChunkSt) : Prop :=
  ∀ r ∈ st.2 ++ st.1.toList, ∀ x ∈ r.2, (r.1, x) ∈ S

theorem chunkStepK_mem {S : List (Value × Value)} {st : ChunkSt} (h : ChunkMemK S st) {kx : Value × Value} (hk : kx ∈ S) :
    ChunkMemK S (chunkStepK st kx) := by
  obtain ⟨cur, acc⟩ := st
  obtain ⟨k, x⟩ := kx
  by_cases hd : DropKey k
  · simp only [chunkStepK, hd, ite_true]
    intro r hr
    exact h r (by simpa using hr)
  by_cases ha : k = .sym "_alone"
  · subst ha
    simp only [chunkStepK, hd, ite_false, ite_true]
    intro r hr y hy
    simp only [Option.toList_none, List.append_nil, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact h r (by simpa using hr) y hy
    · simp at hy; subst hy; exact hk
  · simp only [chunkStepK, hd, ha, ite_false]
    cases cur with
    | none =>
      intro r hr y hy
      simp [chunkStep] at hr
      rcases hr with hr | rfl
      · exact h r (by simp [hr]) y hy
      · simp at hy; subst hy; exact hk
    | some ws =>
      obtain ⟨w, s⟩ := ws
      by_cases hw : w = k
      · subst hw
        simp only [chunkStep, ite_true]
        intro r hr y hy
        simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | rfl
        · exact h r (by simp [hr]) y hy
        · simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact h (w, s) (by simp) y hy
          · exact hk
      · simp only [chunkStep, hw, ite_false]
        intro r hr y hy
        simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hr
        rcases hr with (hr | rfl) | rfl
        · exact h r (by simp [hr]) y hy
        · exact h (w, s) (by simp) y hy
        · simp at hy; subst hy; exact hk

/-- **区切りの中の要素は、その区切りのキーを返した要素**: `chunkRunsK kxs` のどの区切り `r` の中のどの要素 `x` も、組 `(r.1, x)` が
`kxs` に入っている。 -/
theorem chunkRunsK_mem (kxs : List (Value × Value)) : ∀ r ∈ chunkRunsK kxs, ∀ x ∈ r.2, (r.1, x) ∈ kxs := by
  have : ∀ (l : List (Value × Value)) st, (∀ kx ∈ l, kx ∈ kxs) → ChunkMemK kxs st → ChunkMemK kxs (l.foldl chunkStepK st) := by
    intro l
    induction l with
    | nil => intro st _ h; exact h
    | cons kx l ih =>
      intro st hl h
      exact ih _ (fun y hy => hl y (by simp [hy])) (chunkStepK_mem h (hl kx (by simp)))
  exact this kxs (none, []) (fun _ h => h) (by intro r hr; simp at hr)

theorem length_le_flatten_of_ne_nil {α β : Type} :
    ∀ (l : List (α × List β)), (∀ r ∈ l, r.2 ≠ []) → l.length ≤ (l.map (·.2)).flatten.length
  | [], _ => by simp
  | r :: l, h => by
    have h1 : r.2 ≠ [] := h r (by simp)
    have := length_le_flatten_of_ne_nil l (fun x hx => h x (by simp [hx]))
    have h2 : 0 < r.2.length := List.length_pos_iff.2 h1
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    omega

/-- **区切りの数は要素の数以下**。 -/
theorem chunkRunsK_length_le (kxs : List (Value × Value)) : (chunkRunsK kxs).length ≤ kxs.length := by
  have h := length_le_flatten_of_ne_nil _ (chunkRunsK_ne_nil kxs)
  rw [chunkRunsK_flatten] at h
  have : ((kxs.filter (fun kx => !decide (DropKey kx.1))).map (·.2)).length ≤ kxs.length := by
    simp only [List.length_map]; exact List.length_filter_le _ _
  omega

/-- 閉じた区切りの数は、キーを求めた要素の数以下。 -/
theorem chunkAccK_length_le (kxs : List (Value × Value)) : (chunkAccK kxs).2.length ≤ kxs.length := by
  have h := chunkRunsK_length_le kxs
  simp only [chunkRunsK, List.length_append] at h
  omega

end SpinelSem
