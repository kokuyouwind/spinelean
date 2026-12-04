import SpinelSem.Eval

/-!
# `chunk` の区切りのモデル

docs/decisions/2026-12-04-yield-protocol.md。`xs.chunk { |x| key }` がどう区切るかを、意味論の評価とは切り離して、キーと要素の組の
列 `kxs : List (Value × Value)` の上の関数として書いたもの（CRuby の enum.c の `chunk_ii` の手順）。段階60・70・73 の補題の
ファイルに分かれていた定義を1つに集めた。評価器がこのモデルどおりに動くことは `ChunkPLemmas.lean` が示す。

- 途中の状態 `ChunkSt`: ためている区切り（キーと要素。なければ `none`）と、閉じた区切りの列
- キーの種類
  - `PlainKey`: Integer・true / false・String
  - `NormKey`: ふつうのキー。`PlainKey` と、`_` で始まらない Symbol（`OrdSym`）。同じキー（`==`）が続くあいだ同じ区切りに入る
  - `ChunkKey`: ブロックが返してよい値。`NormKey` と、特別な値 nil・`:_separator`（要素を捨てる。`DropKey`）・`:_alone`
    （その要素だけの区切りを作る）
  - `ReservedSym`: 予約された Symbol の名前（`_` で始まり、`_alone`・`_separator` でない）。キーにすると RuntimeError
- 手順と区切り
  - `chunkStep`・`chunkAcc`・`chunkRuns`: キーがすべてふつうのときの手順（段階60）
  - `chunkStepK`・`chunkAccK`・`chunkRunsK`: 特別なキーも扱う手順（段階70）。キーがすべてふつうなら上と同じ
    （`chunkRunsK_eq_of_norm`・`chunkRunsK_zip_of_plain`）
- 先頭 `i` 個を見たあとの状態: 閉じた区切りは全体の区切りの先頭にある（`chunkAcc_take_prefix`・`chunkAccK_take_prefix`・
  `chunkAccK_take_acc_prefix`）、要素1つぶん進めた状態（`chunkAcc_take_succ`・`chunkAccK_take_succ`）
- 区切りの数は要素の数以下（`chunkRuns_length_le`）
-/

namespace SpinelSem

/-! ## 途中の状態と、キーがすべてふつうのときの手順 -/

/-- `chunk` の途中の状態: ためている区切り（キーと要素）と、渡し終えた区切り。 -/
abbrev ChunkSt := Option (Value × List Value) × List (Value × List Value)

/-- 要素1つぶん（キー `k` と要素 `x`）進める（`chunk_ii` の、特別なキーでない場合）。 -/
def chunkStep : ChunkSt → Value × Value → ChunkSt
  | (none, acc), (k, x) => (some (k, [x]), acc)
  | (some (w, s), acc), (k, x) => if w = k then (some (w, s ++ [x]), acc) else (some (k, [x]), acc ++ [(w, s)])

def chunkAcc (kxs : List (Value × Value)) : ChunkSt := kxs.foldl chunkStep (none, [])

/-- **`chunk` の区切り**（モデル）: キーと要素の組の列から、同じキーが続く区切り（キーと要素の列）の列。 -/
def chunkRuns (kxs : List (Value × Value)) : List (Value × List Value) := (chunkAcc kxs).2 ++ (chunkAcc kxs).1.toList

theorem chunkStep_acc (st : ChunkSt) (kx : Value × Value) : ∃ more, (chunkStep st kx).2 = st.2 ++ more := by
  obtain ⟨cur, acc⟩ := st
  cases cur with
  | none => exact ⟨[], by simp [chunkStep]⟩
  | some ws =>
    obtain ⟨w, s⟩ := ws
    by_cases h : w = kx.1
    · exact ⟨[], by simp [chunkStep, h]⟩
    · exact ⟨[(w, s)], by simp [chunkStep, h]⟩

theorem foldl_chunkStep_acc (l : List (Value × Value)) (st : ChunkSt) :
    ∃ more, (l.foldl chunkStep st).2 = st.2 ++ more := by
  induction l generalizing st with
  | nil => exact ⟨[], by simp⟩
  | cons kx l ih =>
    obtain ⟨m1, h1⟩ := chunkStep_acc st kx
    obtain ⟨m2, h2⟩ := ih (chunkStep st kx)
    exact ⟨m1 ++ m2, by simp [List.foldl, h2, h1]⟩

/-- 先頭 `i` 個で渡し終えた区切りは、全体の区切りの先頭にある。 -/
theorem chunkAcc_take_prefix (kxs : List (Value × Value)) (i : Nat) :
    ∃ rest, chunkRuns kxs = (chunkAcc (kxs.take i)).2 ++ rest := by
  obtain ⟨m, hm⟩ := foldl_chunkStep_acc (kxs.drop i) (chunkAcc (kxs.take i))
  refine ⟨m ++ (chunkAcc kxs).1.toList, ?_⟩
  have : chunkAcc kxs = (kxs.drop i).foldl chunkStep (chunkAcc (kxs.take i)) := by
    simp only [chunkAcc]; rw [← List.foldl_append, List.take_append_drop]
  simp [chunkRuns, this, hm]

theorem chunkAcc_take_succ (kxs : List (Value × Value)) (i : Nat) (hi : i < kxs.length) :
    chunkAcc (kxs.take (i + 1)) = chunkStep (chunkAcc (kxs.take i)) kxs[i] := by
  simp only [chunkAcc]; rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]; rfl

def chunkSize (st : ChunkSt) : Nat := st.2.length + st.1.toList.length

theorem chunkStep_size (st : ChunkSt) (kx : Value × Value) : chunkSize (chunkStep st kx) ≤ chunkSize st + 1 := by
  obtain ⟨cur, acc⟩ := st
  cases cur with
  | none => simp [chunkStep, chunkSize]
  | some ws =>
    obtain ⟨w, s⟩ := ws
    by_cases h : w = kx.1
    · simp [chunkStep, chunkSize, h]
    · simp [chunkStep, chunkSize, h]

theorem foldl_chunkStep_size (l : List (Value × Value)) (st : ChunkSt) :
    chunkSize (l.foldl chunkStep st) ≤ chunkSize st + l.length := by
  induction l generalizing st with
  | nil => simp
  | cons kx l ih =>
    have h1 := chunkStep_size st kx
    have h2 := ih (chunkStep st kx)
    simp only [List.foldl, List.length_cons]; omega

/-- 区切りの数は要素の数以下。 -/
theorem chunkRuns_length_le (kxs : List (Value × Value)) : (chunkRuns kxs).length ≤ kxs.length := by
  have := foldl_chunkStep_size kxs (none, [])
  simpa [chunkRuns, chunkAcc, chunkSize] using this

/-! ## キーの種類 -/

/-- `chunk` のキーにする値（Integer・true / false・String）。`==` は値の等しさで、nil でも Symbol でもない。 -/
def PlainKey (v : Value) : Prop := (∃ n, v = .int n) ∨ (∃ b, v = .bool b) ∨ (∃ s, v = .str s)

theorem plainKey_notRef {v : Value} (hv : PlainKey v) : ∀ d y, v ≠ .ref d y := by
  rcases hv with ⟨n, rfl⟩ | ⟨b, rfl⟩ | ⟨s, rfl⟩ <;> intro d y h <;> cases h

/-- ふつうの Symbol の名前（`_` で始まらない）。 -/
def OrdSym (s : String) : Prop := s.toList.head? ≠ some '_'

/-- `chunk` のふつうのキー: Integer・true / false・String（`PlainKey`）と、`_` で始まらない Symbol。`==` は値の等しさ。 -/
def NormKey (v : Value) : Prop := PlainKey v ∨ ∃ s, v = .sym s ∧ OrdSym s

/-- `chunk` のブロックが返してよい値: ふつうのキーと、特別な値 nil・`:_separator`・`:_alone`。
（ほかの `_` で始まる Symbol は RuntimeError になるので含めない。） -/
def ChunkKey (v : Value) : Prop := NormKey v ∨ v = .nil ∨ v = .sym "_separator" ∨ v = .sym "_alone"

theorem PlainKey.norm {v : Value} (h : PlainKey v) : NormKey v := .inl h

theorem NormKey.chunkKey {v : Value} (h : NormKey v) : ChunkKey v := .inl h

/-- 要素を捨てるキー（nil か `:_separator`）か。 -/
def DropKey (k : Value) : Prop := k = .nil ∨ k = .sym "_separator"

instance (k : Value) : Decidable (DropKey k) := by unfold DropKey; infer_instance

/-- 予約された Symbol の名前: `_` で始まり、`_alone`・`_separator` でないもの（`chunk` のキーにすると RuntimeError）。 -/
def ReservedSym (s : String) : Prop := s.toList.head? = some '_' ∧ s ≠ "_alone" ∧ s ≠ "_separator"

theorem normKey_not_drop {k : Value} (h : NormKey k) : ¬ DropKey k := by
  rcases h with (⟨n, rfl⟩ | ⟨b, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl, hs⟩ <;> simp [DropKey]
  rintro rfl; exact hs (by decide)

theorem normKey_ne_alone {k : Value} (h : NormKey k) : k ≠ .sym "_alone" := by
  rcases h with (⟨n, rfl⟩ | ⟨b, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl, hs⟩ <;> simp
  rintro rfl; exact hs (by decide)

theorem normKey_ne_sep {k : Value} (h : NormKey k) : k ≠ .sym "_separator" := fun he => normKey_not_drop h (.inr he)

theorem normKey_notRef {v : Value} (hv : NormKey v) : ∀ d y, v ≠ .ref d y := by
  rcases hv with hp | ⟨s, rfl, -⟩
  · exact plainKey_notRef hp
  · intro d y h; cases h

/-! ## 特別なキーも扱う手順 -/

/-- 要素1つぶん進める（`chunk_ii` の手順。特別なキーも扱う）。 -/
def chunkStepK : ChunkSt → Value × Value → ChunkSt
  | (cur, acc), (k, x) =>
    if DropKey k then (none, acc ++ cur.toList)
    else if k = .sym "_alone" then (none, acc ++ cur.toList ++ [(.sym "_alone", [x])])
    else chunkStep (cur, acc) (k, x)

def chunkAccK (kxs : List (Value × Value)) : ChunkSt := kxs.foldl chunkStepK (none, [])

/-- **`chunk` の区切り**（特別なキーを含むモデル）: キーと要素の組の列から、区切り（キーと要素の列）の列。 -/
def chunkRunsK (kxs : List (Value × Value)) : List (Value × List Value) := (chunkAccK kxs).2 ++ (chunkAccK kxs).1.toList

theorem chunkStepK_norm (st : ChunkSt) {k x : Value} (h : NormKey k) : chunkStepK st (k, x) = chunkStep st (k, x) := by
  obtain ⟨cur, acc⟩ := st
  simp [chunkStepK, normKey_not_drop h, normKey_ne_alone h]

/-- キーがすべてふつうなら、段階60 の区切りのモデル `chunkRuns` と同じ。 -/
theorem chunkRunsK_eq_of_norm {kxs : List (Value × Value)} (h : ∀ kx ∈ kxs, NormKey kx.1) : chunkRunsK kxs = chunkRuns kxs := by
  have : ∀ (l : List (Value × Value)) (st : ChunkSt), (∀ kx ∈ l, NormKey kx.1) → l.foldl chunkStepK st = l.foldl chunkStep st := by
    intro l
    induction l with
    | nil => intro st _; rfl
    | cons kx l ih =>
      intro st hl
      obtain ⟨k, x⟩ := kx
      simp only [List.foldl]
      rw [chunkStepK_norm st (hl (k, x) (by simp)), ih _ (fun y hy => hl y (by simp [hy]))]
  simp [chunkRunsK, chunkRuns, chunkAccK, chunkAcc, this kxs _ h]

/-- キーがすべて `PlainKey` なら、特別なキーを扱う手順の区切りは段階60 の区切りと同じ。 -/
theorem chunkRunsK_zip_of_plain {ks ys : List Value} (hplain : ∀ v ∈ ks, PlainKey v) :
    chunkRunsK (ks.zip ys) = chunkRuns (ks.zip ys) :=
  chunkRunsK_eq_of_norm (fun _ hkx => (hplain _ (List.of_mem_zip hkx).1).norm)

theorem chunkStepK_acc (st : ChunkSt) (kx : Value × Value) : ∃ more, (chunkStepK st kx).2 = st.2 ++ more := by
  obtain ⟨cur, acc⟩ := st
  obtain ⟨k, x⟩ := kx
  by_cases hd : DropKey k
  · exact ⟨cur.toList, by simp [chunkStepK, hd]⟩
  by_cases ha : k = .sym "_alone"
  · subst ha; exact ⟨cur.toList ++ [(.sym "_alone", [x])], by simp only [chunkStepK, hd, ite_false, ite_true]; simp⟩
  simp only [chunkStepK, hd, ha, ite_false]
  exact chunkStep_acc _ _

theorem foldl_chunkStepK_acc (l : List (Value × Value)) (st : ChunkSt) :
    ∃ more, (l.foldl chunkStepK st).2 = st.2 ++ more := by
  induction l generalizing st with
  | nil => exact ⟨[], by simp⟩
  | cons kx l ih =>
    obtain ⟨m1, h1⟩ := chunkStepK_acc st kx
    obtain ⟨m2, h2⟩ := ih (chunkStepK st kx)
    exact ⟨m1 ++ m2, by simp [List.foldl, h2, h1]⟩

/-- 先頭 `i` 個で渡し終えた区切りは、全体の区切りの先頭にある。 -/
theorem chunkAccK_take_prefix (kxs : List (Value × Value)) (i : Nat) :
    ∃ rest, chunkRunsK kxs = (chunkAccK (kxs.take i)).2 ++ rest := by
  obtain ⟨m, hm⟩ := foldl_chunkStepK_acc (kxs.drop i) (chunkAccK (kxs.take i))
  refine ⟨m ++ (chunkAccK kxs).1.toList, ?_⟩
  have : chunkAccK kxs = (kxs.drop i).foldl chunkStepK (chunkAccK (kxs.take i)) := by
    simp only [chunkAccK]; rw [← List.foldl_append, List.take_append_drop]
  simp [chunkRunsK, this, hm]

/-- 先頭 `i` 個で閉じた区切りは、全体で閉じた区切りの先頭にある。 -/
theorem chunkAccK_take_acc_prefix (kxs : List (Value × Value)) (i : Nat) :
    ∃ more, (chunkAccK kxs).2 = (chunkAccK (kxs.take i)).2 ++ more := by
  obtain ⟨m, hm⟩ := foldl_chunkStepK_acc (kxs.drop i) (chunkAccK (kxs.take i))
  refine ⟨m, ?_⟩
  have : chunkAccK kxs = (kxs.drop i).foldl chunkStepK (chunkAccK (kxs.take i)) := by
    simp only [chunkAccK]; rw [← List.foldl_append, List.take_append_drop]
  rw [this, hm]

theorem chunkAccK_take_succ (kxs : List (Value × Value)) (i : Nat) (hi : i < kxs.length) :
    chunkAccK (kxs.take (i + 1)) = chunkStepK (chunkAccK (kxs.take i)) kxs[i] := by
  simp only [chunkAccK]; rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]; rfl

end SpinelSem
