import SpinelSem.FoldLemmas

/-!
# BalasRuby 段階48: 配列を分解して受け取るブロックと、String の配列の min・max・sort の補題

docs/decisions/2026-12-03-block-splat.md。

- `blockO_splat`: 引数が2つ以上の組み込みのブロック（`[[1, 2]].map { |a, b| ... }`）に配列を1つ渡すと、配列の要素を
  ブロックの引数に束ねて本体を実行する（足りない引数は nil、多い要素は捨てる）
- `blockO_splat_eq`: 配列の長さがブロックの引数の数と同じなら、要素を1つずつ渡したのと同じ
- `charsCmp_*`: 文字の並びの辞書順（`String#<=>`）は、反射しない・反対称・推移的
- `arr_min_strs_run`・`arr_max_strs_run`・`arr_sort_strs_run`: 要素がどれも String の配列の `min`・`max`・`sort`
- `strsMin_spec`・`strsMax_spec`: `min` は要素のどれかで、それより前（辞書順）の要素はない（`max` は後の要素がない）
- `strSort_perm`・`strSort_sorted`: `sort` は並べ替えで、辞書順（前の要素が後の要素より後になることはない）
-/

set_option linter.unusedSimpArgs false

namespace SpinelSem

/-! ## 配列を分解して受け取るブロック -/

/-- 引数が2つ以上のブロックに配列を1つ渡すと、配列の要素を引数に束ねて本体を実行する（`bindParams` は足りない引数を nil にし、
多い要素を捨てる）。ブロックの中だけの変数を戻し、`break` は外に伝えるのは、要素を1つずつ渡したときと同じ。 -/
theorem blockO_splat {ps ls : List String} {run : St → Outcome Value} {a : Nat} {xs : List Value} {st : St}
    (hp : 2 ≤ ps.length) (ha : arrGet st.heap a = some xs) :
    blockO ps ls run [.ref "Array" a] st =
      excO (fun st' => { st' with env := restoreVars st.env ls st'.env, frames := st.frames })
        (handleO (run { st with env := bindParams st.env ps xs })
          (fun v st' => (.ok v, { st' with env := restoreVars st.env ls st'.env }))
          (fun v st' => (.error (.brk v), { st' with env := restoreVars st.env ls st'.env }))) := by
  have h1 : ¬ (ps.length ≤ 1 ∧ [Value.ref "Array" a].length ≤ 1 ∨ ps.length = 2 ∧ [Value.ref "Array" a].length = 2) := by
    simp; omega
  have h2 : ps.length ≠ 1 := by omega
  have hy : yieldArgs ps [.ref "Array" a] st.heap = xs := by
    simp [yieldArgs, hp, ha]
  rw [blockO, ite_eq_right h1, ite_eq_left h2, hy]

/-- 配列の長さがブロックの引数の数（2つ以上）と同じなら、配列を1つ渡すのは、要素を1つずつ渡すのと同じ
（`[[1, 2]].each { |a, b| ... }` の1回は、`h.each { |k, v| ... }` の1回と同じ形）。 -/
theorem blockO_splat_eq {ps ls : List String} {run : St → Outcome Value} {a : Nat} {xs : List Value} {st : St}
    (hp : 2 ≤ ps.length) (ha : arrGet st.heap a = some xs) (hl : xs.length = ps.length) :
    blockO ps ls run [.ref "Array" a] st = blockO ps ls run xs st := by
  rw [blockO_splat hp ha]
  by_cases h2 : ps.length = 2
  · have hc : ps.length ≤ 1 ∧ xs.length ≤ 1 ∨ ps.length = 2 ∧ xs.length = 2 := Or.inr ⟨h2, by omega⟩
    rw [blockO, ite_eq_left hc]
  · have hc : ¬ (ps.length ≤ 1 ∧ xs.length ≤ 1 ∨ ps.length = 2 ∧ xs.length = 2) := by omega
    have hy : yieldArgs ps xs st.heap = xs := by
      unfold yieldArgs
      split
      · simp_all
      · rfl
    rw [blockO, ite_eq_right hc, ite_eq_left (by omega), hy]

/-! ## 文字の並びの辞書順 -/

theorem charsCmp_self : ∀ as : List Char, charsCmp as as = 0
  | [] => rfl
  | a :: as => by simp [charsCmp, charsCmp_self as]

/-- 反対称: `as` が `bs` より前なら、`bs` は `as` より後。 -/
theorem charsCmp_swap : ∀ as bs : List Char, charsCmp as bs < 0 ↔ 0 < charsCmp bs as
  | [], [] => by simp [charsCmp]
  | [], _ :: _ => by simp [charsCmp]
  | _ :: _, [] => by simp [charsCmp]
  | a :: as, b :: bs => by
    simp only [charsCmp]
    by_cases h1 : a.toNat < b.toNat
    · have : ¬ b.toNat < a.toNat := by omega
      simp [h1, this]
    · by_cases h2 : b.toNat < a.toNat
      · simp [h1, h2]
      · simp [h1, h2, charsCmp_swap as bs]

theorem charsCmp_trans : ∀ as bs cs : List Char, charsCmp as bs < 0 → charsCmp bs cs < 0 → charsCmp as cs < 0
  | [], [], _, h, _ => by simp [charsCmp] at h
  | [], _ :: _, [], _, h => by simp [charsCmp] at h
  | [], _ :: _, _ :: _, _, _ => by simp [charsCmp]
  | _ :: _, [], _, h, _ => by simp [charsCmp] at h
  | _ :: _, _ :: _, [], _, h => by simp [charsCmp] at h
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    simp only [charsCmp] at h1 h2 ⊢
    by_cases hab : a.toNat < b.toNat
    · by_cases hbc : b.toNat < c.toNat
      · simp [show a.toNat < c.toNat by omega]
      · by_cases hcb : c.toNat < b.toNat
        · simp [hbc, hcb] at h2
        · simp [show a.toNat < c.toNat by omega]
    · by_cases hba : b.toNat < a.toNat
      · simp [hab, hba] at h1
      · have hab' : a.toNat = b.toNat := by omega
        simp only [hab, hba, ite_false] at h1
        by_cases hbc : b.toNat < c.toNat
        · simp [show a.toNat < c.toNat by omega]
        · by_cases hcb : c.toNat < b.toNat
          · simp [hbc, hcb] at h2
          · simp only [hbc, hcb, ite_false] at h2
            simp [show ¬ a.toNat < c.toNat by omega, show ¬ c.toNat < a.toNat by omega, charsCmp_trans as bs cs h1 h2]

theorem strBefore_irrefl (s : String) : strBefore s s = false := by
  simp [strBefore, charsCmp_self]

theorem strBefore_trans {s t u : String} (h1 : strBefore s t = true) (h2 : strBefore t u = true) : strBefore s u = true := by
  simp only [strBefore, decide_eq_true_eq] at *
  exact charsCmp_trans _ _ _ h1 h2

theorem strBefore_asymm {s t : String} (h : strBefore s t = true) : strBefore t s = false := by
  simp only [strBefore, decide_eq_true_eq, decide_eq_false_iff_not] at *
  have := (charsCmp_swap _ _).1 h
  omega

/-! ## 要素がすべて String の配列 -/

/-- 文字列を値の並びにしたもの。 -/
def strVals (ss : List String) : List Value := ss.map .str

@[simp] theorem strsOf?_strVals (ss : List String) : strsOf? (strVals ss) = some ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp only [strVals, List.map_cons] at ih ⊢; simp [strsOf?, ih]

@[simp] theorem intsOf?_strVals_cons (s : String) (ss : List String) : intsOf? (strVals (s :: ss)) = none := by
  simp [strVals, intsOf?]

section Run
variable {mode : IntMode} {st : St}

theorem arr_min_strs_run {a : Nat} {s : String} {ss : List String} (h : arrGet st.heap a = some (strVals (s :: ss))) :
    arraySendO mode a "min" [] st = (.ok (strsMin (s :: ss)), st) := by
  simp only [arraySendO, h, intsOf?_strVals_cons, strsOf?_strVals]

theorem arr_max_strs_run {a : Nat} {s : String} {ss : List String} (h : arrGet st.heap a = some (strVals (s :: ss))) :
    arraySendO mode a "max" [] st = (.ok (strsMax (s :: ss)), st) := by
  simp only [arraySendO, h, intsOf?_strVals_cons, strsOf?_strVals]

/-- `ary.sort`（文字列の配列）: 辞書順に並べた新しい配列をヒープの末尾に置いて返す。 -/
theorem arr_sort_strs_run {a : Nat} {s : String} {ss : List String} (h : arrGet st.heap a = some (strVals (s :: ss))) :
    arraySendO mode a "sort" [] st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (strVals (strSort (s :: ss)))] }) := by
  simp only [arraySendO, h, intsOf?_strVals_cons, strsOf?_strVals, allocO]
  rfl

end Run

/-! ## min・max -/

theorem mem_cons_skip {x m t : String} {ss : List String} (h : x ∈ m :: ss) : x ∈ m :: t :: ss := by
  rcases List.mem_cons.1 h with rfl | h
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

/-- `min` の途中の結果は、始めの値と同じか、始めの値より前。 -/
theorem foldl_strMin_le_start : ∀ (m : String) (ss : List String),
    ss.foldl (fun m t => if strBefore t m then t else m) m = m ∨
      strBefore (ss.foldl (fun m t => if strBefore t m then t else m) m) m = true
  | m, [] => Or.inl rfl
  | m, t :: ss => by
    simp only [List.foldl_cons]
    by_cases ht : strBefore t m = true
    · rw [ite_eq_left ht]
      rcases foldl_strMin_le_start t ss with h | h
      · rw [h]; exact Or.inr ht
      · exact Or.inr (strBefore_trans h ht)
    · rw [ite_eq_right ht]
      exact foldl_strMin_le_start m ss

theorem foldl_strMin_spec : ∀ (m : String) (ss : List String),
    ss.foldl (fun m t => if strBefore t m then t else m) m ∈ m :: ss ∧
      ∀ t ∈ m :: ss, strBefore t (ss.foldl (fun m t => if strBefore t m then t else m) m) = false
  | m, [] => by simp [strBefore_irrefl]
  | m, t :: ss => by
    simp only [List.foldl_cons]
    by_cases ht : strBefore t m = true
    · rw [ite_eq_left ht]
      obtain ⟨hmem, hle⟩ := foldl_strMin_spec t ss
      refine ⟨List.mem_cons_of_mem _ hmem, fun u hu => ?_⟩
      rcases List.mem_cons.1 hu with rfl | hu
      · -- m は t より後で、結果は t 以下なので、m は結果より前でない
        cases hb : strBefore u (ss.foldl (fun m t => if strBefore t m then t else m) t)
        · rfl
        · exfalso
          have h1 := hle t (List.mem_cons_self ..)
          have h2 := strBefore_trans ht hb
          rw [h1] at h2; exact Bool.false_ne_true h2
      · exact hle u hu
    · rw [ite_eq_right ht]
      obtain ⟨hmem, hle⟩ := foldl_strMin_spec m ss
      refine ⟨mem_cons_skip hmem, fun u hu => ?_⟩
      rcases List.mem_cons.1 hu with rfl | hu
      · exact hle u (List.mem_cons_self ..)
      · rcases List.mem_cons.1 hu with rfl | hu
        · cases hb : strBefore u (ss.foldl (fun m t => if strBefore t m then t else m) m)
          · rfl
          · -- 結果は m と同じか m より前なので、u が結果より前なら u は m より前になってしまう
            exfalso
            rcases foldl_strMin_le_start m ss with hr | hr
            · rw [hr] at hb; exact ht hb
            · exact ht (strBefore_trans hb hr)
        · exact hle u (List.mem_cons_of_mem _ hu)

/-- **`min` の仕様**（要素がどれも String の空でない配列）: 結果は要素のどれかで、どの要素も結果より（辞書順で）前でない。 -/
theorem strsMin_spec (s : String) (ss : List String) :
    ∃ m, strsMin (s :: ss) = .str m ∧ m ∈ s :: ss ∧ ∀ t ∈ s :: ss, strBefore t m = false :=
  ⟨_, rfl, (foldl_strMin_spec s ss).1, (foldl_strMin_spec s ss).2⟩

/-- `max` の途中の結果は、始めの値と同じか、始めの値より後。 -/
theorem foldl_strMax_ge_start : ∀ (m : String) (ss : List String),
    ss.foldl (fun m t => if strBefore m t then t else m) m = m ∨
      strBefore m (ss.foldl (fun m t => if strBefore m t then t else m) m) = true
  | m, [] => Or.inl rfl
  | m, t :: ss => by
    simp only [List.foldl_cons]
    by_cases ht : strBefore m t = true
    · rw [ite_eq_left ht]
      rcases foldl_strMax_ge_start t ss with h | h
      · rw [h]; exact Or.inr ht
      · exact Or.inr (strBefore_trans ht h)
    · rw [ite_eq_right ht]
      exact foldl_strMax_ge_start m ss

theorem foldl_strMax_spec : ∀ (m : String) (ss : List String),
    ss.foldl (fun m t => if strBefore m t then t else m) m ∈ m :: ss ∧
      ∀ t ∈ m :: ss, strBefore (ss.foldl (fun m t => if strBefore m t then t else m) m) t = false
  | m, [] => by simp [strBefore_irrefl]
  | m, t :: ss => by
    simp only [List.foldl_cons]
    by_cases ht : strBefore m t = true
    · rw [ite_eq_left ht]
      obtain ⟨hmem, hle⟩ := foldl_strMax_spec t ss
      refine ⟨List.mem_cons_of_mem _ hmem, fun u hu => ?_⟩
      rcases List.mem_cons.1 hu with rfl | hu
      · cases hb : strBefore (ss.foldl (fun m t => if strBefore m t then t else m) t) u
        · rfl
        · exfalso
          have h1 := hle t (List.mem_cons_self ..)
          have h2 := strBefore_trans hb ht
          rw [h1] at h2; exact Bool.false_ne_true h2
      · exact hle u hu
    · rw [ite_eq_right ht]
      obtain ⟨hmem, hle⟩ := foldl_strMax_spec m ss
      refine ⟨mem_cons_skip hmem, fun u hu => ?_⟩
      rcases List.mem_cons.1 hu with rfl | hu
      · exact hle u (List.mem_cons_self ..)
      · rcases List.mem_cons.1 hu with rfl | hu
        · cases hb : strBefore (ss.foldl (fun m t => if strBefore m t then t else m) m) u
          · rfl
          · exfalso
            rcases foldl_strMax_ge_start m ss with hr | hr
            · rw [hr] at hb; exact ht hb
            · exact ht (strBefore_trans hr hb)
        · exact hle u (List.mem_cons_of_mem _ hu)

/-- **`max` の仕様**（要素がどれも String の空でない配列）: 結果は要素のどれかで、結果はどの要素より（辞書順で）前でない。 -/
theorem strsMax_spec (s : String) (ss : List String) :
    ∃ m, strsMax (s :: ss) = .str m ∧ m ∈ s :: ss ∧ ∀ t ∈ s :: ss, strBefore m t = false :=
  ⟨_, rfl, (foldl_strMax_spec s ss).1, (foldl_strMax_spec s ss).2⟩

/-! ## sort（挿入ソート） -/

theorem strInsert_perm (x : String) : ∀ ys : List String, (strInsert x ys).Perm (x :: ys)
  | [] => .refl _
  | y :: ys => by
    unfold strInsert
    split
    · exact ((strInsert_perm x ys).cons y).trans (.swap x y ys)
    · exact .refl _

theorem strSort_perm : ∀ ss : List String, (strSort ss).Perm ss
  | [] => .refl _
  | s :: ss => (strInsert_perm s _).trans ((strSort_perm ss).cons s)

/-- 並びの順: 後の要素が前の要素より（辞書順で）前になることはない。 -/
def StrSorted (ys : List String) : Prop := ys.Pairwise (fun a b => strBefore b a = false)

theorem charsCmp_eq_zero : ∀ as bs : List Char, charsCmp as bs = 0 → as = bs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [charsCmp] at h
  | _ :: _, [], h => by simp [charsCmp] at h
  | a :: as, b :: bs, h => by
    simp only [charsCmp] at h
    by_cases h1 : a.toNat < b.toNat
    · simp [h1] at h
    · by_cases h2 : b.toNat < a.toNat
      · simp [h1, h2] at h
      · simp only [h1, h2, ite_false] at h
        have hab : a = b := Char.toNat_inj.mp (by omega)
        rw [hab, charsCmp_eq_zero as bs h]

/-- `z` が `y` より前でなければ、`y` が `z` より前か、同じ文字列。 -/
theorem strBefore_total_or_eq (z y : String) (h : strBefore z y = false) : strBefore y z = true ∨ z = y := by
  simp only [strBefore, decide_eq_false_iff_not, decide_eq_true_eq] at *
  by_cases h0 : charsCmp z.toList y.toList = 0
  · exact Or.inr (String.ext (charsCmp_eq_zero _ _ h0))
  · exact Or.inl ((charsCmp_swap _ _).2 (by omega))

theorem strInsert_sorted (x : String) : ∀ ys : List String, StrSorted ys → StrSorted (strInsert x ys)
  | [], _ => by simp [strInsert, StrSorted]
  | y :: ys, h => by
    unfold strInsert
    split
    · rename_i hyx
      have hs := strInsert_sorted x ys h.of_cons
      refine List.Pairwise.cons (fun z hz => ?_) hs
      rcases List.mem_cons.1 ((strInsert_perm x ys).mem_iff.1 hz) with rfl | hz
      · exact strBefore_asymm hyx
      · exact List.rel_of_pairwise_cons h hz
    · rename_i hyx
      simp only [Bool.not_eq_true] at hyx
      refine List.Pairwise.cons (fun z hz => ?_) h
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hyx
      · cases hb : strBefore z x
        · rfl
        · exfalso
          have h1 := List.rel_of_pairwise_cons h hz
          cases hzy : strBefore z y
          · -- z は y より前でなく、y は x より前でない。z が x より前なら矛盾（全順序）
            have hyz : strBefore y z = true ∨ z = y := strBefore_total_or_eq z y hzy
            rcases hyz with hyz | rfl
            · have := strBefore_trans hyz hb; simp_all
            · simp_all
          · simp_all

/-- **`sort` の仕様**（要素がどれも String の配列）: 結果は並べ替えで、辞書順。 -/
theorem strSort_sorted : ∀ ss : List String, StrSorted (strSort ss)
  | [] => .nil
  | s :: ss => strInsert_sorted s _ (strSort_sorted ss)

end SpinelSem
