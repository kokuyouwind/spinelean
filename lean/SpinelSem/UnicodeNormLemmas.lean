import SpinelSem.StrMiscLemmas

/-!
# Unicode の正規化と書記素の補題

docs/decisions/2026-12-22-unicode-normalize.md。

- `ucDecompose_eq`: 分解の先頭が結合文字になる3文字（`ucSplitVowels`）を含まなければ、CRuby の切り方の `ucDecompose` は Unicode の規則
  （文字列全体を分解してから並べ替える）と同じ
- `ucNormalize_nfd_idem`・`ucNormalize_nfkd_idem`・`strNormalize_idem`: その3文字（NFKD は5文字）を含まない文字列の NFD・NFKD は、
  もう一度正規化しても変わらない。含むと変わることがある（`nfd_twice_ne`。CRuby と Spinel も同じ結果で、Unicode の規則とは違う）
- `ucGraphemes_flatten`・`strGraphemes_flatten`: 書記素をつなぐと元の文字列

表についての事実は、番号の集合を1つの自然数のビットの並び（`natBits`）にして `decide +kernel` で確かめる（表どうしの照合を1回の
`&&&` で済ませる）。
-/

namespace SpinelSem

open UnicodeNormData

/-! ## 番号の集合のビットの並び -/

/-- 番号の集合を、番号の桁を 1 にした自然数にする。 -/
def natBits (ns : List Nat) : Nat := ns.foldr (fun n b => b ||| 1 <<< n) 0

theorem testBit_natBits (ns : List Nat) (n : Nat) : (natBits ns).testBit n = decide (n ∈ ns) := by
  induction ns with
  | nil => simp [natBits]
  | cons a ns ih =>
    have e : natBits (a :: ns) = natBits ns ||| 2 ^ a := by rw [← Nat.one_shiftLeft]; rfl
    rw [e, Nat.testBit_or, ih, Nat.testBit_two_pow]
    by_cases h : n = a
    · subst h; simp
    · simp [h, Ne.symm h]

theorem not_mem_of_natBits {as bs : List Nat} (h : natBits as &&& natBits bs = 0) {n : Nat} (ha : n ∈ as) : n ∉ bs := by
  intro hb
  have := congrArg (·.testBit n) h
  simp [testBit_natBits, ha, hb] at this

theorem lookup_none {t : List (Nat × List Nat)} {n : Nat} (h : n ∉ t.map (·.1)) : t.lookup n = none := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    obtain ⟨k, v⟩ := p
    rw [List.lookup_cons, ih h.2]
    simp [beq_eq_false_iff_ne.mpr h.1]

theorem lookup_some_mem {t : List (Nat × List Nat)} {n : Nat} {v : List Nat} (h : t.lookup n = some v) : (n, v) ∈ t := by
  induction t with
  | nil => simp at h
  | cons p t ih =>
    obtain ⟨k, w⟩ := p
    rw [List.lookup_cons] at h
    by_cases e : n = k
    · subst e; simp at h; simp [h]
    · rw [beq_eq_false_iff_ne.mpr e] at h; exact List.mem_cons_of_mem _ (ih h)

/-! ## 結合クラスの並べ替え -/

theorem ucRangeVal_ne_zero {t : List (Nat × Nat × Nat)} {n : Nat} (h : ucRangeVal t n ≠ 0) :
    n ∈ t.flatMap (fun p => List.range' p.1 (p.2.1 + 1 - p.1)) := by
  unfold ucRangeVal at h
  cases hf : t.find? (fun (_, hi, _) => n ≤ hi) with
  | none => rw [hf] at h; simp at h
  | some p =>
    obtain ⟨lo, hi, v⟩ := p
    rw [hf] at h
    have h1 := List.find?_some hf
    have h2 := List.mem_of_find?_eq_some hf
    simp only [decide_eq_true_eq] at h1
    by_cases hl : lo ≤ n
    · exact List.mem_flatMap.mpr ⟨_, h2, by simp only [List.mem_range'_1]; omega⟩
    · simp [hl] at h

/-- クラスつきの並びの先頭が、結合クラス 0（並びが空でもよい）。 -/
def HeadZero : List (Nat × Nat) → Prop
  | [] => True
  | d :: _ => d.2 = 0

theorem ucInsert_append (c : Nat × Nat) (xs ys : List (Nat × Nat)) (h : HeadZero ys) :
    ucInsert c (xs ++ ys) = ucInsert c xs ++ ys := by
  induction xs with
  | nil =>
    cases ys with
    | nil => rfl
    | cons d ds => simp only [HeadZero] at h; simp [ucInsert, h]
  | cons x xs ih =>
    simp only [List.cons_append, ucInsert]
    split
    · rw [ih, List.cons_append]
    · rfl

theorem foldr_ucInsert_append (as xs ys : List (Nat × Nat)) (h : HeadZero ys) :
    as.foldr ucInsert (xs ++ ys) = as.foldr ucInsert xs ++ ys := by
  induction as with
  | nil => rfl
  | cons a as ih => rw [List.foldr_cons, ih, ucInsert_append _ _ _ h, List.foldr_cons]

theorem ucInsert_perm (c : Nat × Nat) (xs : List (Nat × Nat)) : (ucInsert c xs).Perm (c :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons d ds ih =>
    unfold ucInsert
    split
    · exact (ih.cons d).trans (.swap c d ds)
    · exact .refl _

theorem foldr_ucInsert_perm (as : List (Nat × Nat)) : (as.foldr ucInsert []).Perm as := by
  induction as with
  | nil => exact .refl _
  | cons a as ih => exact (ucInsert_perm a _).trans (ih.cons a)

/-- 並べ替えの済んだ並び: 隣どうしが、結合クラスの順（クラス 0 の文字の前後は順を問わない）。 -/
def CccOrdered : List (Nat × Nat) → Prop
  | a :: b :: r => ¬ (0 < b.2 ∧ b.2 < a.2) ∧ CccOrdered (b :: r)
  | _ => True

theorem CccOrdered.tail {a : Nat × Nat} {r : List (Nat × Nat)} (h : CccOrdered (a :: r)) : CccOrdered r := by
  cases r with
  | nil => trivial
  | cons b r => exact h.2

theorem cccOrdered_insert (c : Nat × Nat) (xs : List (Nat × Nat)) (h : CccOrdered xs) : CccOrdered (ucInsert c xs) := by
  induction xs with
  | nil => trivial
  | cons d ds ih =>
    unfold ucInsert
    split
    · rename_i hc
      have h1 := ih h.tail
      cases ds with
      | nil => exact ⟨by omega, trivial⟩
      | cons e es =>
        unfold ucInsert at h1 ⊢
        split
        · rename_i he; rw [ite_eq_left he] at h1; exact ⟨h.1, h1⟩
        · rename_i he; rw [ite_eq_right he] at h1; exact ⟨by omega, h1⟩
    · rename_i hc; exact ⟨hc, h⟩

theorem cccOrdered_foldr (as : List (Nat × Nat)) : CccOrdered (as.foldr ucInsert []) := by
  induction as with
  | nil => trivial
  | cons a as ih => exact cccOrdered_insert a _ ih

theorem foldr_ucInsert_ordered (as : List (Nat × Nat)) (h : CccOrdered as) : as.foldr ucInsert [] = as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.foldr_cons, ih h.tail]
    cases as with
    | nil => rfl
    | cons b r => unfold ucInsert; rw [ite_eq_right h.1]

/-- 文字に結合クラスをつける。 -/
def cccKey (n : Nat) : Nat × Nat := (n, ucCcc n)

/-- クラスつきのままの並べ替え。 -/
def ucSortK (ns : List Nat) : List (Nat × Nat) := (ns.map cccKey).foldr ucInsert []

theorem ucReorder_eq (ns : List Nat) : ucReorder ns = (ucSortK ns).map (·.1) := rfl

theorem ucSortK_keyed (ns : List Nat) : (ucSortK ns).map (fun p => cccKey p.1) = ucSortK ns := by
  have : ∀ p ∈ ucSortK ns, cccKey p.1 = p := by
    intro p hp
    have := (foldr_ucInsert_perm (ns.map cccKey)).mem_iff.mp hp
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp this
    rfl
  exact (List.map_congr_left this).trans (List.map_id _)

/-- 並べ替えは、文字を足したり落としたりしない。 -/
theorem ucReorder_perm (ns : List Nat) : (ucReorder ns).Perm ns := by
  have := (foldr_ucInsert_perm (ns.map cccKey)).map (·.1)
  rw [List.map_map] at this
  exact this.trans (.of_eq (List.map_id _))

/-- 並べ替えは、もう一度しても変わらない。 -/
theorem ucReorder_idem (ns : List Nat) : ucReorder (ucReorder ns) = ucReorder ns := by
  have e : ucSortK (ucReorder ns) = ucSortK ns := by
    show ((ucReorder ns).map cccKey).foldr ucInsert [] = _
    rw [ucReorder_eq, List.map_map]
    show ((ucSortK ns).map (fun p => cccKey p.1)).foldr ucInsert [] = _
    rw [ucSortK_keyed]
    exact foldr_ucInsert_ordered _ (cccOrdered_foldr _)
  rw [ucReorder_eq, e, ← ucReorder_eq]

/-! ## 表についての事実 -/

set_option maxRecDepth 100000

/-- 結合クラスが 0 なのに、分解の先頭が結合文字になる文字（チベット文字の母音記号 U+0F73・U+0F75・U+0F81）。CRuby の並べ替えの切り方が
Unicode の規則と違う結果になるのは、これがほかの結合文字の後ろにあるときだけ。 -/
def ucSplitVowels : List Nat := [0xF73, 0xF75, 0xF81]

/-- 互換分解に `ucSplitVowels` が出る文字（U+0F77・U+0F79）。 -/
def ucSplitVowelsK : List Nat := [0xF77, 0xF79]

/-- ハングルの音節と、その分解に出る字母の番号の範囲。 -/
def hangulRange : List Nat := List.range' 0xAC00 11172

def jamoRange : List Nat := List.range' 0x1100 19 ++ List.range' 0x1161 21 ++ List.range' 0x11A7 28

/-- 正準分解の表の値は、表のキーでもハングルの音節でもない（表は最後まで分解してある）。 -/
theorem canon_vals_keys : natBits (canonTable.flatMap (·.2)) &&& natBits (canonTable.map (·.1) ++ hangulRange) = 0 := by
  decide +kernel

/-- 互換分解の表の値は、互換分解の表のキーでない。 -/
theorem compat_vals_keys : natBits (compatTable.flatMap (·.2)) &&& natBits (compatTable.map (·.1)) = 0 := by
  decide +kernel

/-- 互換分解のキーでない文字の正準分解に、互換分解のキーは出ない。 -/
theorem canon_vals_compat :
    natBits ((canonTable.filter (fun p => !(natBits (compatTable.map (·.1))).testBit p.1)).flatMap (·.2)) &&&
      natBits (compatTable.map (·.1)) = 0 := by
  decide +kernel

theorem jamo_keys :
    natBits jamoRange &&& natBits (canonTable.map (·.1) ++ compatTable.map (·.1) ++ hangulRange ++
      cccRanges.flatMap (fun p => List.range' p.1 (p.2.1 + 1 - p.1))) = 0 := by
  decide +kernel

/-- `ucSplitVowels` と、自分が結合文字のもののほかは、正準分解の先頭の結合クラスが 0。 -/
theorem canon_heads :
    natBits ((canonTable.filter (fun p => !(ucSplitVowels ++ [0x340, 0x341, 0x343, 0x344]).contains p.1)).map (·.2.headD 0)) &&&
      natBits (cccRanges.flatMap (fun p => List.range' p.1 (p.2.1 + 1 - p.1))) = 0 := by
  decide +kernel

theorem canon_nonempty : canonTable.all (fun p => !p.2.isEmpty) = true := by decide +kernel

theorem ccc_marks : [0x340, 0x341, 0x343, 0x344].all (fun n => ucCcc n != 0) = true := by decide +kernel

/-- `ucSplitVowelsK` のほかは、互換分解に `ucSplitVowels` は出ない。 -/
theorem compat_split : natBits ((compatTable.filter (fun p => !ucSplitVowelsK.contains p.1)).flatMap (·.2)) &&&
    natBits ucSplitVowels = 0 := by
  decide +kernel

theorem split_keys : ucSplitVowels.all (fun n => (canonTable.map (·.1)).contains n && !(compatTable.map (·.1)).contains n) = true := by
  decide +kernel

/-- 表の値は、どれも文字の番号（サロゲートでなく、U+10FFFF まで）。 -/
theorem vals_valid : (canonTable ++ compatTable).all (fun p => p.2.all (fun n => decide n.isValidChar)) = true := by
  decide +kernel

/-! ## 分解 -/

theorem ucCanon_hangul {n x : Nat} (h : 0xAC00 ≤ n ∧ n < 0xAC00 + 11172) (hx : x ∈ ucCanon n) : x ∈ jamoRange := by
  unfold ucCanon at hx
  rw [ite_eq_left h] at hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  simp only [jamoRange, List.mem_append, List.mem_range'_1]
  rcases hx with (hx | hx) | hx
  · left; left; omega
  · left; right; omega
  · split at hx
    · simp at hx
    · simp at hx; right; omega

theorem ucCanon_self {x : Nat} (h : x ∉ canonTable.map (·.1) ++ hangulRange) : ucCanon x = [x] := by
  simp only [List.mem_append, not_or, hangulRange, List.mem_range'_1] at h
  unfold ucCanon
  rw [ite_eq_right (by omega), lookup_none h.1]
  rfl

theorem ucCompat_self {x : Nat} (h : x ∉ compatTable.map (·.1)) : ucCompat x = [x] := by
  unfold ucCompat; rw [lookup_none h]; rfl

/-- 正準分解した文字は、もう分解されない。 -/
theorem ucCanon_canon {n x : Nat} (hx : x ∈ ucCanon n) : x ∉ canonTable.map (·.1) ++ hangulRange := by
  by_cases h : 0xAC00 ≤ n ∧ n < 0xAC00 + 11172
  · have := not_mem_of_natBits jamo_keys (ucCanon_hangul h hx)
    simp only [List.mem_append, not_or] at this ⊢
    exact ⟨this.1.1.1, this.1.2⟩
  · by_cases hk : n ∈ canonTable.map (·.1) ++ hangulRange
    · unfold ucCanon at hx
      rw [ite_eq_right h] at hx
      cases hl : canonTable.lookup n with
      | none =>
        rw [hl] at hx
        simp only [List.mem_append, hangulRange, List.mem_range'_1] at hk
        rcases hk with hk | hk
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
          exact absurd hl (by
            intro hn
            have := List.lookup_eq_none_iff.mp hn p hp
            simp at this)
        · omega
      | some v =>
        rw [hl] at hx
        exact not_mem_of_natBits canon_vals_keys (List.mem_flatMap.mpr ⟨_, lookup_some_mem hl, hx⟩)
    · rw [ucCanon_self hk] at hx
      simp only [List.mem_singleton] at hx
      rwa [hx]

theorem ucCanon_ne_nil (n : Nat) : ucCanon n ≠ [] := by
  unfold ucCanon
  split
  · simp
  · cases h : canonTable.lookup n with
    | none => simp
    | some v =>
      have := List.all_eq_true.mp canon_nonempty _ (lookup_some_mem h)
      intro e; simp at e; simp [e] at this

/-- 結合クラスが 0 の文字の正準分解は、`ucSplitVowels` のほかは、結合クラスが 0 の文字で始まる。 -/
theorem ucCanon_head {n : Nat} (h0 : ucCcc n = 0) (hs : n ∉ ucSplitVowels) : HeadZero ((ucCanon n).map cccKey) := by
  have key : ∀ x, x ∉ cccRanges.flatMap (fun p => List.range' p.1 (p.2.1 + 1 - p.1)) → ucCcc x = 0 := fun x hx =>
    Classical.byContradiction fun h => hx (ucRangeVal_ne_zero h)
  by_cases h : 0xAC00 ≤ n ∧ n < 0xAC00 + 11172
  · cases e : ucCanon n with
    | nil => trivial
    | cons x r =>
      have := not_mem_of_natBits jamo_keys (ucCanon_hangul h (e ▸ List.mem_cons_self))
      simp only [List.mem_append, not_or] at this
      exact key x this.2
  · unfold ucCanon
    rw [ite_eq_right h]
    cases hl : canonTable.lookup n with
    | none => exact h0
    | some v =>
      cases v with
      | nil => trivial
      | cons x r =>
        refine key x (not_mem_of_natBits canon_heads (List.mem_map.mpr ⟨(n, x :: r), List.mem_filter.mpr ⟨lookup_some_mem hl, ?_⟩, rfl⟩))
        simp only [List.contains_eq_mem, List.mem_append, Bool.not_eq_true', decide_eq_false_iff_not, not_or]
        refine ⟨hs, fun hm => ?_⟩
        have := List.all_eq_true.mp ccc_marks n hm
        simp [h0] at this

/-- `ucSegments` の形: 先頭の部分は元の並びの先頭の文字で始まり、ほかの部分は結合クラスが 0 の文字で始まる。 -/
theorem ucSegments_shape (c : Nat) (cs : List Nat) :
    ∃ ds r, ucSegments (c :: cs) = (c :: ds) :: r ∧ ∀ seg ∈ r, ∃ e es, seg = e :: es ∧ ucCcc e = 0 ∧ e ∈ cs := by
  induction cs generalizing c with
  | nil => exact ⟨[], [], rfl, by simp⟩
  | cons d cs ih =>
    obtain ⟨ds, r, hs, hr⟩ := ih d
    unfold ucSegments
    rw [hs]
    have hr' : ∀ seg ∈ r, ∃ e es, seg = e :: es ∧ ucCcc e = 0 ∧ e ∈ d :: cs := fun seg hseg =>
      let ⟨e, es, h1, h2, h3⟩ := hr seg hseg
      ⟨e, es, h1, h2, List.mem_cons_of_mem _ h3⟩
    by_cases h0 : ucCcc d = 0
    · refine ⟨[], (d :: ds) :: r, by simp [h0], ?_⟩
      intro seg hseg
      rcases List.mem_cons.mp hseg with rfl | h
      · exact ⟨d, ds, rfl, h0, List.mem_cons_self⟩
      · exact hr' seg h
    · exact ⟨d :: ds, r, by simp [h0], hr'⟩

theorem headZero_sortK {n : Nat} {ns : List Nat} (h0 : ucCcc n = 0) (hs : n ∉ ucSplitVowels) :
    HeadZero (ucSortK ((n :: ns).flatMap ucCanon)) := by
  have hh := ucCanon_head h0 hs
  rw [List.flatMap_cons]
  cases e : ucCanon n with
  | nil => exact absurd e (ucCanon_ne_nil n)
  | cons x r =>
    rw [e] at hh
    simp only [List.map_cons, HeadZero] at hh
    unfold ucSortK
    rw [List.cons_append, List.map_cons, List.foldr_cons]
    cases (List.map cccKey (r ++ List.flatMap ucCanon ns)).foldr ucInsert [] with
    | nil => exact hh
    | cons d ds => unfold ucInsert; rw [ite_eq_right (by omega)]; exact hh

/-- **CRuby の切り方と Unicode の規則**: `ucSplitVowels` を含まなければ、`ucDecompose` は、文字列全体を分解してから並べ替えたもの
（UAX #15 の NFD）と同じ。 -/
theorem ucDecompose_eq (ns : List Nat) (h : ∀ n ∈ ns, n ∉ ucSplitVowels) :
    ucDecompose ns = ucReorder (ns.flatMap ucCanon) := by
  suffices hk : (ucSegments ns).flatMap (fun seg => ucSortK (seg.flatMap ucCanon)) = ucSortK (ns.flatMap ucCanon) by
    unfold ucDecompose
    rw [ucReorder_eq, ← hk, List.map_flatMap]
    rfl
  induction ns with
  | nil => rfl
  | cons c cs ih =>
    have ih := ih (fun n hn => h n (List.mem_cons_of_mem _ hn))
    cases cs with
    | nil => simp [ucSegments]
    | cons d cs =>
      obtain ⟨ds, r, hs, hr⟩ := ucSegments_shape d cs
      have hrz : HeadZero (r.flatMap (fun seg => ucSortK (seg.flatMap ucCanon))) := by
        cases r with
        | nil => trivial
        | cons seg r =>
          obtain ⟨e, es, rfl, h0, he⟩ := hr seg List.mem_cons_self
          have hz := headZero_sortK (ns := es) h0 (h e (by simp [he]))
          rw [List.flatMap_cons]
          cases hq : ucSortK ((e :: es).flatMap ucCanon) with
          | nil =>
            have := (ucReorder_perm ((e :: es).flatMap ucCanon)).length_eq
            rw [ucReorder_eq, hq] at this
            have hn := ucCanon_ne_nil e
            cases hc : ucCanon e with
            | nil => exact absurd hc hn
            | cons _ _ => simp [hc] at this
          | cons p q => rw [hq] at hz; exact hz
      have split : ∀ X ns, ucSortK (X ++ ns) = (X.map cccKey).foldr ucInsert (ucSortK ns) := fun X ns => by
        unfold ucSortK; rw [List.map_append, List.foldr_append]
      rw [hs, List.flatMap_cons] at ih
      unfold ucSegments
      rw [hs, List.flatMap_cons (x := c), split, ← ih]
      by_cases h0 : ucCcc d = 0
      · simp only [h0, ite_true, List.flatMap_cons (x := [c]), List.flatMap_cons (x := d :: ds)]
        have hz := headZero_sortK (ns := cs) h0 (h d (by simp))
        rw [← ih] at hz
        have := foldr_ucInsert_append ((ucCanon c).map cccKey) [] _ hz
        rw [List.nil_append] at this
        rw [this]
        simp [ucSortK]
      · simp only [h0, ite_false, List.flatMap_cons (x := c :: d :: ds)]
        rw [List.flatMap_cons (x := c), split, foldr_ucInsert_append _ _ _ hrz]

theorem flatMap_self {α : Type} {f : α → List α} {xs : List α} (h : ∀ x ∈ xs, f x = [x]) : xs.flatMap f = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]; rfl

/-- 正準分解した並びに、`ucSplitVowels` は出ない。 -/
theorem not_split_of_canon {x : Nat} (h : x ∉ canonTable.map (·.1) ++ hangulRange) : x ∉ ucSplitVowels := by
  intro hx
  have := List.all_eq_true.mp split_keys x hx
  simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at this
  exact h (List.mem_append_left _ this.1)

/-- **NFD は2回しても同じ**（`ucSplitVowels` を含まない並び）。 -/
theorem ucNormalize_nfd_idem (ns : List Nat) (h : ∀ n ∈ ns, n ∉ ucSplitVowels) :
    ucNormalize .nfd (ucNormalize .nfd ns) = ucNormalize .nfd ns := by
  show ucDecompose (ucDecompose ns) = ucDecompose ns
  rw [ucDecompose_eq ns h]
  have hm : ∀ x ∈ ucReorder (ns.flatMap ucCanon), x ∉ canonTable.map (·.1) ++ hangulRange := fun x hx => by
    obtain ⟨n, _, hn⟩ := List.mem_flatMap.mp ((ucReorder_perm _).mem_iff.mp hx)
    exact ucCanon_canon hn
  rw [ucDecompose_eq _ fun x hx => not_split_of_canon (hm x hx), flatMap_self fun x hx => ucCanon_self (hm x hx), ucReorder_idem]

/-- 互換分解した文字の正準分解に、互換分解の表のキーは出ない。 -/
theorem ucCanon_compat {n c x : Nat} (hc : c ∈ ucCompat n) (hx : x ∈ ucCanon c) : x ∉ compatTable.map (·.1) := by
  have hck : c ∉ compatTable.map (·.1) := by
    by_cases hk : n ∈ compatTable.map (·.1)
    · unfold ucCompat at hc
      cases hl : compatTable.lookup n with
      | none =>
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
        have := List.lookup_eq_none_iff.mp hl p hp
        simp at this
      | some v =>
        rw [hl] at hc
        exact not_mem_of_natBits compat_vals_keys (List.mem_flatMap.mpr ⟨_, lookup_some_mem hl, hc⟩)
    · rw [ucCompat_self hk] at hc
      simp only [List.mem_singleton] at hc
      rwa [hc]
  by_cases h : 0xAC00 ≤ c ∧ c < 0xAC00 + 11172
  · have := not_mem_of_natBits jamo_keys (ucCanon_hangul h hx)
    simp only [List.mem_append, not_or] at this
    exact this.1.1.2
  · unfold ucCanon at hx
    rw [ite_eq_right h] at hx
    cases hl : canonTable.lookup c with
    | none => rw [hl] at hx; simp at hx; rwa [hx]
    | some v =>
      rw [hl] at hx
      exact not_mem_of_natBits canon_vals_compat (List.mem_flatMap.mpr
        ⟨_, List.mem_filter.mpr ⟨lookup_some_mem hl, by simp only [testBit_natBits]; simpa using hck⟩, hx⟩)

theorem compat_not_split {ns : List Nat} (h : ∀ n ∈ ns, n ∉ ucSplitVowels ++ ucSplitVowelsK) :
    ∀ c ∈ ns.flatMap ucCompat, c ∉ ucSplitVowels := fun c hc => by
  obtain ⟨n, hn, hc⟩ := List.mem_flatMap.mp hc
  have hn := h n hn
  simp only [List.mem_append, not_or] at hn
  unfold ucCompat at hc
  cases hl : compatTable.lookup n with
  | none => rw [hl] at hc; simp at hc; rw [hc]; exact hn.1
  | some v =>
    rw [hl] at hc
    exact not_mem_of_natBits compat_split (List.mem_flatMap.mpr
      ⟨_, List.mem_filter.mpr ⟨lookup_some_mem hl, by simpa using hn.2⟩, hc⟩)

/-- NFKD の結果の文字は、元の文字を互換分解した文字の正準分解に出る。 -/
theorem ucNormalize_nfkd_mem (ns : List Nat) (h : ∀ n ∈ ns, n ∉ ucSplitVowels ++ ucSplitVowelsK) :
    ∀ x ∈ ucNormalize .nfkd ns, ∃ n ∈ ns, ∃ c ∈ ucCompat n, x ∈ ucCanon c := by
  intro x hx
  rw [show ucNormalize .nfkd ns = ucDecompose (ns.flatMap ucCompat) from rfl, ucDecompose_eq _ (compat_not_split h)] at hx
  obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp ((ucReorder_perm _).mem_iff.mp hx)
  obtain ⟨n, hn, hc⟩ := List.mem_flatMap.mp hc
  exact ⟨n, hn, c, hc, hx⟩

/-- **NFKD は2回しても同じ**（`ucSplitVowels` と `ucSplitVowelsK` を含まない並び）。 -/
theorem ucNormalize_nfkd_idem (ns : List Nat) (h : ∀ n ∈ ns, n ∉ ucSplitVowels ++ ucSplitVowelsK) :
    ucNormalize .nfkd (ucNormalize .nfkd ns) = ucNormalize .nfkd ns := by
  show ucDecompose ((ucDecompose (ns.flatMap ucCompat)).flatMap ucCompat) = ucDecompose (ns.flatMap ucCompat)
  have h1 := compat_not_split h
  have hm : ∀ x ∈ ucDecompose (ns.flatMap ucCompat), x ∉ compatTable.map (·.1) := fun x hx => by
    obtain ⟨n, _, c, hc, hx⟩ := ucNormalize_nfkd_mem ns h x hx
    exact ucCanon_compat hc hx
  rw [flatMap_self fun x hx => ucCompat_self (hm x hx)]
  exact ucNormalize_nfd_idem _ h1

/-! ## 文字列 -/

theorem table_valid {t : List (Nat × List Nat)} (ht : ∀ p ∈ t, p ∈ canonTable ++ compatTable) {n x : Nat} (hn : n.isValidChar)
    (hx : x ∈ (t.lookup n).getD [n]) : x.isValidChar := by
  cases hl : t.lookup n with
  | none => rw [hl] at hx; simp at hx; rwa [hx]
  | some v =>
    rw [hl] at hx
    have := List.all_eq_true.mp vals_valid _ (ht _ (lookup_some_mem hl))
    simpa using List.all_eq_true.mp this x hx

theorem ucCanon_valid {n x : Nat} (hn : n.isValidChar) (hx : x ∈ ucCanon n) : x.isValidChar := by
  by_cases h : 0xAC00 ≤ n ∧ n < 0xAC00 + 11172
  · have := ucCanon_hangul h hx
    simp only [jamoRange, List.mem_append, List.mem_range'_1] at this
    exact .inl (by omega)
  · unfold ucCanon at hx
    rw [ite_eq_right h] at hx
    exact table_valid (fun _ hp => List.mem_append_left _ hp) hn hx

theorem ucCompat_valid {n x : Nat} (hn : n.isValidChar) (hx : x ∈ ucCompat n) : x.isValidChar :=
  table_valid (fun _ hp => List.mem_append_right _ hp) hn hx

theorem toNat_ofNat {n : Nat} (h : n.isValidChar) : (Char.ofNat n).toNat = n := by
  unfold Char.ofNat
  rw [dite_eq_left h]
  rfl

theorem map_toNat_ofNat {ns : List Nat} (h : ∀ n ∈ ns, n.isValidChar) : (ns.map Char.ofNat).map Char.toNat = ns := by
  rw [List.map_map]
  exact (List.map_congr_left fun n hn => toNat_ofNat (h n hn)).trans (List.map_id _)

/-- 正規化しても変わることのない条件: `ucSplitVowels`（NFKD は `ucSplitVowelsK` も）を含まない。 -/
def NormForm.settles (f : NormForm) (s : String) : Prop :=
  ∀ c ∈ s.toList, c.toNat ∉ ucSplitVowels ++ (if f = .nfkd then ucSplitVowelsK else [])

/-- **文字列の NFD・NFKD は2回しても同じ**。 -/
theorem strNormalize_idem (f : NormForm) (hf : f = .nfd ∨ f = .nfkd) (s : String) (h : f.settles s) :
    strNormalize f (strNormalize f s) = strNormalize f s := by
  have hv : ∀ n ∈ s.toList.map Char.toNat, n.isValidChar := fun n hn => by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hn; exact c.valid
  have hs : ∀ n ∈ s.toList.map Char.toNat, n ∉ ucSplitVowels ++ (if f = .nfkd then ucSplitVowelsK else []) := fun n hn => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn; exact h c hc
  have fin : ∀ (hvo : ∀ n ∈ ucNormalize f (s.toList.map Char.toNat), n.isValidChar)
      (hi : ucNormalize f (ucNormalize f (s.toList.map Char.toNat)) = ucNormalize f (s.toList.map Char.toNat)),
      strNormalize f (strNormalize f s) = strNormalize f s := fun hvo hi => by
    unfold strNormalize
    rw [String.toList_ofList, map_toNat_ofNat hvo, hi]
  rcases hf with rfl | rfl
  · have hs' : ∀ n ∈ s.toList.map Char.toNat, n ∉ ucSplitVowels := fun n hn => by simpa using hs n hn
    refine fin (fun x hx => ?_) (ucNormalize_nfd_idem _ hs')
    rw [show ucNormalize .nfd _ = ucDecompose _ from rfl, ucDecompose_eq _ hs'] at hx
    obtain ⟨n, hn, hx⟩ := List.mem_flatMap.mp ((ucReorder_perm _).mem_iff.mp hx)
    exact ucCanon_valid (hv n hn) hx
  · refine fin (fun x hx => ?_) (ucNormalize_nfkd_idem _ (by simpa using hs))
    have h2 := ucNormalize_nfkd_mem _ (by simpa using hs) x hx
    obtain ⟨n, hn, c, hc, hx⟩ := h2
    exact ucCanon_valid (ucCompat_valid (hv n hn) hc) hx

/-- `ucSplitVowels` を含むと、NFD を2回した結果が1回と違うことがある（CRuby 4.0.4 と Spinel も同じ。
tests/programs/unicode_normalize_twice.rb）。Unicode の規則（UAX #15）ではいつも同じになる。 -/
theorem nfd_twice_ne :
    ucNormalize .nfd [0x1D9, 0xF73] = [0x55, 0x308, 0x30C, 0xF71, 0xF72] ∧
    ucNormalize .nfd (ucNormalize .nfd [0x1D9, 0xF73]) = [0x55, 0xF71, 0xF72, 0x308, 0x30C] := by
  decide +kernel

/-! ## String のメソッド -/

theorem evalSend_unicode_normalize (m : IntMode) (s n : String) (f : NormForm) (hn : NormForm.ofName? n = some f) :
    evalSend m (.str s) "unicode_normalize" [.sym n] = .ok (.str (if isAscii s then s else strNormalize f s)) := by
  simp [evalSend, evalSendMore, reRoute, strQueryNames, strMiscNames, strMiscSend, normFormE, hn, Except.map]

theorem evalSend_unicode_normalized (m : IntMode) (s n : String) (f : NormForm) (hn : NormForm.ofName? n = some f) :
    evalSend m (.str s) "unicode_normalized?" [.sym n] = .ok (.bool (isAscii s || strNormalize f s == s)) := by
  simp [evalSend, evalSendMore, reRoute, strQueryNames, strMiscNames, strMiscSend, normFormE, hn, Except.map]

/-! ## 書記素 -/

theorem ucGraphemesGo_flatten (st : GcState) (cur cs : List Char) :
    (ucGraphemesGo st cur cs).flatten = cur.reverse ++ cs := by
  induction cs generalizing st cur with
  | nil => simp [ucGraphemesGo]
  | cons c cs ih =>
    unfold ucGraphemesGo
    dsimp only
    split
    · rw [ih]; simp
    · rw [List.flatten_cons, ih]; simp

/-- 書記素をつなぐと元の並び。 -/
theorem ucGraphemes_flatten (cs : List Char) : (ucGraphemes cs).flatten = cs := by
  cases cs with
  | nil => rfl
  | cons c cs => rw [ucGraphemes, ucGraphemesGo_flatten]; rfl

theorem ucGraphemesGo_ne_nil (st : GcState) (cur cs : List Char) (h : cur ≠ []) : ∀ g ∈ ucGraphemesGo st cur cs, g ≠ [] := by
  induction cs generalizing st cur with
  | nil => simp [ucGraphemesGo, h]
  | cons c cs ih =>
    unfold ucGraphemesGo
    dsimp only
    split
    · exact ih _ _ (by simp)
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · simp [h]
      · exact ih _ _ (by simp) g hg

/-- 書記素は空でない。 -/
theorem ucGraphemes_ne_nil (cs : List Char) : ∀ g ∈ ucGraphemes cs, g ≠ [] := by
  cases cs with
  | nil => simp [ucGraphemes]
  | cons c cs => exact ucGraphemesGo_ne_nil _ _ _ (by simp)

/-- **`grapheme_clusters` の要素をつなぐと元の文字列**（ASCII の文字列も、そうでない文字列も）。 -/
theorem strGraphemes_flatten (s : String) : String.join (strGraphemes s) = s := by
  have h : ∀ ls : List (List Char), String.join (ls.map String.ofList) = String.ofList ls.flatten := fun ls => by
    induction ls with
    | nil => rfl
    | cons l ls ih => rw [List.map_cons, String.join_cons, ih, List.flatten_cons, String.ofList_append]
  unfold strGraphemes
  split
  · rw [h, asciiGraphemes_flatten, String.ofList_toList]
  · rw [h, ucGraphemes_flatten, String.ofList_toList]

end SpinelSem
