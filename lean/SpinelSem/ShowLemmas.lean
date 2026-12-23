import SpinelSem.HeapLemmas
import SpinelSem.LogicLemmas

/-!
# 配列と入れ子のコレクションの表示の仕様の証明に使う補題

docs/decisions/2026-12-01-show-collections.md。

- `intsShow`: 整数の配列の表示 `[1, 2, 3]`
- `inspectTop_rows`: 整数の配列を要素に持つ配列（行の配列）の `inspect`。要素が整数だけの配列（`inspectTop_ints`）も同じ形
- `putsLinesTop_rows`: 行の配列を `puts` で出すと、入れ子を平らにした1要素1行になる（`putsLinesTop_ints` は整数の配列）
- `arr_to_s_run`・`puts_arr_run`: 配列の `to_s` と `puts` の呼び出しを、上の表示に書き換える
-/


namespace SpinelSem

/-- 整数の配列の表示（`Array#to_s`・`inspect`）: `[1, 2, 3]`。 -/
def intsShow (xs : List Int) : String := arrBrackets (xs.map toString)

/-- 行の配列（番地と整数のリストの組）の表示: `[[1, 2], [3]]`。 -/
def rowsShow (rs : List (Nat × List Int)) : String := arrBrackets (rs.map (fun r => intsShow r.2))

/-- 行の配列を `puts` で出したときの行（入れ子を平らにして1要素1行）。 -/
def rowsLines (rs : List (Nat × List Int)) : List String := (rs.map (fun r => r.2.map toString)).flatten

/-- 行の配列の要素（各行への参照）。 -/
def rowRefs (rs : List (Nat × List Int)) : List Value := rs.map (fun r => .ref "Array" r.1)

/-! ## inspect -/

theorem inspectV_arr (h : Heap) (f : Nat) (stk : List Nat) (a : Nat) :
    inspectV? h (f + 1) stk (.ref "Array" a) =
      if a ∈ stk then some "[...]" else
      match arrGetF h a with
      | some xs => (xs.mapM (inspectV? h f (a :: stk))).map arrBrackets
      | none => none := rfl

theorem inspectV_int (h : Heap) (f : Nat) (stk : List Nat) (x : Int) :
    inspectV? h (f + 1) stk (.int x) = some (toString x) := rfl

theorem mapM_inspect_ints (h : Heap) (f : Nat) (stk : List Nat) :
    ∀ xs : List Int, (ints xs).mapM (inspectV? h (f + 1) stk) = some (xs.map toString)
  | [] => rfl
  | x :: xs => by
    have ih := mapM_inspect_ints h f stk xs
    simp only [ints] at ih ⊢
    rw [List.map_cons, List.mapM_cons, inspectV_int, ih]
    rfl

/-- 整数の配列の `inspect`（入れ子の深さの上限 `f + 2`。表示している途中の番地 `stk` に入っていないこと）。 -/
theorem inspectV_ints {h : Heap} {b : Nat} {xs : List Int} (ha : arrGet h b = some (ints xs)) (f : Nat)
    {stk : List Nat} (hb : b ∉ stk) : inspectV? h (f + 2) stk (.ref "Array" b) = some (intsShow xs) := by
  rw [inspectV_arr]
  simp only [hb, ite_false, arrGetF, ha]
  rw [mapM_inspect_ints]
  rfl

theorem mapM_inspect_rows (h : Heap) (f : Nat) (stk : List Nat) :
    ∀ rs : List (Nat × List Int), (∀ r ∈ rs, arrGet h r.1 = some (ints r.2) ∧ r.1 ∉ stk) →
      (rowRefs rs).mapM (inspectV? h (f + 2) stk) = some (rs.map (fun r => intsShow r.2))
  | [] , _ => rfl
  | r :: rs, hr => by
    have ih := mapM_inspect_rows h f stk rs (fun q hq => hr q (List.mem_cons_of_mem _ hq))
    obtain ⟨hg, hs⟩ := hr r (List.mem_cons_self ..)
    simp only [rowRefs] at ih ⊢
    rw [List.map_cons, List.mapM_cons, inspectV_ints hg f hs, ih]
    rfl

/-- 行の配列（番地 `b` に、各行 `r.1` への参照を並べたもの。各行は整数の配列 `r.2`）の `inspect`。
行の番地は `b` と違い、表示している途中の番地 `stk` にも入っていないこと。 -/
theorem inspectV_rows {h : Heap} {b : Nat} {rs : List (Nat × List Int)} {stk : List Nat} (ha : arrGet h b = some (rowRefs rs))
    (hr : ∀ r ∈ rs, arrGet h r.1 = some (ints r.2) ∧ r.1 ≠ b ∧ r.1 ∉ stk) (f : Nat) (hb : b ∉ stk) :
    inspectV? h (f + 3) stk (.ref "Array" b) = some (rowsShow rs) := by
  have hm := mapM_inspect_rows h f (b :: stk) rs (fun r hr' => by
    obtain ⟨hg, hne, hs⟩ := hr r hr'
    exact ⟨hg, by simp [hne, hs]⟩)
  rw [inspectV_arr]
  simp only [hb, ite_false, arrGetF, ha]
  rw [hm]
  rfl

/-- いちばん外側の `inspect`（`Array#to_s`）: 整数の配列。 -/
theorem inspectTop_ints {h : Heap} {b : Nat} {xs : List Int} (ha : arrGet h b = some (ints xs)) :
    inspectTop? h (.ref "Array" b) = some (intsShow xs) := by
  have hl := arrGet_lt ha
  obtain ⟨f, hf⟩ : ∃ f, h.length + 1 = f + 2 := ⟨h.length - 1, by omega⟩
  rw [inspectTop?, hf]
  exact inspectV_ints ha f (by simp)

/-- いちばん外側の `inspect`（`Array#to_s`）: 行の配列。 -/
theorem inspectTop_rows {h : Heap} {b : Nat} {rs : List (Nat × List Int)} (ha : arrGet h b = some (rowRefs rs))
    (hr : ∀ r ∈ rs, arrGet h r.1 = some (ints r.2) ∧ r.1 ≠ b) :
    inspectTop? h (.ref "Array" b) = some (rowsShow rs) := by
  have hl := arrGet_lt ha
  cases rs with
  | nil =>
    obtain ⟨f, hf⟩ : ∃ f, h.length + 1 = f + 2 := ⟨h.length - 1, by omega⟩
    rw [inspectTop?, hf]
    simp only [rowRefs, List.map_nil] at ha
    rw [inspectV_arr]
    simp only [List.not_mem_nil, ite_false, arrGetF, ha]
    rfl
  | cons r rs' =>
    obtain ⟨hg, hne⟩ := hr r (List.mem_cons_self ..)
    have hl2 := arrGet_lt hg
    obtain ⟨f, hf⟩ : ∃ f, h.length + 1 = f + 3 := ⟨h.length - 2, by omega⟩
    rw [inspectTop?, hf]
    exact inspectV_rows ha (fun q hq => by obtain ⟨a, b⟩ := hr q hq; exact ⟨a, b, by simp⟩) f (by simp)

/-! ## puts -/

theorem putsLinesV_arr (h : Heap) (f : Nat) (stk : List Nat) (a : Nat) :
    putsLinesV? h (f + 1) stk (.ref "Array" a) =
      if a ∈ stk then some ["[...]"] else
      match arrGetF h a with
      | some xs => (xs.mapM (putsLinesV? h f (a :: stk))).map List.flatten
      | none => none := rfl

theorem putsLinesV_int (h : Heap) (f : Nat) (stk : List Nat) (x : Int) :
    putsLinesV? h (f + 1) stk (.int x) = some [toString x] := rfl

theorem mapM_putsLines_ints (h : Heap) (f : Nat) (stk : List Nat) :
    ∀ xs : List Int, (ints xs).mapM (putsLinesV? h (f + 1) stk) = some (xs.map (fun x => [toString x]))
  | [] => rfl
  | x :: xs => by
    have ih := mapM_putsLines_ints h f stk xs
    simp only [ints] at ih ⊢
    rw [List.map_cons, List.mapM_cons, putsLinesV_int, ih]
    rfl

theorem flatten_singletons (xs : List Int) : (xs.map (fun x => [toString x])).flatten = xs.map toString := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, List.flatten_cons, ih]; rfl

/-- 整数の配列を `puts` で出す行（1要素1行）。 -/
theorem putsLinesV_ints {h : Heap} {b : Nat} {xs : List Int} (ha : arrGet h b = some (ints xs)) (f : Nat)
    {stk : List Nat} (hb : b ∉ stk) : putsLinesV? h (f + 2) stk (.ref "Array" b) = some (xs.map toString) := by
  rw [putsLinesV_arr]
  simp only [hb, ite_false, arrGetF, ha]
  rw [mapM_putsLines_ints]
  simp only [Option.map_some, flatten_singletons]

theorem mapM_putsLines_rows (h : Heap) (f : Nat) (stk : List Nat) :
    ∀ rs : List (Nat × List Int), (∀ r ∈ rs, arrGet h r.1 = some (ints r.2) ∧ r.1 ∉ stk) →
      (rowRefs rs).mapM (putsLinesV? h (f + 2) stk) = some (rs.map (fun r => r.2.map toString))
  | [] , _ => rfl
  | r :: rs, hr => by
    have ih := mapM_putsLines_rows h f stk rs (fun q hq => hr q (List.mem_cons_of_mem _ hq))
    obtain ⟨hg, hs⟩ := hr r (List.mem_cons_self ..)
    simp only [rowRefs] at ih ⊢
    rw [List.map_cons, List.mapM_cons, putsLinesV_ints hg f hs, ih]
    rfl

/-- 行の配列を `puts` で出す行（入れ子を平らにして1要素1行）。 -/
theorem putsLinesV_rows {h : Heap} {b : Nat} {rs : List (Nat × List Int)} {stk : List Nat} (ha : arrGet h b = some (rowRefs rs))
    (hr : ∀ r ∈ rs, arrGet h r.1 = some (ints r.2) ∧ r.1 ≠ b ∧ r.1 ∉ stk) (f : Nat) (hb : b ∉ stk) :
    putsLinesV? h (f + 3) stk (.ref "Array" b) = some (rowsLines rs) := by
  have hm := mapM_putsLines_rows h f (b :: stk) rs (fun r hr' => by
    obtain ⟨hg, hne, hs⟩ := hr r hr'
    exact ⟨hg, by simp [hne, hs]⟩)
  rw [putsLinesV_arr]
  simp only [hb, ite_false, arrGetF, ha]
  rw [hm]
  rfl

theorem putsLinesTop_ints {h : Heap} {b : Nat} {xs : List Int} (ha : arrGet h b = some (ints xs)) :
    putsLinesTop? h (.ref "Array" b) = some (xs.map toString) := by
  have hl := arrGet_lt ha
  obtain ⟨f, hf⟩ : ∃ f, h.length + 1 = f + 2 := ⟨h.length - 1, by omega⟩
  rw [putsLinesTop?, hf]
  exact putsLinesV_ints ha f (by simp)

theorem putsLinesTop_rows {h : Heap} {b : Nat} {rs : List (Nat × List Int)} (ha : arrGet h b = some (rowRefs rs))
    (hr : ∀ r ∈ rs, arrGet h r.1 = some (ints r.2) ∧ r.1 ≠ b) :
    putsLinesTop? h (.ref "Array" b) = some (rowsLines rs) := by
  have hl := arrGet_lt ha
  cases rs with
  | nil =>
    obtain ⟨f, hf⟩ : ∃ f, h.length + 1 = f + 2 := ⟨h.length - 1, by omega⟩
    rw [putsLinesTop?, hf]
    simp only [rowRefs, List.map_nil] at ha
    rw [putsLinesV_arr]
    simp only [List.not_mem_nil, ite_false, arrGetF, ha]
    rfl
  | cons r rs' =>
    obtain ⟨hg, hne⟩ := hr r (List.mem_cons_self ..)
    have hl2 := arrGet_lt hg
    obtain ⟨f, hf⟩ : ∃ f, h.length + 1 = f + 3 := ⟨h.length - 2, by omega⟩
    rw [putsLinesTop?, hf]
    exact putsLinesV_rows ha (fun q hq => by obtain ⟨a, b⟩ := hr q hq; exact ⟨a, b, by simp⟩) f (by simp)

/-! ## 呼び出し -/

section Run
variable {st : St} {mode : IntMode}

/-- 配列の `to_s` は、表示の文字列を返し、状態を変えない。 -/
theorem arr_to_s_run {a : Nat} {ys : List Value} {t : String} (h : arrGet st.heap a = some ys)
    (ht : inspectTop? st.heap (.ref "Array" a) = some t) :
    arraySendO mode a "to_s" [] st = (.ok (.str t), st) := by
  simp [arraySendO, h, ht]

/-- 配列1つの `puts` は、その行を出す。 -/
theorem puts_arr_run {a : Nat} {ls : List String} (h : putsLinesTop? st.heap (.ref "Array" a) = some ls) :
    putsO [.ref "Array" a] st = (.ok .nil, { st with out := (ls.map (· ++ "\n")).reverse ++ st.out }) := by
  simp [putsO, h]

end Run

end SpinelSem
