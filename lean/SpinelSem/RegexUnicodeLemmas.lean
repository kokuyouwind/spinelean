import SpinelSem.RegexOps

/-! # ASCII でない文字と照合する正規表現の補題

docs/decisions/2026-12-25-regexp-unicode.md。照合できる文字列の条件（`ReProg.okOn`）と、同じ名前の組がいくつもあるときの組の番号（`reNameCap`）。 -/

namespace SpinelSem

/-- **ASCII だけの文字列はいつでも照合できる**: `i` を付けた正規表現でも、`\X` を含む正規表現でも。 -/
theorem ReProg.okOn_of_ascii (p : ReProg) (s : List Char) (h : s.all (·.toNat < 128) = true) : p.okOn s = true := by
  simp [ReProg.okOn, h]

/-- **`i` も `\X` もない正規表現は、どの文字列とも照合できる。** -/
theorem ReProg.okOn_of_plain (p : ReProg) (s : List Char) (hf : p.foldsCase = false) (hx : p.asciiOnly = false) :
    p.okOn s = true := by
  simp [ReProg.okOn, hf, hx]

/-- **`reNameCap` が返す番号の組の名前は、探した名前。** -/
theorem reNameCap_get (names : List String) (caps : ReCaps) (nm : String) (g : Nat) (h : reNameCap names caps nm = some g) :
    1 ≤ g ∧ names[g - 1]? = some nm := by
  have hg : g ∈ (names.zipIdx.filter (·.1 == nm)).map (·.2 + 1) := by
    simp only [reNameCap, Option.orElse_eq_or, Option.or_eq_some_iff] at h
    rcases h with h | ⟨_, h⟩
    · exact (List.mem_filter.1 (List.mem_of_getLast? h)).1
    · exact List.mem_of_getLast? h
  obtain ⟨⟨x, i⟩, hm, rfl⟩ := List.mem_map.1 hg
  obtain ⟨hm, hx⟩ := List.mem_filter.1 hm
  have := List.mk_mem_zipIdx_iff_getElem?.1 hm
  simp only [beq_iff_eq] at hx
  subst hx
  simpa using this

/-- **当たっている組が優先**: `reNameCap` が返した番号の組が当たっていなければ、その名前の組はどれも当たっていない。 -/
theorem reNameCap_unmatched (names : List String) (caps : ReCaps) (nm : String) (g i : Nat)
    (h : reNameCap names caps nm = some g) (hg : (caps[g]?.getD none) = none) (hi : names[i]? = some nm) :
    (caps[i + 1]?.getD none) = none := by
  have hmem : i + 1 ∈ (names.zipIdx.filter (·.1 == nm)).map (·.2 + 1) :=
    List.mem_map.2 ⟨(nm, i), List.mem_filter.2 ⟨List.mk_mem_zipIdx_iff_getElem?.2 hi, by simp⟩, rfl⟩
  simp only [reNameCap, Option.orElse_eq_or, Option.or_eq_some_iff] at h
  rcases h with h | ⟨h, _⟩
  · have := (List.mem_filter.1 (List.mem_of_getLast? h)).2
    simp [hg] at this
  · rw [List.getLast?_eq_none_iff] at h
    have := (List.filter_eq_nil_iff.1 h) (i + 1) hmem
    cases hc : caps[i + 1]?.getD none <;> simp_all

end SpinelSem
