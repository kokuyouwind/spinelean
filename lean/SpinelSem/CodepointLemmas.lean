import SpinelSem.Eval

/-! # 文字にならない番号の `chr("UTF-8")`（docs/decisions/2027-01-01-string-sharing.md）

例外の文は番号の範囲で変わる。CRuby の文が Spinel と違うのは、C の `unsigned int` の端の2つ（4294967294・4294967295）だけ。 -/

namespace SpinelSem

/-- 128 以上の番号の `chr("UTF-8")` は、範囲だけで決まる。 -/
theorem chr_utf8_big (mode : IntMode) (n : Int) (st : St) (h : 0x110000 ≤ n) :
    intChrO n (some (.str "UTF-8")) st mode =
      if mode = .cruby ∧ 2 ^ 32 - 2 ≤ n ∧ n < 2 ^ 32 then (.error (.exc "RangeError" s!"invalid codepoint {codeHex n} in UTF-8"), st)
      else (.error (chrRangeErr mode n), st) := by
  have h1 : ¬ (0 ≤ n ∧ n < 128) := by omega
  have h2 : n < 0 ∨ 0x110000 ≤ n := by omega
  have e : intChrO n (some (.str "UTF-8")) st mode =
      if 0 ≤ n ∧ n < 128 then liftE st (intChr n mode)
      else if mode = .cruby ∧ 2 ^ 32 - 2 ≤ n ∧ n < 2 ^ 32 then (.error (.exc "RangeError" s!"invalid codepoint {codeHex n} in UTF-8"), st)
      else if n < 0 ∨ 0x110000 ≤ n then (.error (chrRangeErr mode n), st)
      else if 0xD800 ≤ n ∧ n < 0xE000 then (.error (.exc "RangeError" s!"invalid codepoint {codeHex n} in UTF-8"), st)
      else (.ok (.str (String.singleton (Char.ofNat n.toNat))), st) := by
    with_unfolding_all rfl
  rw [e, ite_eq_right h1, ite_eq_left h2]

/-- 64 ビットに収まる、2^62 未満の番号の範囲の外の文は、CRuby と Spinel で同じ。 -/
theorem chrRangeErr_small (mode : IntMode) (n : Int) (h : 0 ≤ n) (h' : n < 2 ^ 62) :
    chrRangeErr mode n = .exc "RangeError" s!"{n} out of char range" := by
  have h1 : -(2 ^ 62) ≤ n ∧ n < 2 ^ 62 := by omega
  have h2 : int64Ok n = true := by
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    have : k ≤ 9223372036854775807 := by omega
    exact Nat.ble_eq_true_of_le this
  cases mode
  · simp only [chrRangeErr, decide_eq_true h1, ite_true]
  · simp only [chrRangeErr, h2, ite_true]

/-- **0x110000 から 2^32 - 3 までの番号は、CRuby と Spinel で同じ例外になる**。 -/
theorem chr_utf8_out (mode : IntMode) (n : Int) (st : St) (h : 0x110000 ≤ n) (h' : n < 2 ^ 32 - 2) :
    intChrO n (some (.str "UTF-8")) st mode = (.error (.exc "RangeError" s!"{n} out of char range"), st) := by
  rw [chr_utf8_big mode n st h, ite_eq_right (by omega), chrRangeErr_small mode n (by omega) (by omega)]

/-- **4294967294 と 4294967295 では、CRuby だけが `invalid codepoint` の文にする**。 -/
theorem chr_utf8_uint_edge (n : Int) (st : St) (h : 2 ^ 32 - 2 ≤ n) (h' : n < 2 ^ 32) :
    intChrO n (some (.str "UTF-8")) st .cruby = (.error (.exc "RangeError" s!"invalid codepoint {codeHex n} in UTF-8"), st) ∧
    intChrO n (some (.str "UTF-8")) st .spinel = (.error (.exc "RangeError" s!"{n} out of char range"), st) := by
  constructor
  · rw [chr_utf8_big _ n st (by omega), ite_eq_left ⟨rfl, h, h'⟩]
  · rw [chr_utf8_big _ n st (by omega), ite_eq_right (by simp), chrRangeErr_small _ n (by omega) (by omega)]

end SpinelSem
