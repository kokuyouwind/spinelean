import SpinelSem.EvalEqns

/-!
# Spinel モードの `String#to_c` の補題

docs/decisions/2026-12-20-stringio-utf8.md。Spinel モードで `to_c` を CRuby と同じ値にする文字列の条件 `strToCSpinelOk` は、
前の条件（数字・符号・`i`・空白だけの文字列）を含む広げた条件で、その条件と部分の範囲のもとで Spinel モードの値は CRuby モードの値と同じ。
-/

namespace SpinelSem

/-- 前の条件（数字・符号・`i`・空白だけ）の文字列は、広げた条件 `strToCSpinelOk` を満たす。 -/
theorem strToCSpinelOk_of_all (cs : List Char)
    (h : cs.all (fun c => compDigit c || c = '+' || c = '-' || c = 'i' || ratSpace c) = true) :
    strToCSpinelOk cs = true := by
  have ht : ∀ (p : Char → Bool) (l : List Char), l.all p = true → l.takeWhile p = l := by
    intro p l hl
    induction l with
    | nil => rfl
    | cons c l ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hl
      simp [hl.1, ih hl.2]
  simp only [strToCSpinelOk, ht _ cs h, List.drop_length]

/-- `strToCSpinelOk` を満たし、部分が int64 に入る Integer の組に読める文字列の `to_c` は、Spinel モードでも CRuby モードと同じ値。 -/
theorem strNumSend_to_c_spinel (s : String) (a b : Int) (hs : strToComp s.toList = .ok (.int a) (.int b))
    (hok : strToCSpinelOk s.toList = true) (ha : inInt64 a) (hb : inInt64 b) :
    strNumSend .spinel s "to_c" [] = strNumSend .cruby s "to_c" [] := by
  simp [strNumSend, hs, hok, ha, hb]

end SpinelSem
