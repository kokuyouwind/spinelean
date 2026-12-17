import SpinelSem.Eval
import SpinelSem.StrQueryLemmas
import SpinelSem.BuiltinLemmas

/-!
# Unicode の大文字・小文字の補題

docs/decisions/2026-12-18-utf8-case-inspect.md。`UnicodeCaseOps.lean` の1文字の写しは、ASCII の文字では評価器が ASCII の文字列に
使う写し（`Char.toUpper` など）と同じ（128 文字を `decide +kernel` で調べる）。そのため `upcase`・`downcase`・`capitalize`・
`swapcase`・`casecmp?` は、ASCII かどうかによらず Unicode の写しで書ける（`*_utf8`）。ASCII の前提つきの補題はその系。
-/

namespace SpinelSem

theorem uc_ascii_of_lt : ∀ n, n < 128 →
    ucUpper (Char.ofNat n) = [(Char.ofNat n).toUpper] ∧ ucLower (Char.ofNat n) = [(Char.ofNat n).toLower] ∧
    ucTitle (Char.ofNat n) = [(Char.ofNat n).toUpper] ∧ ucSwap (Char.ofNat n) = [swapCaseChar (Char.ofNat n)] ∧
    ucFold (Char.ofNat n) = [(Char.ofNat n).toLower] := by
  decide +kernel

/-- ASCII の文字の Unicode の写しは、ASCII の写しの1文字。 -/
theorem uc_ascii (c : Char) (hc : c.toNat < 128) :
    ucUpper c = [c.toUpper] ∧ ucLower c = [c.toLower] ∧ ucTitle c = [c.toUpper] ∧ ucSwap c = [swapCaseChar c] ∧
    ucFold c = [c.toLower] := by
  have h := uc_ascii_of_lt c.toNat hc
  rwa [Char.ofNat_toNat] at h

theorem flatMap_ascii {cs : List Char} (h : cs.all (·.toNat < 128) = true) {f : Char → List Char} {g : Char → Char}
    (hfg : ∀ c, c.toNat < 128 → f c = [g c]) : cs.flatMap f = cs.map g := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [List.flatMap_cons, hfg c h.1, ih h.2]

section Send
variable {m : IntMode}

theorem evalSend_upcase_utf8 (s : String) :
    evalSend m (.str s) "upcase" [] = .ok (.str (String.ofList (s.toList.flatMap ucUpper))) := by
  by_cases h : isAscii s = true
  · rw [evalSend_upcase h, flatMap_ascii h (fun c hc => (uc_ascii c hc).1)]
  · simp [evalSend, h]

theorem evalSend_downcase_utf8 (s : String) :
    evalSend m (.str s) "downcase" [] = .ok (.str (String.ofList (s.toList.flatMap ucLower))) := by
  by_cases h : isAscii s = true
  · rw [evalSend_downcase h, flatMap_ascii h (fun c hc => (uc_ascii c hc).2.1)]
  · simp [evalSend, h]

theorem evalSend_str_capitalize_utf8 (s : String) :
    evalSend m (.str s) "capitalize" [] = .ok (.str (String.ofList (ucCapitalize s.toList))) := by
  by_cases h : isAscii s = true
  · rw [evalSend_str_capitalize s h]
    have h' := h
    simp only [isAscii] at h'
    cases e : s.toList with
    | nil => rfl
    | cons c cs =>
      rw [e] at h'
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h'
      simp [charsCapitalize, ucCapitalize, (uc_ascii c h'.1).2.2.1,
        flatMap_ascii h'.2 (fun c hc => (uc_ascii c hc).2.1)]
  · simp [evalSend, evalSendMore, strSendMore, strQueryNames, strUtf8Names, h]

theorem evalSend_str_swapcase_utf8 (s : String) :
    evalSend m (.str s) "swapcase" [] = .ok (.str (String.ofList (s.toList.flatMap ucSwap))) := by
  by_cases h : isAscii s = true
  · simp [evalSend, evalSendMore, strSendMore, strQueryNames, strUtf8Names, h,
      flatMap_ascii h (fun c hc => (uc_ascii c hc).2.2.2.1)]
  · simp [evalSend, evalSendMore, strSendMore, strQueryNames, strUtf8Names, h]

theorem evalSend_str_casecmpP_utf8 (s t : String) :
    evalSend m (.str s) "casecmp?" [.str t] = .ok (.bool (ucCasecmpP s.toList t.toList)) := by
  by_cases h : isAscii s = true ∧ isAscii t = true
  · have e1 := flatMap_ascii h.1 (fun c hc => (uc_ascii c hc).2.2.2.2)
    have e2 := flatMap_ascii h.2 (fun c hc => (uc_ascii c hc).2.2.2.2)
    simp [evalSend, evalSendMore, strSendMore, strQueryNames, strUtf8Names, h, ucCasecmpP, e1, e2]
  · by_cases hs : isAscii s = true
    · have ht : isAscii t = false := by simpa [hs] using h
      simp [evalSend, evalSendMore, strSendMore, strQueryNames, strUtf8Names, hs, ht]
    · simp [evalSend, evalSendMore, strSendMore, strQueryNames, strUtf8Names, hs]

/-- `s.dump` は ASCII でない文字列でも `strDump s`（ASCII でない文字は `\u` にする）。 -/
theorem evalSend_str_dump_utf8 (s : String) : evalSend m (.str s) "dump" [] = .ok (.str (strDump s)) := by
  simp [evalSend, evalSendMore, strQueryNames, strMiscNames, strMiscSend]

end Send

end SpinelSem
