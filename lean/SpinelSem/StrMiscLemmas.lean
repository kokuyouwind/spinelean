import SpinelSem.EvalEqns

/-!
# 添字の代入・dump・書記素の String のメソッドの補題

docs/decisions/2026-12-13-string-misc.md。`StrMiscOps.lean` の文字の並びの関数と、`strMiscSend` の `dump` の性質。
-/

namespace SpinelSem

/-- 書記素をつなぐと元の並び（`grapheme_clusters` は文字を落とさず、並べ替えない）。 -/
theorem asciiGraphemes_flatten (cs : List Char) : (asciiGraphemes cs).flatten = cs := by
  induction cs using asciiGraphemes.induct with
  | case1 => rfl
  | case2 cs ih => simp [asciiGraphemes, ih]
  | case3 c cs h ih =>
    rw [asciiGraphemes]
    · simp [ih]
    · exact h

/-- `s[i] = t`（0 ≤ i < 長さ）は i 番目の1文字を t にする。 -/
theorem strUpdate_index (cs t : List Char) (i : Nat) (h : i < cs.length) :
    strUpdate cs i 1 t = .ok (cs.take i ++ t ++ cs.drop (i + 1)) := by
  unfold strUpdate
  dsimp only
  rw [if_neg (show ¬ ((1 : Int) < 0) by omega),
    if_neg (show ¬ ((cs.length : Int) < i ∨ ((i : Int) < 0 ∧ (i : Int) + cs.length < 0)) by omega),
    if_neg (show ¬ ((i : Int) < 0) by omega),
    if_neg (show ¬ ((cs.length : Int) < 1 ∨ (cs.length : Int) < i + 1) by omega)]
  rfl

/-- `dumpChar` が次の文字を見るのは `#` のときだけで、そのときは `{` が来たときか来ないときと同じ。 -/
theorem dumpChar_nxt (c : Char) (nxt : Option Char) :
    dumpChar c nxt = dumpChar c none ∨ dumpChar c nxt = dumpChar c (some '{') := by
  by_cases hc : c = '#'
  · subst hc
    by_cases h : nxt = some '$' ∨ nxt = some '@' ∨ nxt = some '{'
    · right; simp [dumpChar, inspectChar?, h]
    · left; simp [dumpChar, inspectChar?, h]
  · left; simp [dumpChar, inspectChar?, hc]

/-- ASCII の1文字の `dumpChar` は ASCII（128 文字を `decide +kernel` で調べる）。 -/
theorem isAscii_dumpChar_of_lt : ∀ n, n < 128 →
    isAscii (dumpChar (Char.ofNat n) none) = true ∧ isAscii (dumpChar (Char.ofNat n) (some '{')) = true := by
  decide +kernel

theorem isAscii_dumpChar (c : Char) (hc : c.toNat < 128) (nxt : Option Char) : isAscii (dumpChar c nxt) = true := by
  have h := isAscii_dumpChar_of_lt c.toNat hc
  rw [Char.ofNat_toNat] at h
  rcases dumpChar_nxt c nxt with e | e <;> rw [e]
  · exact h.1
  · exact h.2

theorem isAscii_append (a b : String) : isAscii (a ++ b) = (isAscii a && isAscii b) := by
  simp [isAscii, List.all_append]

theorem isAscii_strDump_go (cs : List Char) (h : cs.all (·.toNat < 128) = true) :
    isAscii (strDump.go cs) = true := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [strDump.go, isAscii_append, isAscii_dumpChar c h.1, ih h.2]
    rfl

/-- **`dump` はいつも ASCII**: ASCII の文字列の `dump` は、ASCII の文字だけの文字列。 -/
theorem isAscii_strDump (s : String) (hs : isAscii s = true) : isAscii (strDump s) = true := by
  unfold strDump
  rw [isAscii_append, isAscii_append, isAscii_strDump_go _ hs]
  rfl

/-- 英数字と空白（`plainChar`）。 -/
def plainChar (c : Char) : Bool := c.isAlphanum || c == ' '

theorem dumpChar_plain_of_lt : ∀ n, n < 128 → plainChar (Char.ofNat n) = true →
    dumpChar (Char.ofNat n) none = String.singleton (Char.ofNat n) ∧
      dumpChar (Char.ofNat n) (some '{') = String.singleton (Char.ofNat n) := by
  decide +kernel

/-- `dumpChar` は、英数字と空白をそのまま書く。 -/
theorem dumpChar_plain (c : Char) (hc : plainChar c = true) (nxt : Option Char) :
    dumpChar c nxt = String.singleton c := by
  have hn : c.toNat < 128 := by
    simp only [plainChar, Char.isAlphanum, Char.isAlpha, Char.isUpper, Char.isLower, Char.isDigit, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases hc with ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | rfl
    all_goals first | decide | (simp only [UInt32.le_iff_toNat_le, Char.toNat] at h ⊢; simp at h ⊢; omega)
  have h := dumpChar_plain_of_lt c.toNat hn (by rw [Char.ofNat_toNat]; exact hc)
  rw [Char.ofNat_toNat] at h
  rcases dumpChar_nxt c nxt with e | e <;> rw [e]
  · exact h.1
  · exact h.2

theorem strDump_go_plain (cs : List Char) (h : cs.all plainChar = true) : strDump.go cs = String.ofList cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [strDump.go, dumpChar_plain c h.1, ih h.2]
    simp [String.ofList_cons]

/-- **英数字と空白だけの文字列の `dump`** は、引用符で囲んだだけのもの。 -/
theorem strDump_plain (s : String) (h : s.toList.all plainChar = true) : strDump s = "\"" ++ s ++ "\"" := by
  unfold strDump
  rw [strDump_go_plain _ h, String.ofList_toList]

/-- `s.dump`（ASCII の s）は `strDump s`。 -/
theorem evalSend_str_dump (m : IntMode) (s : String) (hs : isAscii s = true) :
    evalSend m (.str s) "dump" [] = .ok (.str (strDump s)) := by
  simp [evalSend, evalSendMore, strQueryNames, strMiscNames, strMiscSend, hs]

end SpinelSem
