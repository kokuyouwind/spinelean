import SpinelSem.Eval
import SpinelSem.SimpAttr

/-!
# 文字の集合・置き換え・数の読み取りの String のメソッドの補題

docs/decisions/2026-12-12-string-edits.md。`count`・`delete`・`tr`・`gsub` を `evalSend` に当てた形と、仕様に使う性質
（`count` の数と `delete` の長さの和は元の長さ、`tr` は長さを変えない、`lines` をつなぐと元の文字列、ROT13 は2回で元に戻る）。
-/

namespace SpinelSem

section Send
variable {m : IntMode}

theorem evalSend_str_count (s t : String) (ss : List (Bool × List Char)) (hs : isAscii s = true) (ht : isAscii t = true)
    (hb : '\\' ∉ t.toList) (hp : parseSels [t.toList] = .ok ss) :
    evalSend m (.str s) "count" [.str t] = .ok (.int (s.toList.filter (selsMem ss)).length) := by
  simp [evalSend, evalSendMore, strSendMore, strQueryNames, hs, strArgChars?, ht, withSels, hb, hp]

theorem evalSend_str_delete (s t : String) (ss : List (Bool × List Char)) (hs : isAscii s = true) (ht : isAscii t = true)
    (hb : '\\' ∉ t.toList) (hp : parseSels [t.toList] = .ok ss) :
    evalSend m (.str s) "delete" [.str t] = .ok (.str (String.ofList (s.toList.filter (fun c => !selsMem ss c)))) := by
  cases hc : s.toList <;> simp [evalSend, evalSendMore, strSendMore, strQueryNames, hs, strArgChars?, ht, withSels, hb, hp, hc]

theorem evalSend_str_tr (s a b : String) (sx rx : List Char) (neg : Bool) (hs : isAscii s = true) (ha : isAscii a = true)
    (hb : isAscii b = true) (hba : '\\' ∉ a.toList) (hbb : '\\' ∉ b.toList) (hne : b.toList ≠ [])
    (hsrc : parseSel a.toList = .ok (neg, sx)) (hrepl : trExpand b.toList = .ok rx) :
    evalSend m (.str s) "tr" [.str a, .str b] = .ok (.str (String.ofList (charsTr neg sx rx s.toList))) := by
  cases hc : s.toList <;>
    simp [evalSend, evalSendMore, strSendMore, strQueryNames, hs, strArgChars?, ha, hb, strTrE, hba, hbb, hne, hsrc, hrepl, hc,
      charsTr]

theorem evalSend_str_gsub (s t r : String) (hs : isAscii s = true) (ht : isAscii t = true) (hr : isAscii r = true)
    (hbs : '\\' ∉ r.toList) :
    evalSend m (.str s) "gsub" [.str t, .str r] = .ok (.str (String.ofList (charsGsub t.toList r.toList s.toList))) := by
  simp [evalSend, evalSendMore, strSendMore, strQueryNames, hs, strArgChars?, ht, hr, hbs]

end Send

/-- 集合に入る文字の数と、入らない文字の数の和は、元の長さ（`count` と `delete`）。 -/
theorem filter_length_add_not (p : Char → Bool) (cs : List Char) :
    (cs.filter p).length + (cs.filter (fun c => !p c)).length = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases h : p c <;> simp [List.filter_cons, h] <;> omega

/-- `tr` は長さを変えない。 -/
theorem charsTr_length (neg : Bool) (src repl cs : List Char) : (charsTr neg src repl cs).length = cs.length := by
  simp [charsTr]

/-- `lines` の行をつなぐと元の文字列。 -/
theorem charsLines_flatten (cs : List Char) : (charsLines cs).flatten = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : c = '\n'
    · simp [charsLines, h, ih]
    · cases hl : charsLines cs with
      | nil => simp [hl] at ih; simp [charsLines, h, hl, ih]
      | cons p ps =>
        simp only [hl, List.flatten_cons] at ih
        rw [show charsLines (c :: cs) = (c :: p) :: ps by simp [charsLines, h, hl]]
        simp [← ih]

/-- `lines` の行は、最後の行のほかはみな `\n` で終わる。 -/
theorem charsLines_ends (cs : List Char) :
    ∀ l ∈ (charsLines cs).dropLast, l.getLast? = some '\n' := by
  induction cs with
  | nil => simp [charsLines]
  | cons c cs ih =>
    by_cases h : c = '\n'
    · intro l hl
      simp only [charsLines, h, ite_true] at hl
      cases hc : charsLines cs with
      | nil => simp [hc] at hl
      | cons q qs =>
        rw [hc, List.dropLast_cons_of_ne_nil (by simp)] at hl
        rcases List.mem_cons.1 hl with rfl | hl
        · rfl
        · exact ih l (by rw [hc]; exact hl)
    · intro l hl
      cases hc : charsLines cs with
      | nil => simp [charsLines, h, hc] at hl
      | cons p ps =>
        simp only [charsLines, h, ite_false, hc] at hl
        cases ps with
        | nil => simp at hl
        | cons q qs =>
          rw [List.dropLast_cons_of_ne_nil (by simp)] at hl
          rcases List.mem_cons.1 hl with rfl | hl
          · have hp := ih p (by rw [hc, List.dropLast_cons_of_ne_nil (by simp)]; simp)
            cases p with
            | nil => simp at hp
            | cons x xs => simp [List.getLast?_cons] at hp ⊢; exact hp
          · exact ih l (by rw [hc, List.dropLast_cons_of_ne_nil (by simp)]; exact List.mem_cons_of_mem _ hl)

/-! ## ROT13（`tr("A-Za-z", "N-ZA-Mn-za-m")`） -/

/-- `"A-Za-z"` を広げた文字の並び。 -/
def rot13Src : List Char := charRange 'A' 'Z' ++ charRange 'a' 'z'

/-- `"N-ZA-Mn-za-m"` を広げた文字の並び。 -/
def rot13Repl : List Char := charRange 'N' 'Z' ++ charRange 'A' 'M' ++ charRange 'n' 'z' ++ charRange 'a' 'm'

theorem parseSel_rot13 : parseSel "A-Za-z".toList = .ok (false, rot13Src) := by rfl

theorem trExpand_rot13 : trExpand "N-ZA-Mn-za-m".toList = .ok rot13Repl := by rfl

/-- ROT13 で1文字を写したもの。 -/
def rot13Char (c : Char) : Char := (trMap false rot13Src rot13Repl c).getD c

/-- ASCII の文字は、ROT13 で2回写すと元に戻る（128 文字をカーネルが調べる）。 -/
theorem rot13Char_rot13Char_fin : ∀ i : Fin 128, rot13Char (rot13Char (Char.ofNat i)) = Char.ofNat i := by
  decide +kernel

theorem rot13Char_rot13Char {c : Char} (h : c.toNat < 128) : rot13Char (rot13Char c) = c := by
  have := rot13Char_rot13Char_fin ⟨c.toNat, h⟩
  simpa using this

/-- ASCII の文字の並びは、ROT13 で2回写すと元に戻る。 -/
theorem charsTr_rot13_rot13 (cs : List Char) (h : ∀ c ∈ cs, c.toNat < 128) :
    charsTr false rot13Src rot13Repl (charsTr false rot13Src rot13Repl cs) = cs := by
  simp only [charsTr, List.map_map]
  conv => rhs; rw [← List.map_id cs]
  exact List.map_congr_left (fun c hc => rot13Char_rot13Char (h c hc))

/-- ASCII の String の文字はみな 128 より小さい番号。 -/
theorem isAscii_lt {s : String} (h : isAscii s = true) : ∀ c ∈ s.toList, c.toNat < 128 := by
  simpa [isAscii] using h

/-- ROT13 の結果も ASCII。 -/
theorem rot13Char_lt {c : Char} (h : c.toNat < 128) : (rot13Char c).toNat < 128 := by
  have : ∀ i : Fin 128, (rot13Char (Char.ofNat i)).toNat < 128 := by decide +kernel
  simpa using this ⟨c.toNat, h⟩

/-- ASCII の String を ROT13 で写した結果も ASCII。 -/
theorem isAscii_rot13 {s : String} (h : isAscii s = true) :
    isAscii (String.ofList (charsTr false rot13Src rot13Repl s.toList)) = true := by
  have hl := isAscii_lt h
  simp only [isAscii, String.toList_ofList, List.all_eq_true, decide_eq_true_eq, charsTr, List.mem_map]
  rintro _ ⟨c, hc, rfl⟩
  exact rot13Char_lt (hl c hc)

end SpinelSem
