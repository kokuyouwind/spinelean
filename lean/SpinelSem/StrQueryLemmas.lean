import SpinelSem.BoundaryLemmas

/-!
# String と Symbol の問い合わせと新しい String を返すメソッドの補題

docs/decisions/2026-12-11-string-queries.md。`strSendMore`・`symSendMore` のメソッドを `evalSend` に当てた形と、仕様に使う性質
（`strip` の結果は前後に空白を持たず、もう一度 `strip` しても変わらない。`rjust` の結果は幅か元の長さの長さで、元の文字列で終わる）。
-/

namespace SpinelSem

section Send
variable {m : IntMode}

theorem evalSend_str_strip (s : String) (h : isAscii s = true) :
    evalSend m (.str s) "strip" [] = .ok (.str (String.ofList (charsRstrip (charsLstrip s.toList)))) := by
  simp [evalSend, evalSendMore, strSendMore, strQueryNames, h]

/-! レシーバと引数の文字列は ASCII でない文字を含んでもよい（`*_utf8`。docs/decisions/2026-12-17-utf8-args.md）。
ASCII の前提つきの補題は、それらの系として残した。 -/

theorem evalSend_str_start_with_utf8 (s t : String) :
    evalSend m (.str s) "start_with?" [.str t] = .ok (.bool (t.toList.isPrefixOf s.toList)) := by
  simp [evalSend, evalSendMore, strSendMore, strQueryNames, strUtf8Names, strArgChars?]

theorem evalSend_str_end_with_utf8 (s t : String) :
    evalSend m (.str s) "end_with?" [.str t] = .ok (.bool (t.toList.isSuffixOf s.toList)) := by
  simp [evalSend, evalSendMore, strSendMore, strQueryNames, strUtf8Names, strArgChars?]

/-- `ljust`・`rjust`・`center` の幅 w が `long` に収まり、2^30 以下なら、例外にも意味論の対象外にもならない。 -/
theorem justErr?_none {which : Nat} {cs p : List Char} {w : Int} {mode : IntMode} (h0 : -9223372036854775808 ≤ w) (h1 : w ≤ 2 ^ 30) :
    justErr? which cs w p mode = none := by
  have hl : int64Ok w = true := by rw [int64Ok_eq, inInt64_iff]; omega
  unfold justErr?
  split
  · rfl
  · rw [hl]
    simp only [Bool.true_eq_false, ite_false]
    rw [ite_eq_left (by omega)]

/-- 詰め物が ASCII だけなら `justCut` にならない。 -/
theorem justCut_ascii {which : Nat} {cs : List Char} {p : String} {w : Int} (hp : isAscii p = true) :
    justCut which cs w p.toList = false := by
  have h : (p.toList.all fun c => decide (c.toNat < 128)) = true := by simpa [isAscii] using hp
  simp [justCut, h]

theorem evalSend_str_rjust_utf8 (s p : String) (w : Int) (hne : p.isEmpty = false)
    (h0 : -9223372036854775808 ≤ w) (h1 : w ≤ 2 ^ 30) (hc : justCut 1 s.toList w p.toList = false) :
    evalSend m (.str s) "rjust" [.int w, .str p] = .ok (.str (String.ofList (charsJust 1 s.toList w p.toList))) := by
  have hw : inInt64 w = true := (inInt64_iff w).2 (by omega)
  simp [evalSend, evalSendMore, strSendMore, strQueryNames, strUtf8Names, strJustE, strJustE.justE, justErr?_none h0 h1, hc, hne, hw]

theorem evalSend_str_ljust_utf8 (s p : String) (w : Int) (hne : p.isEmpty = false)
    (h0 : -9223372036854775808 ≤ w) (h1 : w ≤ 2 ^ 30) (hc : justCut 0 s.toList w p.toList = false) :
    evalSend m (.str s) "ljust" [.int w, .str p] = .ok (.str (String.ofList (charsJust 0 s.toList w p.toList))) := by
  have hw : inInt64 w = true := (inInt64_iff w).2 (by omega)
  simp [evalSend, evalSendMore, strSendMore, strQueryNames, strUtf8Names, strJustE, strJustE.justE, justErr?_none h0 h1, hc, hne, hw]

theorem evalSend_str_start_with (s t : String) (_h : isAscii s = true) (_ht : isAscii t = true) :
    evalSend m (.str s) "start_with?" [.str t] = .ok (.bool (t.toList.isPrefixOf s.toList)) :=
  evalSend_str_start_with_utf8 s t

theorem evalSend_str_end_with (s t : String) (_h : isAscii s = true) (_ht : isAscii t = true) :
    evalSend m (.str s) "end_with?" [.str t] = .ok (.bool (t.toList.isSuffixOf s.toList)) :=
  evalSend_str_end_with_utf8 s t

theorem evalSend_str_rjust (s p : String) (w : Int) (_h : isAscii s = true) (_hp : isAscii p = true)
    (hne : p.isEmpty = false) (h0 : -9223372036854775808 ≤ w) (h1 : w ≤ 2 ^ 30) :
    evalSend m (.str s) "rjust" [.int w, .str p] = .ok (.str (String.ofList (charsJust 1 s.toList w p.toList))) :=
  evalSend_str_rjust_utf8 s p w hne h0 h1 (justCut_ascii _hp)

theorem evalSend_str_ljust (s p : String) (w : Int) (_h : isAscii s = true) (_hp : isAscii p = true)
    (hne : p.isEmpty = false) (h0 : -9223372036854775808 ≤ w) (h1 : w ≤ 2 ^ 30) :
    evalSend m (.str s) "ljust" [.int w, .str p] = .ok (.str (String.ofList (charsJust 0 s.toList w p.toList))) :=
  evalSend_str_ljust_utf8 s p w hne h0 h1 (justCut_ascii _hp)

theorem evalSend_str_capitalize (s : String) (h : isAscii s = true) :
    evalSend m (.str s) "capitalize" [] = .ok (.str (String.ofList (charsCapitalize s.toList))) := by
  simp [evalSend, evalSendMore, strSendMore, strQueryNames, h]

@[rubym] theorem evalSend_sym_name (s : String) : evalSend m (.sym s) "name" [] = .ok (.str s) := by
  simp [evalSend, evalSendMore, symSendMore, symQueryNames]

end Send

/-! ## ASCII のまま -/

theorem isAscii_ofList {l : List Char} : isAscii (String.ofList l) = l.all (·.toNat < 128) := by
  simp [isAscii]

theorem all_of_subset {l l' : List Char} (h : l ⊆ l') (h' : l'.all (·.toNat < 128) = true) : l.all (·.toNat < 128) = true := by
  simp only [List.all_eq_true] at *
  exact fun c hc => h' c (h hc)

theorem charsLstrip_subset (cs : List Char) : charsLstrip cs ⊆ cs := (List.dropWhile_suffix _).subset

theorem charsRstrip_subset (cs : List Char) : charsRstrip cs ⊆ cs := by
  intro c hc
  simp only [charsRstrip, List.mem_reverse] at hc
  exact List.mem_reverse.mp ((List.dropWhile_suffix _).subset hc)

/-- `strip` の結果も ASCII。 -/
theorem isAscii_strip {s : String} (h : isAscii s = true) :
    isAscii (String.ofList (charsRstrip (charsLstrip s.toList))) = true := by
  rw [isAscii_ofList]
  exact all_of_subset (fun c hc => charsLstrip_subset _ (charsRstrip_subset _ hc)) h

/-! ## strip -/

theorem dropWhile_idem (p : Char → Bool) (l : List Char) : (l.dropWhile p).dropWhile p = l.dropWhile p := by
  have h := List.head?_dropWhile_not p l
  generalize l.dropWhile p = r at h
  cases r with
  | nil => rfl
  | cons x xs => simp only [List.head?_cons] at h; simp [h]

/-- 先頭が空白でない並びの `rstrip` は、先頭を残す。 -/
theorem charsRstrip_cons {x : Char} (xs : List Char) (hx : isStripChar x = false) :
    charsRstrip (x :: xs) = x :: charsRstrip xs := by
  simp only [charsRstrip, List.reverse_cons, List.dropWhile_append]
  split
  · rename_i he
    simp [hx, List.isEmpty_iff.mp he]
  · simp

theorem charsLstrip_rstrip_lstrip (cs : List Char) :
    charsLstrip (charsRstrip (charsLstrip cs)) = charsRstrip (charsLstrip cs) := by
  have h := List.head?_dropWhile_not isStripChar cs
  unfold charsLstrip at *
  generalize cs.dropWhile isStripChar = r at h
  cases r with
  | nil => simp [charsRstrip]
  | cons x xs =>
    simp only [List.head?_cons] at h
    rw [charsRstrip_cons xs h]
    simp [h]

theorem charsRstrip_idem (cs : List Char) : charsRstrip (charsRstrip cs) = charsRstrip cs := by
  simp [charsRstrip, dropWhile_idem]

/-- **`strip` の結果は先頭に空白・NUL を持たない**（`lstrip` しても変わらない）。 -/
theorem strip_lstrip (cs : List Char) :
    charsLstrip (charsRstrip (charsLstrip cs)) = charsRstrip (charsLstrip cs) := charsLstrip_rstrip_lstrip cs

/-- **`strip` の結果は末尾に空白・NUL を持たない**（`rstrip` しても変わらない）。 -/
theorem strip_rstrip (cs : List Char) :
    charsRstrip (charsRstrip (charsLstrip cs)) = charsRstrip (charsLstrip cs) := charsRstrip_idem _

/-- **`strip` を2度しても1度と同じ。** -/
theorem strip_strip (cs : List Char) :
    charsRstrip (charsLstrip (charsRstrip (charsLstrip cs))) = charsRstrip (charsLstrip cs) := by
  rw [strip_lstrip, strip_rstrip]

/-- `strip` の結果の先頭の文字は空白・NUL でない。 -/
theorem strip_head {cs : List Char} {c : Char} (h : (charsRstrip (charsLstrip cs)).head? = some c) : isStripChar c = false := by
  have := List.head?_dropWhile_not isStripChar (charsRstrip (charsLstrip cs))
  rw [← charsLstrip, strip_lstrip, h] at this
  exact this

/-- `strip` の結果の最後の文字は空白・NUL でない。 -/
theorem strip_last {cs : List Char} {c : Char} (h : (charsRstrip (charsLstrip cs)).getLast? = some c) :
    isStripChar c = false := by
  have := List.head?_dropWhile_not isStripChar (charsRstrip (charsLstrip cs)).reverse
  have e : (charsRstrip (charsLstrip cs)).reverse.dropWhile isStripChar = (charsRstrip (charsLstrip cs)).reverse := by
    have := congrArg List.reverse (strip_rstrip cs)
    simpa [charsRstrip] using this
  rw [e, List.head?_reverse, h] at this
  exact this

/-! ## ljust・rjust -/

theorem padChars_length {p : List Char} (hp : p ≠ []) (k : Nat) : (padChars p k).length = k := by
  have hl : 0 < p.length := List.length_pos_iff.mpr hp
  simp [padChars]
  have : k ≤ (k / p.length + 1) * p.length := by
    have := Nat.lt_div_mul_add hl (a := k)
    rw [Nat.add_mul, Nat.one_mul]; omega
  omega

/-- **`rjust` の長さ**: 幅 w が元の長さ以下なら元の長さ、そうでなければ w（詰め物が空でないとき）。 -/
theorem rjust_length (cs : List Char) (w : Int) {p : List Char} (hp : p ≠ []) :
    (charsJust 1 cs w p).length = if w ≤ cs.length then cs.length else w.toNat := by
  unfold charsJust
  split
  · rfl
  · simp only [show (1 = 0) = False by decide, ite_false, ite_true, List.length_append, padChars_length hp]
    omega

/-- **`rjust` の結果は元の文字列で終わる。** -/
theorem rjust_suffix (cs : List Char) (w : Int) (p : List Char) : cs <:+ charsJust 1 cs w p := by
  unfold charsJust
  split
  · exact List.suffix_refl _
  · simp only [show (1 = 0) = False by decide, ite_false, ite_true]
    exact List.suffix_append _ _

/-- **`rjust` の詰め物の部分は、詰め物の文字だけ。** -/
theorem rjust_pad_mem (cs : List Char) (w : Int) (p : List Char) {c : Char}
    (h : c ∈ (charsJust 1 cs w p).take ((charsJust 1 cs w p).length - cs.length)) : c ∈ p := by
  unfold charsJust at h
  split at h
  · simp at h
  · simp only [show (1 = 0) = False by decide, ite_false, ite_true, List.length_append, Nat.add_sub_cancel,
      List.take_left' rfl] at h
    simp only [padChars] at h
    have := List.mem_of_mem_take h
    simp only [List.mem_flatten, List.mem_replicate] at this
    obtain ⟨l, ⟨-, rfl⟩, hl⟩ := this
    exact hl

end SpinelSem
