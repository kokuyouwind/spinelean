import SpinelSem.StringLemmas

/-!
# ASCII でない文字（UTF-8）を含む文字列の補題

docs/decisions/2026-12-17-utf8-strings.md。意味論の文字列 `Value.str` は Lean の `String`（Unicode のスカラー値の並びで、
いつも正しい UTF-8）のまま、リテラルの「ASCII だけ」の制約を外した。

- リテラル・引数の文字列: ASCII の前提のない `strLit_run_utf8`・`denoteArgs_str_utf8`（前提のある `strLit_run`・`denoteArgs_str` は
  そのまま残る。新しい補題から前提を捨てれば従う）
- 橋渡し: バイトで数える操作（`bytesize`）は、ASCII の文字列では文字で数えた値と同じ（`utf8ByteSize_of_ascii`）
-/

namespace SpinelSem

section Run
variable {c : Ctx} {st : St}

/-- 文字列リテラルは、どんな文字列でもそのまま値になる。 -/
theorem evalStr_utf8 (s : String) : evalStr s = .ok (.str s) := rfl

theorem strLit_run_utf8 (s : String) : strLit s c st = (.ok (.str s), st) := by
  simp [strLit, evalStr_utf8, liftE]

/-- 文字列リテラル1つの引数は、状態を変えずにその文字列になる（ASCII でなくてよい）。 -/
theorem denoteArgs_str_utf8 (s : String) (call : Callee) (c : Ctx) (st : St) :
    denoteArgs call [.str s] c st = (.ok [.str s], st) := by
  simp [denoteArgs_cons, denote_str, evalStr_utf8, liftE, denoteArgs_nil]

end Run

/-! ## バイトの数（`String#bytesize`） -/

theorem size_utf8Encode (l : List Char) : l.utf8Encode.size = (l.map Char.utf8Size).sum := by
  induction l with
  | nil => simp [List.utf8Encode_nil]
  | cons c l ih =>
    rw [List.utf8Encode_cons, ByteArray.size_append, ih, List.utf8Encode_singleton]
    simp [List.size_toByteArray, String.length_utf8EncodeChar]

/-- UTF-8 のバイトの数は、文字ごとのバイトの数（1〜4）の和。 -/
theorem utf8ByteSize_eq_sum (s : String) : s.utf8ByteSize = (s.toList.map Char.utf8Size).sum := by
  have : s.utf8ByteSize = (String.ofList s.toList).utf8ByteSize := by rw [String.ofList_toList]
  rw [this, String.utf8ByteSize, String.toByteArray_ofList, size_utf8Encode]

theorem utf8Size_of_lt {c : Char} (h : c.toNat < 128) : c.utf8Size = 1 := by
  rw [Char.utf8Size_eq_one_iff, UInt32.le_iff_toNat_le]
  have : c.val.toNat < 128 := h
  show c.val.toNat ≤ 127
  omega

/-- **橋渡し**: ASCII の文字列では、バイトの数は文字の数と同じ（`bytesize` を UTF-8 で数えるように変えても、
ASCII の文字列についての今までの計算はそのまま）。 -/
theorem utf8ByteSize_of_ascii {s : String} (h : isAscii s = true) : s.utf8ByteSize = s.length := by
  rw [utf8ByteSize_eq_sum, ← String.length_toList]
  unfold isAscii at h
  generalize s.toList = l at h
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.map_cons, List.sum_cons, utf8Size_of_lt h.1, ih h.2, List.length_cons]
    omega

/-- `bytesize` は UTF-8 のバイトの数（例: `"héllo日本".bytesize` は 12、`length` は 7）。 -/
theorem strSendMore_bytesize (s : String) : strSendMore s "bytesize" [] = .ok (.int s.utf8ByteSize) := by
  simp [strSendMore, strUtf8Names]

example : strSendMore "héllo日本" "bytesize" [] = .ok (.int 12) := by
  rw [strSendMore_bytesize, show "héllo日本".utf8ByteSize = 12 by decide]; rfl

example : evalSend .cruby (.str "héllo日本") "length" [] = .ok (.int 7) := by
  rw [show evalSend .cruby (.str "héllo日本") "length" [] = .ok (.int "héllo日本".length) from rfl,
    show "héllo日本".length = 7 by decide]; rfl

end SpinelSem
