import SpinelSem.ByteStrLemmas
/-!
# `append_as_bytes` で組み立てる1文字の補題

docs/decisions/2026-12-22-stringio-close-sides.md。`StringIO#ungetc(n)` は、符号位置 `n` の文字を UTF-8 のバイト（`codeBytes n`。
Eval.lean の式 `sioCodeE` と同じ計算）にして `append_as_bytes` に渡す。その結果がちょうど符号位置 `n` の1文字になることを示す。
-/

namespace SpinelSem

/-- 符号位置 `n`（0x80 以上）の UTF-8 のバイト（`sioCodeE` が `append_as_bytes` に渡す Integer）。 -/
def codeBytes (n : Nat) : List Nat :=
  if n < 0x800 then [0xC0 + n / 64, 0x80 + n / 1 % 64]
  else if n < 0x10000 then [0xE0 + n / 4096, 0x80 + n / 64 % 64, 0x80 + n / 1 % 64]
  else [0xF0 + n / 262144, 0x80 + n / 4096 % 64, 0x80 + n / 64 % 64, 0x80 + n / 1 % 64]

/-- 組み立てたバイトは、文字 `c` の UTF-8 のバイト。 -/
theorem codeBytes_eq (c : Char) (h : 0x80 ≤ c.toNat) :
    (codeBytes c.toNat).map UInt8.ofNat = String.utf8EncodeChar c := by
  have hc : c.toNat < 0x110000 := by
    have := c.valid; simp only [UInt32.isValidChar, Nat.isValidChar] at this
    show c.val.toNat < _
    omega
  have hv : c.val.toNat = c.toNat := rfl
  unfold codeBytes String.utf8EncodeChar
  simp only [hv]
  generalize c.toNat = n at *
  have e : ∀ a b : Nat, a = b → UInt8.ofNat a = UInt8.ofNat b := fun _ _ h => by rw [h]
  split
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [List.map]
    rw [e _ (n / 64 % 0x20 + 0xc0) (by omega), e (0x80 + n / 1 % 64) (n % 0x40 + 0x80) (by omega)]
  · split
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      simp only [List.map]
      rw [e _ (n / 4096 % 0x10 + 0xe0) (by omega), e (0x80 + n / 64 % 64) (n / 64 % 0x40 + 0x80) (by omega),
        e (0x80 + n / 1 % 64) (n % 0x40 + 0x80) (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      simp only [List.map]
      rw [e _ (n / 262144 % 0x08 + 0xf0) (by omega), e (0x80 + n / 4096 % 64) (n / 4096 % 0x40 + 0x80) (by omega),
        e (0x80 + n / 64 % 64) (n / 64 % 0x40 + 0x80) (by omega), e (0x80 + n / 1 % 64) (n % 0x40 + 0x80) (by omega)]

/-- 組み立てたバイトは正しい UTF-8 で、読むと文字 `c` 1つの文字列。 -/
theorem bytesUtf8?_codeBytes (c : Char) (h : 0x80 ≤ c.toNat) :
    bytesUtf8? (codeBytes c.toNat) = some (String.singleton c) := by
  have hb : (⟨((codeBytes c.toNat).map UInt8.ofNat).toArray⟩ : ByteArray) = (String.singleton c).toByteArray := by
    rw [codeBytes_eq c h, String.toByteArray_singleton, List.utf8Encode_singleton]
    exact ByteArray.ext (by rw [List.data_toByteArray])
  unfold bytesUtf8? String.fromUTF8?
  rw [hb]
  rw [dite_eq_left (String.singleton c).isValidUTF8, String.fromUTF8_eq_ofByteArray]

theorem strBytesRaw_ints (bs : List Nat) (hb : ∀ b ∈ bs, b < 256) :
    strBytesRaw (bs.map fun b : Nat => Value.int b) = some bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have h1 := hb b (by simp)
    simp only [List.map, strBytesRaw, ih fun x hx => hb x (by simp [hx]), Option.map]
    congr 2
    omega

/-- `append_as_bytes` に `codeBytes` のバイトを渡すと、文字 `c` を1つ足す。 -/
theorem strBytesJoin_codeBytes (c : Char) (h : 0x80 ≤ c.toNat) :
    strBytesJoin ((codeBytes c.toNat).map fun b : Nat => Value.int b) = .ok (String.singleton c) := by
  have hc : c.toNat < 0x110000 := by
    have := c.valid; simp only [UInt32.isValidChar, Nat.isValidChar] at this
    show c.val.toNat < _
    omega
  have hb : ∀ b ∈ codeBytes c.toNat, b < 256 := by
    intro b
    unfold codeBytes
    split
    · simp; omega
    · split <;> (simp; omega)
  have hraw := strBytesRaw_ints _ hb
  have herr : ∃ e, strBytesPieces ((codeBytes c.toNat).map fun b : Nat => Value.int b) = .error e := by
    have : ∃ b bs, codeBytes c.toNat = b :: bs ∧ 128 ≤ b ∧ b < 256 := by
      unfold codeBytes
      split
      · exact ⟨_, _, rfl, by omega, by omega⟩
      · split
        · exact ⟨_, _, rfl, by omega, by omega⟩
        · exact ⟨_, _, rfl, by omega, by omega⟩
    obtain ⟨b, bs, hbs, h1, h2⟩ := this
    rw [hbs]
    refine ⟨.outOfModel "String#append_as_bytes of a byte above 127 (an invalid UTF-8 string)", ?_⟩
    simp only [List.map, strBytesPieces]
    rw [ite_eq_right (by omega)]
  obtain ⟨e, he⟩ := herr
  unfold strBytesJoin
  rw [he]
  simp only [hraw, Option.bind, bytesUtf8?_codeBytes c h]

end SpinelSem
