import SpinelSem.Eval
import SpinelSem.RubyMLemmas
import SpinelSem.StrUtf8Lemmas
/-!
# バイト列の String の補題

docs/decisions/2026-12-19-byte-strings.md。`.str` の UTF-8 のバイト（`strBytes`）と、バイトから文字列に戻す `bytesUtf8?`（Lean のコアの
`String.fromUTF8?`）の関係と、`byteslice` の結果の形。
-/

namespace SpinelSem

/-- UTF-8 のバイトは 256 より小さい。 -/
theorem strBytes_lt (s : String) : ∀ b ∈ strBytes s, b < 256 := by
  intro b hb
  simp only [strBytes, List.mem_map] at hb
  obtain ⟨x, _, rfl⟩ := hb
  exact x.toNat_lt

/-- バイト数は `utf8ByteSize`（`bytesize`）。 -/
theorem strBytes_length (s : String) : (strBytes s).length = s.utf8ByteSize := by
  simp [strBytes, String.toUTF8]

/-- 正しい UTF-8 として読めたら、その文字列のバイトはもとのバイト。 -/
theorem strBytes_of_bytesUtf8 {bs : List Nat} {u : String} (h : bytesUtf8? bs = some u) (hb : ∀ b ∈ bs, b < 256) :
    strBytes u = bs := by
  unfold bytesUtf8? String.fromUTF8? at h
  split at h
  · cases h
    simp only [strBytes, String.toUTF8, String.fromUTF8_eq_ofByteArray, List.map_map]
    conv => rhs; rw [← List.map_id bs]
    apply List.map_congr_left
    intro b hb'
    simp [Nat.mod_eq_of_lt (hb b hb')]
  · cases h

/-- 空のバイトは空の文字列。 -/
theorem bytesUtf8?_nil : bytesUtf8? [] = some "" := by decide +kernel

/-- `byteslice(0, m)`（`0 ≤ m ≤ 長さ`）は先頭の `m` バイト。 -/
theorem bytesSlice2_zero (bs : List Nat) (m : Int) (h0 : 0 ≤ m) :
    bytesSlice2 bs 0 m = some (bs.take m.toNat) := by
  simp only [bytesSlice2]
  rw [ite_eq_right (by omega)]
  simp

/-- `mkBytesO .utf8`: 正しい UTF-8 なら `.str`、ほかはヒープの末尾に壊れた UTF-8 のバイト列の String を置く。 -/
theorem mkBytesO_utf8_some {bs : List Nat} {u : String} (h : bytesUtf8? bs = some u) (st : St) :
    mkBytesO .utf8 bs st = (.ok (.str u), st) := by
  simp [mkBytesO, h]

theorem mkBytesO_utf8_none {bs : List Nat} (h : bytesUtf8? bs = none) (st : St) :
    mkBytesO .utf8 bs st = (.ok (.ref "String" st.heap.length), { st with heap := st.heap ++ [.byteStr .utf8 bs] }) := by
  simp [mkBytesO, h, allocO]

section Run
variable {c : Ctx} {st : St}

/-- `s.bytesize` は UTF-8 のバイトの数。 -/
theorem dispatch_str_bytesize (call : Callee) (s : String) :
    dispatch call (.str s) "bytesize" [] c st = (.ok (.int (strBytes s).length), st) := by
  rw [dispatch_str call s "bytesize" [], strBytes_length]
  simp [evalSend, evalSendMore, strQueryNames, strSendMore, strUtf8Names, liftE]

/-- `.str` はいつも正しい UTF-8。 -/
theorem dispatch_str_valid_encoding (call : Callee) (s : String) :
    dispatch call (.str s) "valid_encoding?" [] c st = (.ok (.bool true), st) := by
  rw [dispatch_str call s "valid_encoding?" []]
  simp [evalSend, evalSendMore, strQueryNames, strMiscNames, strMiscSend, liftE]

/-- `s.byteslice(0, m)`（`m ≥ 0`）は先頭の `m` バイト（`mkBytesO`）。 -/
theorem dispatch_str_byteslice0 (call : Callee) (s : String) (m : Int) (h0 : 0 ≤ m) :
    dispatch call (.str s) "byteslice" [.int 0, .int m] c st = mkBytesO .utf8 ((strBytes s).take m.toNat) st := by
  simp [dispatch, dispatchO, strAllocO, strArrNames, bytesSlice2_zero _ _ h0]

/-- 壊れた UTF-8 のバイト列の String の `valid_encoding?` は偽。 -/
theorem dispatch_bytes_valid_encoding (call : Callee) (a : Nat) (bs : List Nat)
    (hg : st.heap[a]? = some (.byteStr .utf8 bs)) (hb : bytesUtf8? bs = none) :
    dispatch call (.ref "String" a) "valid_encoding?" [] c st = (.ok (.bool false), st) := by
  simp [dispatch, dispatchO, strRefSendO, isBuiltinMethod, builtinMethodNames, strGet, byteGet, hg, byteSendO, byteSendMainO,
    byteMutNames, byteMapBadOk, byteMapBadNames, byteStrSendO, hb]

end Run

end SpinelSem
