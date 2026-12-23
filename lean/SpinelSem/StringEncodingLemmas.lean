import SpinelSem.EvalEqns

/-!
# String の encoding（作り方の分かった String）

docs/decisions/2026-12-23-string-encoding.md。`harness/ast.rb` は、作り方から encoding が言い切れる `s.encoding` を
`nil.%conv("%string_encoding", 名前, s)` に、`v.to_s.encoding` を `nil.%conv("%to_s_encoding", v)` に、`Encoding::UTF_8` などを
`nil.%conv("%encoding", 名前)` に読む。

- `dispatchO_encoding_utf8`: UTF-8 として作った String の `encoding` は、中身によらず、どちらのモードでも UTF-8
- `dispatchO_encoding_us_ascii`: US-ASCII として作った ASCII だけの String の `encoding` は、CRuby モードで US-ASCII、Spinel モードで UTF-8
- `dispatchO_encoding_nonascii`: ASCII でない文字を含む String は、作り方によらず UTF-8
- `strEncodingE_mode`: 2つのモードの答えが同じなのは、US-ASCII として作った ASCII だけの String でないときちょうど
- `dispatchO_to_s_encoding_int`: Integer の `to_s` の `encoding`
-/

namespace SpinelSem

theorem dispatchO_encoding_const (mode : IntMode) (inv : String → List Value → St → Outcome Value) (n : String) (st : St) :
    dispatchO mode inv .nil "%conv" [.str "%encoding", .str n] st = (.ok (encodingVal n), st) := by
  simp [dispatchO, convO, convKind, convToARecv, nilConvO]

theorem dispatchO_string_encoding (mode : IntMode) (inv : String → List Value → St → Outcome Value) (n s : String) (st : St) :
    dispatchO mode inv .nil "%conv" [.str "%string_encoding", .str n, .str s] st =
      (.ok (encodingVal (if isAscii s then asciiEncName mode n else "UTF-8")), st) := by
  simp [dispatchO, convO, convKind, convToARecv, nilConvO, strEncodingE, liftE]

/-- UTF-8 として作った String の `encoding` は、中身によらず、どちらのモードでも UTF-8。 -/
theorem dispatchO_encoding_utf8 (mode : IntMode) (inv : String → List Value → St → Outcome Value) (s : String) (st : St) :
    dispatchO mode inv .nil "%conv" [.str "%string_encoding", .str "UTF-8", .str s] st = (.ok (encodingVal "UTF-8"), st) := by
  rw [dispatchO_string_encoding]
  cases mode <;> simp [asciiEncName]

/-- US-ASCII として作った ASCII だけの String の `encoding`。Spinel は US-ASCII を持たず、UTF-8 と答える。 -/
theorem dispatchO_encoding_us_ascii (mode : IntMode) (inv : String → List Value → St → Outcome Value) (s : String) (st : St)
    (h : isAscii s = true) :
    dispatchO mode inv .nil "%conv" [.str "%string_encoding", .str "US-ASCII", .str s] st =
      (.ok (encodingVal (match mode with | .cruby => "US-ASCII" | .spinel => "UTF-8")), st) := by
  rw [dispatchO_string_encoding]
  cases mode <;> simp [asciiEncName, h]

/-- ASCII でない文字を含む String の `encoding` は、作り方によらず UTF-8。 -/
theorem dispatchO_encoding_nonascii (mode : IntMode) (inv : String → List Value → St → Outcome Value) (n s : String) (st : St)
    (h : isAscii s = false) :
    dispatchO mode inv .nil "%conv" [.str "%string_encoding", .str n, .str s] st = (.ok (encodingVal "UTF-8"), st) := by
  rw [dispatchO_string_encoding]
  simp [h]

/-- CRuby モードと Spinel モードの `encoding` が同じになるのは、US-ASCII として作った ASCII だけの String でないときちょうど。 -/
theorem strEncodingE_mode (h : Heap) (n s : String) :
    strEncodingE .cruby h n (.str s) = strEncodingE .spinel h n (.str s) ↔ ¬(isAscii s = true ∧ n = "US-ASCII") := by
  by_cases ha : isAscii s = true <;> by_cases hn : n = "US-ASCII" <;> simp [strEncodingE, asciiEncName, encodingVal, ha, hn]

/-- Integer の `to_s` の `encoding` は、CRuby モードで US-ASCII、Spinel モードで UTF-8。 -/
theorem dispatchO_to_s_encoding_int (mode : IntMode) (inv : String → List Value → St → Outcome Value) (n : Int) (st : St) :
    dispatchO mode inv .nil "%conv" [.str "%to_s_encoding", .int n] st =
      (.ok (encodingVal (match mode with | .cruby => "US-ASCII" | .spinel => "UTF-8")), st) := by
  cases mode <;> simp [dispatchO, convO, convKind, convUserObj, convToARecv, nilConvO, toSEncodingE, asciiEncName, liftE]

end SpinelSem
