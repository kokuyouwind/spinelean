import SpinelSem.UnicodeData

/-!
# Unicode の大文字・小文字と inspect のエスケープ

docs/decisions/2026-12-18-utf8-case-inspect.md。`UnicodeData.lean`（CRuby 4.0.4 から作った表）を読んで、
ASCII でない文字を含む文字列の `upcase`・`downcase`・`capitalize`・`swapcase`（と `!` の版）・`casecmp?`・`inspect`・`dump` に使う。
CRuby（Onigmo）の写しは文脈によらない1文字ずつの写しで（ギリシャ文字の語末のシグマも扱わない）、`capitalize` だけ先頭の文字を
タイトルケースにする。1文字が2文字以上に写ることがある（`"ß".upcase` は `"SS"`）。
-/

namespace SpinelSem

open UnicodeData

/-- 表 `(rs, ms)` で文字の番号 n を写す。表にない文字は変わらない（none）。 -/
def ucLookup (rs : List (Nat × Nat × Nat × Int)) (ms : List (Nat × List Nat)) (n : Nat) : Option (List Nat) :=
  match ms.lookup n with
  | some m => some m
  | none => rs.findSome? fun (lo, hi, st, d) =>
      if lo ≤ n ∧ n ≤ hi ∧ (n - lo) % st = 0 then some [((n : Int) + d).toNat] else none

/-- 文字の番号の並びを文字に戻す。 -/
def ucChars (ns : List Nat) : List Char := ns.map Char.ofNat

/-- 1文字の `upcase`。 -/
def ucUpper (c : Char) : List Char := ((ucLookup upperRuns upperMulti c.toNat).map ucChars).getD [c]

/-- 1文字の `downcase`。 -/
def ucLower (c : Char) : List Char := ((ucLookup lowerRuns lowerMulti c.toNat).map ucChars).getD [c]

/-- `capitalize` の先頭の1文字（タイトルケース）。表にない文字は `upcase` と同じ。 -/
def ucTitle (c : Char) : List Char := ((ucLookup titleRuns titleMulti c.toNat).map ucChars).getD (ucUpper c)

/-- 1文字の `swapcase`。表にない文字は、`downcase` で変わるなら `downcase`、そうでなければ `upcase`。 -/
def ucSwap (c : Char) : List Char :=
  ((ucLookup swapRuns swapMulti c.toNat).map ucChars).getD (if ucLower c = [c] then ucUpper c else ucLower c)

/-- 1文字の `downcase(:fold)`（大文字・小文字の畳み込み）。表にない文字は `downcase` と同じ。 -/
def ucFold (c : Char) : List Char := ((ucLookup foldRuns foldMulti c.toNat).map ucChars).getD (ucLower c)

/-- 文字の並びの `capitalize`: 先頭をタイトルケース、残りを `downcase`。 -/
def ucCapitalize : List Char → List Char
  | [] => []
  | c :: cs => ucTitle c ++ cs.flatMap ucLower

/-- `casecmp?`: 両方を畳み込んで比べる。 -/
def ucCasecmpP (cs ds : List Char) : Bool := cs.flatMap ucFold == ds.flatMap ucFold

/-- 16進の大文字の数字の並び（0 は "0"）。 -/
def hexUpper (n : Nat) : String :=
  let d (k : Nat) : Char := if k < 10 then Char.ofNat (48 + k) else Char.ofNat (55 + k)
  String.ofList ((Nat.toDigits 16 n).map fun c => d (if c.toNat < 58 then c.toNat - 48 else c.toNat - 87))

/-- ASCII でない文字の `\u` のエスケープ: U+FFFF までは4桁の `\uXXXX`、それより上は `\u{XXXXX}`（CRuby の `rb_str_buf_cat_escaped_char`）。 -/
def ucEscape (c : Char) : String :=
  let h := hexUpper c.toNat
  if c.toNat ≤ 0xFFFF then "\\u" ++ String.ofList (List.replicate (4 - h.length) '0') ++ h
  else "\\u{" ++ h ++ "}"

/-- `inspect` がそのまま書く ASCII でない文字か（UTF-8 のロケールで、CRuby の `rb_enc_isprint`）。 -/
def ucPrintable (c : Char) : Bool := printRanges.any fun (lo, hi) => lo ≤ c.toNat && c.toNat ≤ hi

end SpinelSem
