import SpinelSem.UnicodeCaseOps
/-!
# バイト列の文字列（UTF-8 として壊れたものと ASCII-8BIT）の部品

docs/decisions/2026-12-19-byte-strings.md。意味論の `.str` は正しい UTF-8 の文字列（Lean の `String`）だけを表す。
`byteslice` などで作る UTF-8 として壊れた文字列と、`b`・`force_encoding` で作る ASCII-8BIT の文字列は、バイト（0〜255 の `Nat`）の
並びとエンコーディングで持つ。ここにはその上の計算をまとめる。CRuby 4.0.4 の string.c（`rb_str_inspect`・`str_scrub`）と
enc/utf_8.c（`mbc_enc_len` の表）の振る舞いを写した。正しい UTF-8 かどうか（`bytesUtf8?`）は Lean のコアの `String.fromUTF8?` で決め、
文字の区切り（`u8Step`）は CRuby の表を写す。2つが一致することは差分テスト（harness/bytestr_check.rb）が確かめる。
-/

namespace SpinelSem

/-- 文字列のエンコーディング。意味論が扱うのは UTF-8 と ASCII-8BIT（BINARY）だけ。 -/
inductive StrEnc where
  | utf8
  | binary
  deriving DecidableEq, Repr, Inhabited

/-- `Encoding#to_s`（`name`）。 -/
def StrEnc.name : StrEnc → String
  | .utf8 => "UTF-8"
  | .binary => "ASCII-8BIT"

/-- `Encoding#inspect`。 -/
def StrEnc.inspect : StrEnc → String
  | .utf8 => "#<Encoding:UTF-8>"
  | .binary => "#<Encoding:BINARY (ASCII-8BIT)>"

/-- `force_encoding` の引数の名前から（大文字・小文字を区別しない。CRuby の `rb_enc_find_index`）。ほかの名前は意味論の対象外。 -/
def StrEnc.ofName? (n : String) : Option StrEnc :=
  let u := n.toUpper
  if u = "UTF-8" ∨ u = "CP65001" then some .utf8
  else if u = "ASCII-8BIT" ∨ u = "BINARY" then some .binary
  else none

/-- バイトの並びを、正しい UTF-8 なら Lean の文字列に読む（Lean のコアの `String.fromUTF8?`）。 -/
def bytesUtf8? (bs : List Nat) : Option String :=
  String.fromUTF8? ⟨(bs.map UInt8.ofNat).toArray⟩

/-- 先頭のバイトから、UTF-8 の1文字のバイト数と、2バイト目に許す範囲（enc/utf_8.c の表。RFC 3629 と同じ）。 -/
def u8Lead (b : Nat) : Option (Nat × Nat × Nat) :=
  if b < 0x80 then some (1, 0, 0)
  else if b < 0xC2 then none
  else if b < 0xE0 then some (2, 0x80, 0xBF)
  else if b = 0xE0 then some (3, 0xA0, 0xBF)
  else if b = 0xED then some (3, 0x80, 0x9F)
  else if b < 0xF0 then some (3, 0x80, 0xBF)
  else if b = 0xF0 then some (4, 0x90, 0xBF)
  else if b < 0xF4 then some (4, 0x80, 0xBF)
  else if b = 0xF4 then some (4, 0x80, 0x8F)
  else none

/-- 先頭から読んだ UTF-8 の1文字（CRuby の `rb_enc_precise_mbclen` の結果）。 -/
inductive U8Step where
  /-- `n` バイトで正しい1文字 -/
  | char (n : Nat)
  /-- 残りのバイトはどれも正しいが、1文字には足りない -/
  | more
  /-- 正しくない -/
  | bad
  deriving DecidableEq, Repr

/-- 先頭の1文字を読む。 -/
def u8Step : List Nat → U8Step
  | [] => .bad
  | b :: r =>
    match u8Lead b with
    | none => .bad
    | some (n, lo, hi) =>
      let cs := r.take (n - 1)
      let ok := (cs.zipIdx).all fun (c, i) => if i = 0 then lo ≤ c && c ≤ hi else 0x80 ≤ c && c ≤ 0xBF
      if !ok then .bad else if cs.length = n - 1 then .char n else .more

/-- 正しい1文字のバイトから文字の番号。 -/
def u8Code : List Nat → Nat
  | [a] => a
  | [a, b] => (a % 32) * 64 + b % 64
  | [a, b, c] => (a % 16) * 4096 + (b % 64) * 64 + c % 64
  | [a, b, c, d] => (a % 8) * 262144 + (b % 64) * 4096 + (c % 64) * 64 + d % 64
  | _ => 0

/-- `inspect` の読み方: 正しい文字はそのまま、そうでないところは1バイトずつ（`rb_str_inspect`）。
`fuel` はバイト数（1回に1バイト以上進む）。 -/
def u8PiecesF : Nat → List Nat → List (Sum Char Nat)
  | 0, _ => []
  | _, [] => []
  | fuel + 1, bs@(b :: r) =>
    match u8Step bs with
    | .char (n + 1) => .inl (Char.ofNat (u8Code (bs.take (n + 1)))) :: u8PiecesF fuel (bs.drop (n + 1))
    | _ => .inr b :: u8PiecesF fuel r

def u8Pieces (bs : List Nat) : List (Sum Char Nat) := u8PiecesF bs.length bs

/-- `\xHH`（大文字の16進）。 -/
def byteEscape (b : Nat) : String :=
  "\\x" ++ String.singleton (hexDigitUpper (b / 16)) ++ String.singleton (hexDigitUpper (b % 16))
where hexDigitUpper (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (55 + n)

/-- `String#inspect` の ASCII の1文字（`inspectChar?` と同じ規則。`#` は次が `$`・`@`・`{` なら `\#`）。
UTF-8 でない文字列（ASCII-8BIT）では、名前のない制御文字は `\xHH`（UTF-8 の文字列は `\u00HH`）。 -/
def asciiInspect (unicode : Bool) (c : Nat) (nxt : Option Nat) : String :=
  if c = 34 then "\\\""
  else if c = 92 then "\\\\"
  else if c = 35 then
    if nxt = some 36 ∨ nxt = some 64 ∨ nxt = some 123 then "\\#" else "#"
  else if c = 10 then "\\n"
  else if c = 13 then "\\r"
  else if c = 9 then "\\t"
  else if c = 12 then "\\f"
  else if c = 11 then "\\v"
  else if c = 8 then "\\b"
  else if c = 7 then "\\a"
  else if c = 27 then "\\e"
  else if c < 32 ∨ c = 127 then
    if unicode then "\\u00" ++ String.singleton (byteEscape.hexDigitUpper (c / 16)) ++ String.singleton (byteEscape.hexDigitUpper (c % 16))
    else byteEscape c
  else String.singleton (Char.ofNat c)

/-- 次の文字の先頭のバイト（`#` の後ろを見るため）。 -/
def pieceHead : List (Sum Char Nat) → Option Nat
  | .inl c :: _ => some c.toNat
  | .inr b :: _ => some b
  | [] => none

/-- UTF-8 の文字列（壊れていてもよい）の `inspect` の引用符の内側。ASCII でない正しい文字は、表示できればそのまま、ほかは `ucEscape`。 -/
def u8InspectPieces : List (Sum Char Nat) → String
  | [] => ""
  | .inl c :: ps =>
    (if c.toNat < 128 then asciiInspect true c.toNat (pieceHead ps)
     else if ucPrintable c then String.singleton c else ucEscape c) ++ u8InspectPieces ps
  | .inr b :: ps => byteEscape b ++ u8InspectPieces ps

/-- ASCII-8BIT の文字列の `inspect` の引用符の内側: 128 以上のバイトは `\xHH`。 -/
def binInspectBytes : List Nat → String
  | [] => ""
  | b :: bs => (if b < 128 then asciiInspect false b bs.head? else byteEscape b) ++ binInspectBytes bs

/-- バイト列の文字列の `inspect`。 -/
def bytesInspect (e : StrEnc) (bs : List Nat) : String :=
  "\"" ++ (match e with
    | .utf8 => u8InspectPieces (u8Pieces bs)
    | .binary => binInspectBytes bs) ++ "\""

/-- `scrub` で置き換える長さ: 正しくない位置 `bs` から、1文字には足りないが正しく続く最も長い先頭（3 バイトまでで、残りより短いもの。
なければ 1 バイト。CRuby の `str_scrub` の `MBCLEN_INVALID_P` の場合）。 -/
def scrubLen (bs : List Nat) : Nat :=
  match [3, 2].filter (fun k => decide (k < bs.length) && u8Step (bs.take k) == .more) with
  | k :: _ => k
  | [] => 1

/-- `scrub(rep)` の UTF-8 の文字列（バイト）: 正しくない部分を `rep` のバイトで置き換える。残りが1文字に足りないだけなら、
残り全部を1つの `rep` にする（`MBCLEN_NEEDMORE_P`）。`fuel` はバイト数。 -/
def scrubBytesF (rep : List Nat) : Nat → List Nat → List Nat
  | 0, _ => []
  | _, [] => []
  | fuel + 1, bs =>
    match u8Step bs with
    | .char n => bs.take n ++ scrubBytesF rep fuel (bs.drop n)
    | .more => rep
    | .bad => rep ++ scrubBytesF rep fuel (bs.drop (scrubLen bs))

def scrubBytes (rep bs : List Nat) : List Nat := scrubBytesF rep bs.length bs

/-- `byteslice(i, len)` のバイト（`String#byteslice`。`i` が範囲の外なら `none`）。 -/
def bytesSlice2 (bs : List Nat) (i len : Int) : Option (List Nat) :=
  let n : Int := bs.length
  let j := if i < 0 then i + n else i
  if len < 0 ∨ j < 0 ∨ n < j then none
  else some ((bs.drop j.toNat).take len.toNat)

/-- `byteslice(i)`（1バイト。`i` が範囲の外なら `none`）。 -/
def bytesSlice1 (bs : List Nat) (i : Int) : Option (List Nat) :=
  let n : Int := bs.length
  let j := if i < 0 then i + n else i
  if j < 0 ∨ n ≤ j then none else some ((bs.drop j.toNat).take 1)

/-! ## バイト列の文字列をつなぐ・比べる（docs/decisions/2026-12-24-byte-literals.md） -/

/-- どれも ASCII のバイトか（CRuby の `ENC_CODERANGE_7BIT`）。 -/
def bytesAscii (bs : List Nat) : Bool := bs.all (· < 128)

/-- 2つの文字列をつないだ結果のエンコーディング（CRuby の `rb_enc_compatible`・`rb_enc_cr_str_buf_cat`）: 同じならそれ、右が ASCII だけなら左、
左が ASCII だけなら右。どちらも ASCII でない文字を含めば合わせられない（`none`）。 -/
def encJoin (e : StrEnc) (bs : List Nat) (f : StrEnc) (cs : List Nat) : Option StrEnc :=
  if e = f then some e
  else if bytesAscii cs then some e
  else if bytesAscii bs then some f
  else none

/-- 合わせられないエンコーディングの例外のメッセージ（`Encoding::CompatibilityError`）。 -/
def encClashMsg (e f : StrEnc) : String :=
  let show' : StrEnc → String := fun
    | .utf8 => "UTF-8"
    | .binary => "BINARY (ASCII-8BIT)"
  s!"incompatible character encodings: {show' e} and {show' f}"

/-- バイトの辞書順（CRuby の `rb_str_cmp` の `memcmp` と長さ）。 -/
def bytesCmp : List Nat → List Nat → Int
  | [], [] => 0
  | [], _ :: _ => -1
  | _ :: _, [] => 1
  | a :: as, b :: bs => if a < b then -1 else if b < a then 1 else bytesCmp as bs

/-! ## 文字の操作に使う、バイト列の文字列の写し

ASCII-8BIT の 128 以上のバイトと、UTF-8 として正しくないバイトを、私用面の終わりの文字（U+10FF80〜U+10FFFF）に写した Lean の文字列。
文字の数・位置・ASCII の文字の扱いが CRuby と同じになり、大文字・小文字も空白もない文字なので、`.str` のメソッドをそのまま使って、
結果をバイトに戻せる。もとの文字列がその範囲の文字を含めば写せない（`none`）。 -/

/-- 写す先の文字の始まり。 -/
def byteCharBase : Nat := 0x10FF00

def byteChar (b : Nat) : Char := Char.ofNat (byteCharBase + b)

/-- 写しの1文字のバイト。 -/
def byteCharBytes (c : Char) : List Nat :=
  if byteCharBase ≤ c.toNat then [c.toNat - byteCharBase] else (String.singleton c).toUTF8.data.toList.map (·.toNat)

/-- 写しの文字列のバイト。 -/
def unmapBytes (s : String) : List Nat := s.toList.flatMap byteCharBytes

/-- 写すときにぶつかる文字を含まないか。 -/
def noByteChar (s : String) : Bool := s.toList.all (·.toNat < byteCharBase)

/-- バイト列の文字列を写した文字列。 -/
def mapBytes? (e : StrEnc) (bs : List Nat) : Option String :=
  match e with
  | .binary => some (String.ofList (bs.map fun b => if b < 128 then Char.ofNat b else byteChar b))
  | .utf8 =>
    let ps := u8Pieces bs
    if ps.all (fun | .inl c => c.toNat < byteCharBase | .inr _ => true) then
      some (String.ofList (ps.map fun | .inl c => c | .inr b => byteChar b))
    else none

end SpinelSem
