import SpinelSem.FloatOps
import SpinelSem.FloatParseOps

/-!
# Marshal のバイトの並びの部品

docs/decisions/2026-12-19-marshal.md。CRuby 4.0.4 の marshal.c（`w_long`・`r_long`・`w_float`・`w_object` の Bignum）と
string.c の `rb_str_inspect`（ASCII-8BIT の文字列）を、バイトの並び（`List Nat`。どの要素も 256 未満）の上の関数に写した。
評価器（`Eval.lean` の `marshalEnc`・`marshalDec`）が使う。x86_64 の Linux（long は 8 バイト）の値を使う。
-/

namespace SpinelSem

/-- `w_long` の多バイトの形の下位から順のバイトと、先頭に書く数（正なら書いたバイトの数、負なら −(バイトの数)）。
1バイトずつ下位を取り出して算術シフトし、残りが 0（正の数）か −1（負の数）になったら止まる。 -/
def wLongLoop : Nat → Nat → Int → Option (Int × List Nat)
  | 0, _, _ => none
  | fuel + 1, i, x =>
    let b := (x % 256).toNat
    let x' := x / 256
    if x' = 0 then some (i + 1, [b])
    else if x' = -1 then some (-((i : Int) + 1), [b])
    else (wLongLoop fuel (i + 1) x').map (fun p => (p.1, b :: p.2))

/-- `w_long`: 0 は `0`、1〜122 は n + 5 の1バイト、−123〜−1 は n − 5 の1バイト（2の補数）、ほかは先頭の数と下位から順のバイト。
long に収まらない数は書かない（呼ぶ側が渡さない。`none` の場合は空の並び）。 -/
def wLong (n : Int) : List Nat :=
  if n = 0 then [0]
  else if 0 < n ∧ n < 123 then [(n + 5).toNat]
  else if -124 < n ∧ n < 0 then [(n - 5 + 256).toNat]
  else match wLongLoop 8 0 n with
    | some (k, bs) => (if k < 0 then (k + 256).toNat else k.toNat) :: bs
    | none => []

/-- 下位から順の `k` バイトを符号なしの数に読む。足りなければ none。 -/
def leNat : Nat → List Nat → Option (Nat × List Nat)
  | 0, r => some (0, r)
  | _ + 1, [] => none
  | k + 1, b :: r => (leNat k r).map (fun p => (b + 256 * p.1, p.2))

/-- `r_long`: 先頭のバイト c を符号つきに読み、0 は 0、5〜127 は c − 5、−128〜−5 は c + 5、1〜4 はその数のバイトの正の数、
−4〜−1 はその数のバイトの負の数（上位のビットはすべて 1）。足りなければ none（CRuby は ArgumentError `marshal data too short`）。 -/
def rLong : List Nat → Option (Int × List Nat)
  | [] => none
  | c :: rest =>
    let c' : Int := if c < 128 then c else (c : Int) - 256
    if c' = 0 then some (0, rest)
    else if 4 < c' then some (c' - 5, rest)
    else if c' < -4 then some (c' + 5, rest)
    else if 0 < c' then (leNat c'.toNat rest).map (fun p => ((p.1 : Int), p.2))
    else (leNat (-c').toNat rest).map (fun p => ((p.1 : Int) - 256 ^ (-c').toNat, p.2))

/-- `w_bytes`: 長さ（`w_long`）とバイト。 -/
def wBytes (bs : List Nat) : List Nat := wLong bs.length ++ bs

/-- `r_bytes`: 長さを読み、その数のバイトを取り出す。足りなければ none。 -/
def rBytes (bs : List Nat) : Option (List Nat × List Nat) :=
  match rLong bs with
  | some (n, r) => if 0 ≤ n ∧ n.toNat ≤ r.length then some (r.take n.toNat, r.drop n.toNat) else none
  | none => none

/-- 自然数の下位から順のバイト（`fuel` は取り出すバイトの数の上限。0 は空の並び）。 -/
def natLE : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, m => if m = 0 then [] else (m % 256) :: natLE fuel (m / 256)

/-- Integer を `w_long` で書けるか（Fixnum の形 `i`）: CRuby は 2n+1 を 31 ビット右にシフトして 0 か −1 になる数、つまり
−2^30 ≤ n < 2^30 だけを `i` で書き、ほかは Bignum の形 `l` で書く。 -/
def mFixnum (n : Int) : Bool := decide (-(2 ^ 30) ≤ n ∧ n < 2 ^ 30)

/-- Bignum の形 `l` の `l` より後: 符号（`+` か `-`）、16 ビットの語の数（`w_long`）、絶対値の下位から順のバイト（語の数の2倍に
0 で埋める）。 -/
def wBigBody (n : Int) : List Nat :=
  let bs := natLE (n.natAbs + 1) n.natAbs
  let bs := if bs.length % 2 = 1 then bs ++ [0] else bs
  (if n < 0 then 45 else 43) :: wLong (bs.length / 2) ++ bs

/-- `l` より後を読む: 符号、語の数、その2倍のバイト。 -/
def rBigBody : List Nat → Option (Int × List Nat)
  | s :: r =>
    if s = 43 ∨ s = 45 then
      match rLong r with
      | some (len, r') =>
        if 0 ≤ len ∧ 2 * len.toNat ≤ r'.length then
          match leNat (2 * len.toNat) r' with
          | some (m, r'') => some (if s = 45 then -(m : Int) else m, r'')
          | none => none
        else none
      | none => none
    else none
  | [] => none

/-- `w_float` が書く文字列: NaN は `nan`、無限大は `inf`・`-inf`、0 は `0`・`-0`、ほかは最短の数字の並び（`ruby_dtoa` のモード0）を、
小数点の位置が −3 より前か数字の数より後なら `1.5e-7` の指数の形、正なら `123.25`、ほかは `0.001` の形にしたもの。 -/
def mFloatStr (f : Float.Model) : String :=
  match f.unpack with
  | .notANumber => "nan"
  | .infinity .positive => "inf"
  | .infinity .negative => "-inf"
  | .zero .positive => "0"
  | .zero .negative => "-0"
  | .finite s m e _ =>
    let (ds, decpt) := shortestDigits (Float.Model.pack (.finite .positive m e (by assumption))) m e
    let cs := ds.toList
    let digs : Int := cs.length
    let sign := match s with | .negative => "-" | .positive => ""
    if decpt < -3 ∨ digs < decpt then
      sign ++ String.ofList (cs.take 1) ++ (if 1 < digs then "." ++ String.ofList (cs.drop 1) else "") ++ "e" ++ toString (decpt - 1)
    else if 0 < decpt then
      sign ++ String.ofList (cs.take decpt.toNat) ++ (if decpt < digs then "." ++ String.ofList (cs.drop decpt.toNat) else "")
    else sign ++ "0." ++ zeros (-decpt).toNat ++ ds

/-- `r_object` の `f` の文字列を倍精度に読む: `nan`・`inf`・`-inf` と、数字・`.`・`e`・`-`・`+` だけの文字列（`strtod` の結果と
`cstrToDbl` の結果が同じになるもの）。ほかは none（意味論の対象外）。 -/
def mFloatParse (s : String) : Option Float.Model :=
  if s = "nan" then some (Float.Model.pack .notANumber)
  else if s = "inf" then some (Float.Model.pack (.infinity .positive))
  else if s = "-inf" then some (Float.Model.pack (.infinity .negative))
  else if s.toList.all (fun c => c.isDigit || c = '.' || c = 'e' || c = '-' || c = '+') then
    match cstrToDbl (fun _ => false) true s.toList with
    | .ok x => some x
    | _ => none
  else none

/-- 16進の1桁（大文字。`String#inspect` の `\u00XX`・`\xXX` も使う）。 -/
def hexDigitU (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (55 + n)

/-- ASCII-8BIT の文字列の `inspect` の1バイト（`rb_str_inspect`）。`nxt` は次のバイト（`#` の後が `{`・`$`・`@` なら `\#`）。 -/
def binInspectByte (b : Nat) (nxt : Option Nat) : String :=
  if b = 34 then "\\\""
  else if b = 92 then "\\\\"
  else if b = 35 then (if nxt = some 123 ∨ nxt = some 36 ∨ nxt = some 64 then "\\#" else "#")
  else if b = 10 then "\\n"
  else if b = 13 then "\\r"
  else if b = 9 then "\\t"
  else if b = 12 then "\\f"
  else if b = 11 then "\\v"
  else if b = 8 then "\\b"
  else if b = 7 then "\\a"
  else if b = 27 then "\\e"
  else if 32 ≤ b ∧ b < 127 then String.singleton (Char.ofNat b)
  else String.ofList ['\\', 'x', hexDigitU (b / 16 % 16), hexDigitU (b % 16)]

/-- ASCII-8BIT の文字列の `inspect`。 -/
def binInspect (bs : List Nat) : String :=
  let rec go : List Nat → String
    | [] => ""
    | b :: r => binInspectByte b r.head? ++ go r
  "\"" ++ go bs ++ "\""

/-- UTF-8 の続きのバイト（10xxxxxx）。 -/
def utf8Cont (b : Nat) : Bool := decide (128 ≤ b ∧ b < 192)

/-- UTF-8 のバイトの並びを文字の並びに読む。正しくない並び（途中で切れる・続きのバイトでない・短く書ける・サロゲート・
U+10FFFF より大きい）なら none。 -/
def utf8Decode : List Nat → Option (List Char)
  | [] => some []
  | b :: r =>
    if b < 128 then (utf8Decode r).map (Char.ofNat b :: ·)
    else if 194 ≤ b ∧ b < 224 then
      match r with
      | c :: r' => if utf8Cont c then (utf8Decode r').map (Char.ofNat ((b - 192) * 64 + (c - 128)) :: ·) else none
      | [] => none
    else if 224 ≤ b ∧ b < 240 then
      match r with
      | c :: d :: r' =>
        let n := (b - 224) * 4096 + (c - 128) * 64 + (d - 128)
        if utf8Cont c ∧ utf8Cont d ∧ 2048 ≤ n ∧ ¬(55296 ≤ n ∧ n < 57344) then (utf8Decode r').map (Char.ofNat n :: ·) else none
      | _ => none
    else if 240 ≤ b ∧ b < 245 then
      match r with
      | c :: d :: e :: r' =>
        let n := (b - 240) * 262144 + (c - 128) * 4096 + (d - 128) * 64 + (e - 128)
        if utf8Cont c ∧ utf8Cont d ∧ utf8Cont e ∧ 65536 ≤ n ∧ n < 1114112 then (utf8Decode r').map (Char.ofNat n :: ·)
        else none
      | _ => none
    else none

end SpinelSem
