/-!
# `String#unpack`・`unpack1` の書式の読み取り

docs/decisions/2026-12-15-string-unpack.md。CRuby 4.0.4 の pack.c の `pack_unpack_internal` を、バイトの並び（`List Nat`。
意味論の文字列を UTF-8 にしたもの）と書式のバイトの並びの上の関数に写した。x86_64 の Linux（リトルエンディアン、short 2・int 4・
long 8・long long 8・intptr_t 8 バイト）の値を使う。評価器（`Eval.lean`）の `unpack`・`unpack1` が使う。

結果は取り出した順の値（`UnpackItem`）と、途中で起きた例外（あれば）。CRuby は値を1つずつ配列に入れ（`unpack1` は最初の値で返り、
ブロックつきは1つずつ渡す）、例外はそこで起きるので、例外より前の値も返す。数が足りない整数の書式（`C5` など）が配列の末尾に置く
nil は `pad`（`unpack1` とブロックには渡らない）。

浮動小数点数の書式（`e`・`E`・`f`・`F`・`d`・`D`・`g`・`G`）とポインタの書式（`p`・`P`）は意味論の対象外。
-/

namespace SpinelSem

/-- `unpack` が取り出す値: 整数、ASCII-8BIT の String（`a`・`A`・`Z`・`m`・`M`・`u`）、US-ASCII の String（`b`・`B`・`h`・`H`）の
バイト、配列の末尾に置く nil。 -/
inductive UnpackItem where
  | int : Int → UnpackItem
  | bin : List Nat → UnpackItem
  | pad : UnpackItem
  deriving Repr, DecidableEq, Inhabited

/-- `unpack` の例外: ArgumentError・RangeError とメッセージ、意味論の対象外。 -/
inductive UnpackErr where
  | arg : String → UnpackErr
  | range : String → UnpackErr
  | oom : String → UnpackErr
  deriving Repr, DecidableEq, Inhabited

/-- `i` 番目のバイト。範囲の外は 0（C の文字列の終わりの NUL を読むところ）。 -/
def ubyte (bs : List Nat) (i : Nat) : Nat := bs.getD i 0

/-- `ISSPACE`（空白・`\t`・`\n`・`\v`・`\f`・`\r`）。 -/
def unpackSpace (c : Nat) : Bool := c == 32 || (9 ≤ c && c ≤ 13)

def unpackDigit (c : Nat) : Bool := 48 ≤ c && c ≤ 57

/-- 修飾子 `_`・`!` をつけられる型（`natstr`）。`<`・`>` も同じ（`endstr`。`HAVE_TRUE_LONG_LONG` なので同じ）。 -/
def unpackNatTypes : List Nat := "sSiIlLqQjJ".toList.map Char.toNat

/-- 書式の後ろの `\n` の次まで（`#` の注釈）。 -/
def unpackSkipEol : List Nat → List Nat
  | [] => []
  | c :: p => if c == 10 then p else unpackSkipEol p

/-- 型の後ろの修飾子（`pack_modifiers`）: 型 `t`、`_`・`!` があったか、`<`・`>`（あれば）、残り。 -/
def unpackMods (t : Nat) : Bool → Option Nat → List Nat → Except UnpackErr (Bool × Option Nat × List Nat)
  | nat, e, c :: p =>
    if c == 95 || c == 33 then
      if unpackNatTypes.contains t then unpackMods t true e p
      else .error (.arg s!"'{Char.ofNat c}' allowed only after types sSiIlLqQjJ")
    else if c == 60 || c == 62 then
      if !unpackNatTypes.contains t then .error (.arg s!"'{Char.ofNat c}' allowed only after types sSiIlLqQjJ")
      else if e.isSome then .error (.range "Can't use both '<' and '>'")
      else unpackMods t nat (some c) p
    else .ok (nat, e, c :: p)
  | nat, e, [] => .ok (nat, e, [])

/-- 数字の並びの値と残り（`STRTOUL`）。 -/
def unpackNum (n : Nat) : List Nat → Nat × List Nat
  | c :: p => if unpackDigit c then unpackNum (n * 10 + (c - 48)) p else (n, c :: p)
  | [] => (n, [])

/-- バイトの並びの整数（`rb_integer_unpack`）。`big` はビッグエンディアン、`signed` は2の補数。 -/
def unpackInt (bs : List Nat) (big signed : Bool) : Int :=
  let ws := if big then bs else bs.reverse
  let n : Nat := ws.foldl (fun a b => a * 256 + b) 0
  if signed && bs.length > 0 && n ≥ 2 ^ (8 * bs.length - 1) then (n : Int) - ((2 ^ (8 * bs.length) : Nat) : Int) else (n : Int)

/-- 整数の書式の型: バイト数、符号つきか、既定でビッグエンディアンか。`nat` は `_`・`!` があったか。 -/
def unpackIntType (t : Nat) (nat : Bool) : Option (Nat × Bool × Bool) :=
  match Char.ofNat t with
  | 'c' => some (1, true, false) | 'C' => some (1, false, false)
  | 's' => some (2, true, false) | 'S' => some (2, false, false)
  | 'i' => some (4, true, false) | 'I' => some (4, false, false)
  | 'l' => some (if nat then 8 else 4, true, false) | 'L' => some (if nat then 8 else 4, false, false)
  | 'q' => some (8, true, false) | 'Q' => some (8, false, false)
  | 'j' => some (8, true, false) | 'J' => some (8, false, false)
  | 'n' => some (2, false, true) | 'N' => some (4, false, true)
  | 'v' => some (2, false, false) | 'V' => some (4, false, false)
  | _ => none

/-- 数が足りないときに末尾に置く nil の数の上限（これを越えるものは意味論の対象外。CRuby は大きな配列を作る）。 -/
def unpackPadMax : Nat := 100000

/-- `U` の1文字（`utf8_to_uv`）: `s` から `alen` バイトのうちの1文字の値とバイト数。 -/
def unpackUtf8 (bs : List Nat) (s alen : Nat) : Except UnpackErr (Nat × Nat) :=
  let c := ubyte bs s
  if c < 0x80 then .ok (c, 1)
  else if c &&& 0x40 == 0 then .error (.arg "malformed UTF-8 character")
  else
    let (n, uv) :=
      if c &&& 0x20 == 0 then (2, c &&& 0x1f) else if c &&& 0x10 == 0 then (3, c &&& 0x0f)
      else if c &&& 0x08 == 0 then (4, c &&& 0x07) else if c &&& 0x04 == 0 then (5, c &&& 0x03)
      else if c &&& 0x02 == 0 then (6, c &&& 0x01) else (0, 0)
    if n == 0 then .error (.arg "malformed UTF-8 character")
    else if n > alen then .error (.arg s!"malformed UTF-8 character (expected {n} bytes, given {alen} bytes)")
    else
      let cont := (List.range (n - 1)).map (fun k => ubyte bs (s + 1 + k))
      if cont.any (fun d => d &&& 0xc0 != 0x80) then .error (.arg "malformed UTF-8 character")
      else
        let uv := cont.foldl (fun a d => a * 64 + (d &&& 0x3f)) uv
        let lim := [0x0, 0x80, 0x800, 0x10000, 0x200000, 0x4000000].getD (n - 1) 0
        if uv < lim then .error (.arg "redundant UTF-8 sequence") else .ok (uv, n)

/-- `U` の繰り返し: 値を `len` 個まで（文字列の終わりまで）。途中の例外はそれまでの値と一緒に返す。 -/
def unpackUtf8s (bs : List Nat) (L : Nat) : Nat → Nat → Nat → List UnpackItem × Except UnpackErr Nat
  | 0, _, s => ([], .ok s)
  | fuel + 1, len, s =>
    if len > 0 && s < L then
      match unpackUtf8 bs s (L - s) with
      | .ok (uv, n) =>
        let (xs, r) := unpackUtf8s bs L fuel (len - 1) (s + n)
        (.int uv :: xs, r)
      | .error e => ([], .error e)
    else ([], .ok s)

/-- `w`（BER で書いた整数）: 上の位のビットが 0 のバイトで1つの値が終わる。値を `len` 個まで。 -/
def unpackBer (bs : List Nat) (L : Nat) : Nat → Nat → Nat → Nat → List UnpackItem × Nat
  | 0, _, _, s => ([], s)
  | fuel + 1, len, acc, s =>
    if len > 0 && s < L then
      let c := ubyte bs s
      let acc := acc * 128 + (c &&& 0x7f)
      if c &&& 0x80 != 0 then unpackBer bs L fuel len acc (s + 1)
      else
        let (xs, s') := unpackBer bs L fuel (len - 1) 0 (s + 1)
        (.int acc :: xs, s')
    else ([], s)

/-- base64 の文字の値（`b64_xtable`）。ほかは none。 -/
def b64Val (c : Nat) : Option Nat :=
  if 65 ≤ c && c ≤ 90 then some (c - 65) else if 97 ≤ c && c ≤ 122 then some (c - 71)
  else if 48 ≤ c && c ≤ 57 then some (c + 4) else if c == 43 then some 62 else if c == 47 then some 63 else none

/-- `m0`（厳密な base64）の繰り返し: 読んだバイトと、最後の a・b・c・d（`-1` は読めなかった印）、止まった位置。 -/
def unpackB64Strict (bs : List Nat) (L : Nat) : Nat → Nat → List Nat → Int → Int → Int → Int →
    Except UnpackErr (List Nat × Int × Int × Int × Int × Nat)
  | 0, s, out, a, b, c, d => .ok (out, a, b, c, d, s)
  | fuel + 1, s, out, a0, b0, c0, d0 =>
    if s < L then
      let bad : Except UnpackErr _ := .error (.arg "invalid base64")
      let x (i : Nat) : Int := ((b64Val (ubyte bs i)).map Int.ofNat).getD (-1)
      let a := x s
      if s + 1 ≥ L || a == -1 then bad else
      let b := x (s + 1)
      if s + 2 ≥ L || b == -1 then bad else
      if ubyte bs (s + 2) == 61 then
        if s + 4 == L && ubyte bs (s + 3) == 61 then .ok (out, a, b, -1, -1, s + 2) else bad
      else
      let c := x (s + 2)
      if s + 3 ≥ L || c == -1 then bad else
      if s + 4 == L && ubyte bs (s + 3) == 61 then .ok (out, a, b, c, -1, s + 3) else
      let d := x (s + 3)
      if d == -1 then bad else
      let o := [((a * 4 + b / 16) % 256).toNat, ((b * 16 + c / 4) % 256).toNat, ((c * 64 + d) % 256).toNat]
      unpackB64Strict bs L fuel (s + 4) (out ++ o) a b c d
    else .ok (out, a0, b0, c0, d0, s)

/-- `s` から先で、base64 の文字（`eq` なら `=` も）が最初にある位置。なければ `L`。 -/
def b64Skip (bs : List Nat) (L : Nat) (eq : Bool) : Nat → Nat → Nat
  | 0, s => s
  | fuel + 1, s =>
    if s < L && (b64Val (ubyte bs s)).isNone && !(eq && ubyte bs s == 61) then b64Skip bs L eq fuel (s + 1) else s

/-- `m`（読めない文字を飛ばす base64）の繰り返し: 読んだバイト、最後の a・b・c（`-1` は読めなかった印）、止まった位置。 -/
def unpackB64Loose (bs : List Nat) (L : Nat) : Nat → Nat → List Nat → Int → Int → Int → List Nat × Int × Int × Int × Nat
  | 0, s, out, a, b, c => (out, a, b, c, s)
  | fuel + 1, s, out, a0, b0, c0 =>
    if s < L then
      let x (i : Nat) : Int := if i < L then ((b64Val (ubyte bs i)).map Int.ofNat).getD (-1) else -1
      let s := b64Skip bs L false L s
      let a := x s
      if s ≥ L then (out, a, -1, -1, s) else
      let s := b64Skip bs L false L (s + 1)
      let b := x s
      if s ≥ L then (out, a, b, -1, s) else
      let s := b64Skip bs L true L (s + 1)
      let c := x s
      if ubyte bs s == 61 || s ≥ L then (out, a, b, c, s) else
      let s := b64Skip bs L true L (s + 1)
      let d := x s
      if ubyte bs s == 61 || s ≥ L then (out, a, b, c, s) else
      let o := [((a * 4 + b / 16) % 256).toNat, ((b * 16 + c / 4) % 256).toNat, ((c * 64 + d) % 256).toNat]
      unpackB64Loose bs L fuel (s + 1) (out ++ o) (-1) b c
    else (out, a0, b0, c0, s)

/-- 16進の数字の値（`hex2num`。大文字・小文字）。 -/
def unpackHex (c : Nat) : Option Nat :=
  if 48 ≤ c && c ≤ 57 then some (c - 48) else if 97 ≤ c && c ≤ 102 then some (c - 87)
  else if 65 ≤ c && c ≤ 70 then some (c - 55) else none

/-- `M`（quoted-printable）の繰り返し: 書いたバイト、最後に書き終えた位置 `ss`、止まった位置。 -/
def unpackQp (bs : List Nat) (L : Nat) : Nat → Nat → Nat → List Nat → List Nat × Nat × Nat
  | 0, s, ss, out => (out, ss, s)
  | fuel + 1, s, ss, out =>
    if s < L then
      if ubyte bs s == 61 then
        let s := s + 1
        if s == L then (out, ss, s) else
        let s := if s + 1 < L && ubyte bs s == 13 && ubyte bs (s + 1) == 10 then s + 1 else s
        if ubyte bs s != 10 then
          match unpackHex (ubyte bs s) with
          | none => (out, ss, s)
          | some c1 =>
            let s := s + 1
            if s == L then (out, ss, s) else
            match unpackHex (ubyte bs s) with
            | none => (out, ss, s)
            | some c2 => unpackQp bs L fuel (s + 1) (s + 1) (out ++ [c1 * 16 + c2])
        else unpackQp bs L fuel (s + 1) (s + 1) out
      else unpackQp bs L fuel (s + 1) (s + 1) (out ++ [ubyte bs s])
    else (out, ss, s)

/-- `u`（uuencode）の1つの4文字: 読めない文字は 0 で、位置を進めない。 -/
def uuChar (bs : List Nat) (L s : Nat) : Nat × Nat :=
  if s < L && 32 ≤ ubyte bs s && ubyte bs s < 97 then ((ubyte bs s - 32) % 64, s + 1) else (0, s)

/-- `u` の1行の中身: `len` バイトを3バイトずつ。 -/
def uuBody (bs : List Nat) (L : Nat) : Nat → Nat → Nat → List Nat → List Nat × Nat
  | 0, _, s, out => (out, s)
  | fuel + 1, len, s, out =>
    if len > 0 then
      let m := min len 3
      let (a, s) := uuChar bs L s
      let (b, s) := uuChar bs L s
      let (c, s) := uuChar bs L s
      let (d, s) := uuChar bs L s
      let h := [(a * 4 + b / 16) % 256, (b * 16 + c / 4) % 256, (c * 64 + d) % 256]
      uuBody bs L fuel (len - m) s (out ++ h.take m)
    else (out, s)

/-- `u` の行の繰り返し（`buflen` は CRuby が先に確保する長さ `(send - s) * 3 / 4`）。 -/
def unpackUu (bs : List Nat) (L buflen : Nat) : Nat → Nat → Nat → List Nat → List Nat × Nat
  | 0, s, _, out => (out, s)
  | fuel + 1, s, total, out =>
    if s < L && 32 < ubyte bs s && ubyte bs s < 97 then
      let len := (ubyte bs s - 32) % 64
      let total' := total + len
      let (len, total') := if total' > buflen then (len - (total' - buflen), buflen) else (len, total')
      let (out, s) := uuBody bs L (len + 1) len (s + 1) out
      let s := if s < L && ubyte bs s != 13 && ubyte bs s != 10 then s + 1 else s
      let s := if s < L && ubyte bs s == 13 then s + 1 else s
      let s := if s < L && ubyte bs s == 10 then s + 1 else s
      unpackUu bs L buflen fuel s total' out
    else (out, s)

/-- `b`・`B`・`h`・`H` の文字列: `w` ビットずつ `len` 個（`hi` は上の位から）。 -/
def unpackBits (bs : List Nat) (s len w : Nat) (hi : Bool) : List Nat :=
  let per := 8 / w
  (List.range len).map (fun i =>
    let byte := ubyte bs (s + i / per)
    let k := if hi then per - 1 - i % per else i % per
    let v := (byte / 2 ^ (w * k)) % 2 ^ w
    if v < 10 then 48 + v else 87 + v)

/-- 書式の1つの型を読む: 型 `t`、`_`・`!`、`<`・`>`、`*` か、数、位置 `s`。取り出した値と、次の位置か例外。 -/
def unpackOne (bs : List Nat) (fmtAll : List Nat) (t : Nat) (nat : Bool) (en : Option Nat) (star : Bool) (len s : Nat) :
    List UnpackItem × Except UnpackErr Nat :=
  let L := bs.length
  let rest := L - s
  let str (xs : List Nat) (s' : Nat) : List UnpackItem × Except UnpackErr Nat := ([.bin xs], .ok s')
  match Char.ofNat t with
  | '%' => ([], .error (.arg "% is not supported"))
  | 'A' =>
    let n := min len rest
    let xs := ((bs.drop s).take n).reverse.dropWhile (fun c => c == 32 || c == 0) |>.reverse
    str xs (s + n)
  | 'Z' =>
    let n := min len rest
    let xs := ((bs.drop s).take n).takeWhile (· != 0)
    let t := s + xs.length
    let t := if t < L then t + 1 else t
    str xs (if star then t else s + n)
  | 'a' => let n := min len rest; str ((bs.drop s).take n) (s + n)
  | 'b' | 'B' =>
    let n := if star || len > rest * 8 then rest * 8 else len
    str (unpackBits bs s n 1 (t == 66)) (s + (n + 7) / 8)
  | 'h' | 'H' =>
    let n := if star || len > rest * 2 then rest * 2 else len
    str (unpackBits bs s n 4 (t == 72)) (s + (n + 1) / 2)
  | 'e' | 'E' | 'f' | 'F' | 'd' | 'D' | 'g' | 'G' => ([], .error (.oom "unpack of a floating-point directive"))
  | 'p' | 'P' => ([], .error (.oom "unpack of a pointer directive"))
  | 'U' =>
    let n := min len rest
    unpackUtf8s bs L (n + 1) n s
  | 'w' =>
    let (xs, s') := unpackBer bs L (rest + 1) len 0 s
    (xs, .ok s')
  | 'm' =>
    if len == 0 then
      match unpackB64Strict bs L (rest + 1) s [] (-1) (-1) 0 0 with
      | .error e => ([], .error e)
      | .ok (out, a, b, c, d, s') =>
        if c == -1 then
          if b % 16 != 0 then ([], .error (.arg "invalid base64"))
          else str (out ++ [((a * 4 + b / 16) % 256).toNat]) s'
        else if d == -1 then
          if c % 4 != 0 then ([], .error (.arg "invalid base64"))
          else str (out ++ [((a * 4 + b / 16) % 256).toNat, ((b * 16 + c / 4) % 256).toNat]) s'
        else str out s'
    else
      let (out, a, b, c, s') := unpackB64Loose bs L (rest + 1) s [] (-1) (-1) (-1)
      let out :=
        if a != -1 && b != -1 then
          if c == -1 then out ++ [((a * 4 + b / 16) % 256).toNat]
          else out ++ [((a * 4 + b / 16) % 256).toNat, ((b * 16 + c / 4) % 256).toNat]
        else out
      str out s'
  | 'M' =>
    let (out, ss, s') := unpackQp bs L (rest + 1) s s []
    str (out ++ (bs.drop ss).take (L - ss)) s'
  | 'u' =>
    let (out, s') := unpackUu bs L (rest * 3 / 4) (rest + 1) s 0 []
    str out s'
  | '@' => if len > L then ([], .error (.arg "@ outside of string")) else ([], .ok len)
  | 'X' => if len > s then ([], .error (.arg "X outside of string")) else ([], .ok (s - len))
  | 'x' => if len > rest then ([], .error (.arg "x outside of string")) else ([], .ok (s + len))
  | _ =>
    match unpackIntType t nat with
    | some (size, signed, big0) =>
      let big := match en with | some e => e == 62 | none => big0
      let avail := rest / size
      let (n, pad) := if len > avail then (avail, if star then 0 else len - avail) else (len, 0)
      if pad > unpackPadMax then ([], .error (.oom "unpack with a count far beyond the string"))
      else
        let xs := (List.range n).map (fun k => UnpackItem.int (unpackInt ((bs.drop (s + k * size)).take size) big signed))
        (xs ++ List.replicate pad .pad, .ok (s + n * size))
    | none =>
      if fmtAll.all (fun c => 32 ≤ c && c ≤ 126) then
        ([], .error (.arg s!"unknown unpack directive '{Char.ofNat t}' in '{String.ofList (fmtAll.map Char.ofNat)}'"))
      else ([], .error (.oom "unpack with an unknown directive in a format with an unprintable character"))

/-- 書式の残り `p` を先頭から読む（`pack_unpack_internal` の `while (p < pend)`）。 -/
def unpackGo (bs : List Nat) (fmtAll : List Nat) : Nat → List Nat → Nat → List UnpackItem × Option UnpackErr
  | 0, _, _ => ([], none)
  | _ + 1, [], _ => ([], none)
  | fuel + 1, t :: p, s =>
    if unpackSpace t then unpackGo bs fmtAll fuel p s
    else if t == 35 then unpackGo bs fmtAll fuel (unpackSkipEol p) s
    else match unpackMods t false none p with
      | .error e => ([], some e)
      | .ok (nat, en, p) =>
        let cnt : Except UnpackErr (Bool × Nat × List Nat) :=
          match p with
          | [] => .ok (false, 1, [])
          | 42 :: p => .ok (true, bs.length - s, p)
          | c :: p' =>
            if unpackDigit c then
              let (n, p'') := unpackNum 0 (c :: p')
              if n ≥ 2 ^ 63 then .error (.range "pack length too big") else .ok (false, n, p'')
            else .ok (false, if t == 64 then 0 else 1, c :: p')
        match cnt with
        | .error e => ([], some e)
        | .ok (star, len, p) =>
          match unpackOne bs fmtAll t nat en star len s with
          | (xs, .error e) => (xs, some e)
          | (xs, .ok s') =>
            let (ys, e) := unpackGo bs fmtAll fuel p s'
            (xs ++ ys, e)

/-- `bs.unpack(fmt)` の取り出した値と例外。 -/
def unpackRun (bs fmt : List Nat) : List UnpackItem × Option UnpackErr :=
  unpackGo bs fmt (fmt.length + 1) fmt 0

end SpinelSem
