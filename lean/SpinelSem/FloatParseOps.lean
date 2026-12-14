import SpinelSem.FloatOps
import SpinelSem.StrEditOps

/-!
# `Float(s)`・`String#to_f` の文字列の読み取り

docs/decisions/2026-12-14-float-parse.md。CRuby 4.0.4 の missing/dtoa.c の `ruby_strtod`（`strtod`）と、object.c の
`rb_cstr_to_dbl_raise`（`strtod` が途中で止まったら、数字の間の `_` を除いた写しを作って読み直す）を、文字の並び
（`List Char`）の上の関数に写した。評価器（`Eval.lean`）の `Float(s)` と `String#to_f` が使う。

10進の数は、読んだ数字の並び m と指数 e の値 m × 10^e を正しく丸める（`floatLit`。CRuby の `strtod` も正しく丸める）。
ただし `ruby_strtod` は有効数字が 60 桁（`DBL_DIG * 4`）を越えた後ろの小数部の数字を丸めずに捨て、指数は 19999 で頭打ちにする。
読み直しの写しは 60 文字（指数の文字を読んだ後は 69 文字）までしか持たないので、長い文字列は後ろが落ちる。
どちらも CRuby の挙動なのでそのまま写した。

16進（`0x1.8p1`）は、数字を倍精度の足し算で積むので、有効なビットが 53 を越えると丸めが入る。53 ビット以内なら値はちょうどで、
`ldexp` の丸めは正しい丸めと同じなので、そのときだけ扱う（越えたら意味論の対象外）。
-/

namespace SpinelSem

/-- 10進の数字の値。 -/
def strtodDigit (c : Char) : Nat := c.toNat - '0'.toNat

/-- 整数部の数字: 仮数に積んだ値、桁数、残り。 -/
def strtodInt (m nd : Nat) : List Char → Nat × Nat × List Char
  | c :: r => if c.isDigit then strtodInt (m * 10 + strtodDigit c) (nd + 1) r else (m, nd, c :: r)
  | [] => (m, nd, [])

/-- 小数部の数字（`have_dig` の繰り返し）。`nd` は有効数字の桁数、`nz` はまだ仮数に積んでいない 0 の数、`nf` は仮数に積んだ
小数の桁数、`m` は仮数。有効数字が 60 桁を越えたら、後ろの数字は読むだけで仮数に積まない。 -/
def strtodFrac (nd nz nf m : Nat) : List Char → Nat × Nat × Nat × Nat × List Char
  | c :: r =>
    if c.isDigit then
      if 60 < nd ∨ c = '0' then strtodFrac nd (nz + 1) nf m r
      else strtodFrac (nd + nz + 1) 0 (nf + nz + 1) (m * 10 ^ (nz + 1) + strtodDigit c) r
    else (nd, nz, nf, m, c :: r)
  | [] => (nd, nz, nf, m, [])

/-- 指数部（`e` の後ろ）: 符号と数字。数字がなければ指数として読まない（`none`）。大きさは 19999 で頭打ち。 -/
def strtodExp (cs : List Char) : Option (Int × List Char) :=
  let (neg, r) : Bool × List Char := match cs with
    | '-' :: t => (true, t)
    | '+' :: t => (false, t)
    | t => (false, t)
  match r with
  | c :: _ =>
    if c.isDigit then
      let ds := r.takeWhile Char.isDigit
      let e : Int := min (ds.foldl (fun a d => a * 10 + strtodDigit d) 0) 19999
      some (if neg then -e else e, r.drop ds.length)
    else none
  | [] => none

/-- 符号の後ろの10進の数: 仮数 m と指数 e（値は m × 10^e）と残り。数字がひとつもなければ `none`（`ret0`）。
小数点の後ろに数字がなくても小数点までは読む（`"1."`）。 -/
def strtodDec (cs : List Char) : Option (Nat × Int × List Char) :=
  let nz0 := cs.head? = some '0'
  let (mi, nd0, r1) := strtodInt 0 0 (cs.dropWhile (· = '0'))
  let (nd, nz, nf, m, r2) : Nat × Nat × Nat × Nat × List Char :=
    match r1 with
    | '.' :: r =>
      match r with
      | c :: _ =>
        if !c.isDigit then (nd0, 0, 0, mi, r)
        else if nd0 = 0 then
          -- 整数部がないとき、小数点の後ろの 0 は有効数字に数えない
          let z := (r.takeWhile (· = '0')).length
          let r' := r.drop z
          if (r'.head?.map Char.isDigit).getD false then strtodFrac 0 0 z 0 r' else (0, z, 0, 0, r')
        else strtodFrac nd0 0 0 mi r
      | [] => (nd0, 0, 0, mi, [])
    | r => (nd0, 0, 0, mi, r)
  if nd = 0 ∧ nz = 0 ∧ !nz0 then none
  else
    let (e, r3) : Int × List Char := match r2 with
      | c :: t => if c = 'e' ∨ c = 'E' then (strtodExp t).getD (0, r2) else (0, r2)
      | [] => (0, [])
    if nd = 0 then some (0, 0, r3) else some (m, e - nf, r3)

/-- 16進の指数（`p` の後ろ）の数字。`nd + dsign * nd0` が 2095 を越えたら、後ろの数字は読み飛ばす。 -/
def hexExpDigits (dsign nd0 nd : Int) : List Char → Int × List Char
  | c :: r =>
    if c.isDigit then
      let nd := nd * 10 + strtodDigit c
      if nd + dsign * nd0 > 2095 then (nd, r.dropWhile Char.isDigit) else hexExpDigits dsign nd0 nd r
    else (nd, c :: r)
  | [] => (nd, [])

/-- 16進の数字の並びを仮数に積む: 仮数、桁数、残り。 -/
def hexDigits (m n : Nat) : List Char → Nat × Nat × List Char
  | c :: r => match digitIn 16 c with
    | some v => hexDigits (m * 16 + v) (n + 1) r
    | none => (m, n, c :: r)
  | [] => (m, n, [])

/-- `0x` の後ろの16進の数: 仮数 m と2の指数 k（値は m × 2^k）と残り。読めなければ `none`（`ret0`）。 -/
def strtodHex (cs : List Char) : Option (Nat × Int × List Char) :=
  match cs with
  | [] => none
  | c :: _ =>
    if (digitIn 16 c).isNone ∧ c ≠ '.' then none
    else
    let r0 := cs.dropWhile (· = '0')
    if c = '0' ∧ r0.isEmpty then some (0, 0, [])
    else
    -- 整数部: 1桁ごとに nd0 が 4 増える（最初の桁の重みが 1）
    let (mi, ni, r1) := hexDigits 0 0 r0
    let nd0 : Int := 4 * ni - 4
    let (m, n, nd0, r2) : Nat × Nat × Int × List Char :=
      match r1 with
      | '.' :: r =>
        match r with
        | d :: _ =>
          if (digitIn 16 d).isNone then (mi, ni, nd0, r)
          else
            -- 整数部がなければ、小数点の後ろの 0 は桁を下げるだけ
            let z := if nd0 < 0 then (r.takeWhile (· = '0')).length else 0
            let (m, n, r') := hexDigits mi ni (r.drop z)
            (m, n, nd0 - 4 * z, r')
        | [] => (mi, ni, nd0, [])
      | r => (mi, ni, nd0, r)
    match r2 with
    | p :: t =>
      if p = 'p' ∨ p = 'P' then
        let (dsign, t) : Int × List Char := match t with
          | '+' :: u => (1, u)
          | '-' :: u => (-1, u)
          | u => (1, u)
        match t with
        | d :: _ =>
          if d.isDigit then
            let (nd, r3) := hexExpDigits dsign nd0 0 t
            some (m, nd0 + nd * dsign - 4 * (n - 1 : Int), r3)
          else none
        | [] => none
      else some (m, nd0 - 4 * (n - 1 : Int), r2)
    | [] => some (m, nd0 - 4 * (n - 1 : Int), [])

/-- 2 で割り切れるだけ割る（`k` 回まで）。 -/
def stripTwos : Nat → Nat → Nat
  | 0, m => m
  | k + 1, m => if m ≠ 0 ∧ m % 2 = 0 then stripTwos k (m / 2) else m

/-- m × 2^k を倍精度に丸めた値。m の 1 の立つビットの幅が 53 を越えれば `none`（`ruby_strtod` の足し算で丸めが入る）。 -/
def hexValue (m : Nat) (k : Int) : Option Float.Model :=
  if m = 0 then some posZero
  else if stripTwos (m.log2 + 1) m < 2 ^ 53 then
    some (if 0 ≤ k then floatLit (m * 2 ^ k.toNat) 0 else floatLit (m * 5 ^ (-k).toNat) k)
  else none

/-- `ruby_strtod`: 先頭の空白と符号を読み、16進か10進の数を読む。読んだ値（`none` は意味論の対象外）と、読んだ後ろの残り。
数が読めなければ値は 0.0 で、残りは入力のまま（`ret0`）。 -/
def rubyStrtod (isSpace : Char → Bool) (cs : List Char) : Option Float.Model × List Char :=
  let r := cs.dropWhile isSpace
  let (neg, r) : Bool × List Char := match r with
    | '-' :: t => (true, t)
    | '+' :: t => (false, t)
    | t => (false, t)
  let sgn (x : Float.Model) : Float.Model := if neg then -x else x
  let dec : Option Float.Model × List Char :=
    match strtodDec r with
    | none => (some posZero, cs)
    | some (m, e, rest) => (some (sgn (floatLit m e)), rest)
  match r with
  | '0' :: x :: t =>
    if x = 'x' ∨ x = 'X' then
      match strtodHex t with
      | none => (some posZero, cs)
      | some (m, k, rest) => ((hexValue m k).map sgn, rest)
    else dec
  | _ => dec

/-- `rb_cstr_to_dbl_raise` の読み直しの写しを作る途中の状態。`buf` は写し（逆順）、`lim` は写しに入れられる長さ（指数の文字を
読むまで 60、読んだ後は 69）、`expSeen` は指数の文字を読んだか、`prev` は直前の文字、`dot` は小数点を読んだか、
`base` は `_` の両側に許す数字の基数、`expL` は指数の文字（10進は `e`、16進は `p`）。 -/
structure DblBuf where
  buf : List Char
  lim : Nat
  expSeen : Bool
  prev : Char
  dot : Bool
  base : Nat
  expL : Char

/-- 写しに1文字足す（入るときだけ）。 -/
def DblBuf.push (s : DblBuf) (c : Char) : DblBuf :=
  if s.buf.length < s.lim then { s with buf := c :: s.buf } else s

/-- `strtod` が止まったところから後ろを写す（`while (*p)` の繰り返し）。`_` は前後が数字のときだけ除き、指数の文字の後ろの
符号と先頭の 0 を読み、空白の後ろは空白だけを許す。許さない文字があれば、`badcheck` なら読めない（`none`）、そうでなければ
そこで写すのをやめる。`fuel` は残りの文字の数より多く渡す（毎回1文字以上読む）。 -/
def dblBufLoop (isSpace : Char → Bool) (badcheck : Bool) : Nat → DblBuf → List Char → Option DblBuf
  | 0, s, _ => some s
  | _ + 1, s, [] => some s
  | fuel + 1, s, c :: r =>
    let stop : Option DblBuf := if badcheck then none else some s
    let next : Option (Char × List Char) :=
      if c = '_' then
        if s.buf.isEmpty || (digitIn s.base s.prev).isNone then none
        else match r with
          | d :: r' => if (digitIn s.base d).isSome then some (d, r') else none
          | [] => none
      else some (c, r)
    match next with
    | none => stop
    | some (pc, r) =>
      if !s.expSeen && pc.toLower = s.expL then
        let s := { s with buf := pc :: s.buf, lim := 69, expSeen := true, prev := pc, base := 10 }
        let (s, r) : DblBuf × List Char := match r with
          | x :: t => if x = '+' ∨ x = '-' then ({ s with buf := x :: s.buf, prev := x }, t) else (s, r)
          | [] => (s, r)
        let (s, r) : DblBuf × List Char := match r with
          | '0' :: t => ({ s with buf := '0' :: s.buf, prev := '0' }, t.dropWhile (· = '0'))
          | _ => (s, r)
        dblBufLoop isSpace badcheck fuel s r
      else if isSpace pc then
        let r := r.dropWhile isSpace
        if !r.isEmpty then stop else some ({ s with prev := pc }.push pc)
      else if (if pc = '.' then s.dot else (digitIn s.base pc).isNone) then stop
      else dblBufLoop isSpace badcheck fuel ({ s with prev := pc, dot := s.dot || pc = '.' }.push pc) r

/-- 読み直しの写し（`rb_cstr_to_dbl_raise` の `buf`）。`p` は先頭の空白を除いた文字列、`stop` は最初の `strtod` が読んだ文字の数。
写しを作れなければ（`badcheck` で許さない文字があれば）`none`。 -/
def dblBuf (isSpace : Char → Bool) (badcheck : Bool) (p : List Char) (stop : Nat) : Option (List Char) :=
  let s0 : DblBuf := { buf := [], lim := 60, expSeen := false, prev := '\x00', dot := false, base := 10, expL := 'e' }
  -- 符号
  let (s, q) : DblBuf × List Char := match p with
    | x :: t => if x = '+' ∨ x = '-' then ({ s0 with buf := [x], prev := x }, t) else (s0, p)
    | [] => (s0, p)
  -- 先頭の 0 と `0x`（続く 0 は読み飛ばす）
  let (s, q) : DblBuf × List Char := match q with
    | '0' :: t =>
      let s := { s with buf := '0' :: s.buf, prev := '0' }
      match t with
      | x :: u =>
        if x = 'x' ∨ x = 'X' then
          ({ s with buf := 'x' :: s.buf, prev := 'x', base := 16, expL := 'p' }, u.dropWhile (· = '0'))
        else if x = '0' then (s, t.dropWhile (· = '0'))
        else (s, t)
      | [] => (s, t)
    | _ => (s, q)
  -- `strtod` が読んだところまでは、60 文字までそのまま写す
  let k := min (stop - (p.length - q.length)) (s.lim - s.buf.length)
  let s := { s with buf := (q.take k).reverse ++ s.buf, prev := (q.take k).getLast?.getD s.prev }
  (dblBufLoop isSpace badcheck (q.length + 1) s (q.drop k)).map (·.buf.reverse)

/-- 文字列を倍精度に読んだ結果: 値、読めない（`Float()` は ArgumentError）、意味論の対象外（16進で 53 ビットを越える）。 -/
inductive DblResult where
  | ok : Float.Model → DblResult
  | bad : DblResult
  | oom : DblResult

/-- `rb_cstr_to_dbl_raise`。`badcheck` は `Float(s)`（全体が数でなければ読めない）、そうでなければ `String#to_f`（読めるところ
まで読む。先頭が `0x` なら 0.0）。最初の `strtod` が文字列の終わりまで読めばその値、途中で止まれば `_` を除いた写しを
読み直す。 -/
def cstrToDbl (isSpace : Char → Bool) (badcheck : Bool) (cs : List Char) : DblResult :=
  let res (x : Option Float.Model) : DblResult := match x with
    | some v => .ok v
    | none => .oom
  let hex0 (l : List Char) : Bool := l.take 2 = ['0', 'x'] ∨ l.take 2 = ['0', 'X']
  let p := cs.dropWhile isSpace
  if !badcheck && hex0 p then .ok posZero
  else
  let (d, rest) := rubyStrtod isSpace p
  if rest.length = p.length then (if badcheck then .bad else res d)
  else if rest.isEmpty then res d
  else
  match dblBuf isSpace badcheck p (p.length - rest.length) with
  | none => .bad
  | some b =>
    if !badcheck && hex0 b then .ok posZero
    else
    let (d, rest) := rubyStrtod isSpace b
    if badcheck && (rest.length = b.length ∨ !(rest.all isSpace)) then .bad else res d

end SpinelSem
