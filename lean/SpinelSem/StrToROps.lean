/-!
# `String#to_r` の文字列の読み取り

docs/decisions/2026-12-16-struct-string-more.md。CRuby 4.0.4 の rational.c の `parse_rat`（`strict` でない形）・`read_num` と、
bignum.c の `rb_int_parse_cstr`（10進・`RB_INT_PARSE_UNDERSCORE` だけ。符号・接頭辞・空白は読まない）を、文字の並び
（`List Char`）の上の関数に写した。評価器（`Eval.lean`）の `String#to_r` が使う。

`rb_int_parse_cstr` は文字列の終わりの先を NUL として読む（CRuby の String は終わりに NUL を置く）ので、ここでも並びの終わりを
NUL と同じに扱う。指数で 10 の累乗を掛ける・割る分の大きさが `strToRExpMax` を越えるものは意味論の対象外にする。
-/

namespace SpinelSem

/-- `parse_rat` の結果: 既約の分数（分母は正）、0 で割った（ZeroDivisionError）、意味論の対象外。 -/
inductive RatParse where
  | ok (n : Int) (d : Nat)
  | zeroDiv
  | oom
  deriving Repr, DecidableEq

/-- 指数の大きさの上限（これを越えると `f_expt10` が Float を返す・大きな数を作ることがあるので扱わない）。 -/
def strToRExpMax : Nat := 10000

/-- C の `isspace`（C ロケール）。 -/
def ratSpace (c : Char) : Bool :=
  c = ' ' || c = '\t' || c = '\n' || c = '\x0b' || c = '\x0c' || c = '\r'

/-- `rb_int_parse_cstr` の、先頭が `0` で長さが 2 以上のときの繰り返し（"squeeze preceding 0s"）。`cur` はいまの位置で、先頭の
文字は読んだ `0` か `_`。次の文字が `0` なら数字に数えて進み、`_` なら進む（続けて2つ目の `_` ならそこで止まる）。ほかの文字なら
そこで止まるが、それが終わり（NUL）か空白なら1つ戻る。止まった位置と、数えた数字の数を返す。 -/
def ratSqueeze : List Char → Nat → Nat → List Char × Nat
  | [], _, nd => ([], nd)
  | c0 :: t, us, nd =>
    match t with
    | [] => (c0 :: t, nd)
    | c :: _ =>
      if c = '0' then ratSqueeze t 0 (nd + 1)
      else if c = '_' then (if us + 1 ≥ 2 then (t, nd) else ratSqueeze t (us + 1) nd)
      else if ratSpace c then (c0 :: t, nd)
      else (t, nd)

/-- 数字の並び（`ruby_scan_digits` と、`_` があるときの `str2big_scan_digits`）: 数字の間に `_` を1つずつ置いてよい。
`_` の後ろが数字でなければその `_` の前で終わる。値・数字の数・残りを返す。 -/
def ratRun : List Char → Nat → Nat → Nat × Nat × List Char
  | [], v, n => (v, n, [])
  | c :: r, v, n =>
    if c.isDigit then ratRun r (v * 10 + (c.toNat - '0'.toNat)) (n + 1)
    else if c = '_' then
      match r with
      | d :: _ => if d.isDigit then ratRun r v n else (v, n, c :: r)
      | [] => (v, n, c :: r)
    else (v, n, c :: r)

/-- `rb_int_parse_cstr(s, len, &end, &ndigits, 10, RB_INT_PARSE_UNDERSCORE)`: 値（`none` は nil）・続き・数字の数。
数字がなくても、先頭の 0 を読んでいれば 0。 -/
def ratInt (cs : List Char) : Option (Nat × List Char × Nat) :=
  match cs with
  | [] => none
  | c :: t =>
    let (rest, nd) := if c = '0' ∧ t ≠ [] then ratSqueeze cs 0 1 else (cs, 0)
    match rest with
    | d :: _ =>
      if d.isDigit then
        let (v, n, r) := ratRun rest 0 0
        some (v, r, nd + n)
      else if nd > 0 then some (0, rest, nd) else none
    | [] => if nd > 0 then some (0, [], nd) else none

/-- `read_num` の指数の部分: `ok` のとき、`e`・`E` の後ろに1文字以上あれば、符号と数字を読む。数字が読めなければ指数は
変えない（位置は符号の後ろ）。`fn` は小数部の数字の数。 -/
def ratExp (num nexp fn : Int) : List Char → Bool × Int × Int × List Char
  | e :: c :: r =>
    if e = 'e' ∨ e = 'E' then
      let (neg, r1) := if c = '-' then (true, r) else if c = '+' then (false, r) else (false, c :: r)
      match ratInt r1 with
      | none => (true, num, nexp, r1)
      | some (x, r2, _) =>
        if x = 0 then (true, num, nexp, r2)
        else (true, num, (if neg then (x : Int) + fn else -((x : Int) - fn)), r2)
    else (true, num, nexp, e :: c :: r)
  | cs => (true, num, nexp, cs)

/-- `read_num`: 読めたか・数（小数点を除いた数字の値）・10 の何乗で割るか・続き。 -/
def ratNum (cs : List Char) : Bool × Int × Int × List Char :=
  let first : Option (Bool × Nat × List Char) :=
    match cs with
    | '.' :: _ => some (false, 0, cs)
    | [] => some (false, 0, [])
    | _ => (ratInt cs).map (fun (n, r, _) => (true, n, r))
  match first with
  | none => (false, 0, 0, cs)
  | some (ok, n, rest) =>
    match rest with
    | '.' :: r =>
      match ratInt r with
      | none => (true, n, 0, r)
      | some (fp, r2, count) =>
        let num : Int := if n = 0 then fp else n * 10 ^ count + fp
        ratExp num count count r2
    | _ => if ok then ratExp n 0 0 rest else (false, n, 0, rest)

/-- 最大公約数で割った分数（分母は正）。 -/
def ratReduce (n : Int) (d : Nat) : RatParse :=
  let g := Nat.gcd n.natAbs d
  .ok (n / g) (d / g)

/-- `parse_rat(s, e, 0, TRUE)`（`String#to_r`）。 -/
def strToRat (s : List Char) : RatParse :=
  let cs := s.dropWhile ratSpace
  let (neg, cs) := match cs with
    | '-' :: r => (true, r)
    | '+' :: r => (false, r)
    | _ => (false, cs)
  match ratNum cs with
  | (false, _, _, _) => .ok 0 1
  | (true, num, nexp, rest) =>
    let den : Option (Nat × Int) :=
      match rest with
      | '/' :: r =>
        match ratNum r with
        | (true, d, dexp, _) => if d = 0 then none else some (d.natAbs, nexp - dexp)
        | (false, _, _, _) => some (1, nexp)
      | _ => some (1, nexp)
    match den with
    | none => .zeroDiv
    | some (d, e) =>
      if e.natAbs > strToRExpMax then .oom
      else
        let (n', d') := if e < 0 then (num * 10 ^ e.natAbs, d) else (num, d * 10 ^ e.natAbs)
        ratReduce (if neg then -n' else n') d'

end SpinelSem
