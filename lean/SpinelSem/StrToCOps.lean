import SpinelSem.StrToROps
import SpinelSem.FloatParseOps
import SpinelSem.StrEditOps

/-!
# `String#to_c` の文字列の読み取り

docs/decisions/2026-12-16-string-to-c-sub-block.md。CRuby 4.0.4 の complex.c の `parse_comp`（`strict` でない形）・`read_comp`・
`read_rat_nos`・`read_num`・`read_digits`・`str2num` を、文字の並び（`List Char`）と読む位置（`Nat`）の上の関数に写した。
評価器（`Eval.lean`）の `String#to_c` が使う。

C の `read_comp` は、読んだ数の文字（`_` を除く）を作業用の場所 `b` に写し、読み終えた数ごとに `str2num` で数にする。ここでは
数ごとに写した文字を逆順の並びで持つ（`b--` は先頭を1つ捨てる）。`read_digits` は `_` で終わったとき、位置を `_` の並びの
1つ前まで戻す（`do (*s)--; while (**s == '_')`）。この戻り方も同じに写した（`"1_i"` は `1` の位置まで戻るので `i` を読まない）。
文字列の終わりの先は NUL として読む。極形式（`1@2`）は意味論の対象外。
-/

namespace SpinelSem

/-- `i` 番目の文字（終わりの先は NUL）。 -/
def compAt (cs : List Char) (i : Nat) : Char := cs.getD i '\x00'

/-- C の `isdigit`。 -/
def compDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- `read_digits` の、`_` で終わったときの戻り: 1つ戻り、そこが `_` ならさらに戻る。 -/
def compBack (cs : List Char) : Nat → Nat
  | 0 => 0
  | j + 1 => if compAt cs j = '_' then compBack cs j else j

/-- `read_digits` の繰り返し: `us` は直前が `_`（か始まり）か。2つ続いた `_` か、数字でも `_` でもない文字で止まる。 -/
def compDigitsLoop (cs : List Char) : Nat → Nat → Bool → List Char → Nat × Bool × List Char
  | 0, i, us, b => (i, us, b)
  | fuel + 1, i, us, b =>
    let c := compAt cs i
    if c = '_' then (if us then (i, us, b) else compDigitsLoop cs fuel (i + 1) true b)
    else if compDigit c then compDigitsLoop cs fuel (i + 1) false (c :: b)
    else (i, us, b)

/-- `read_digits`（`strict` でない形）: 読めたか・位置・写した文字（逆順）。先頭が数字でなければ何も読まない。 -/
def compDigits (cs : List Char) (i : Nat) (b : List Char) : Bool × Nat × List Char :=
  if !compDigit (compAt cs i) then (false, i, b)
  else
    let (j, us, b) := compDigitsLoop cs (cs.length + 1) i true b
    (true, if us then compBack cs j else j, b)

/-- `read_sign`: 符号があれば写して進む。 -/
def compSign (cs : List Char) (i : Nat) (b : List Char) : Option Char × Nat × List Char :=
  let c := compAt cs i
  if c = '-' ∨ c = '+' then (some c, i + 1, c :: b) else (none, i, b)

/-- `read_num`: 整数部・`.` と小数部・`e` と指数。読めない部分があれば、その前に写した1文字（`.`・`e` か符号）を捨てて止まる。 -/
def compNum (cs : List Char) (i : Nat) (b : List Char) : Bool × Nat × List Char :=
  let r1 := if compAt cs i ≠ '.' then compDigits cs i b else (true, i, b)
  match r1 with
  | (false, i, b) => (false, i, b)
  | (true, i, b) =>
    let r2 := if compAt cs i = '.' then
        match compDigits cs (i + 1) ('.' :: b) with
        | (false, i', b') => (false, i', b'.tail)
        | r => r
      else (true, i, b)
    match r2 with
    | (false, i, b) => (false, i, b)
    | (true, i, b) =>
      let c := compAt cs i
      if c = 'e' ∨ c = 'E' then
        let (_, i, b) := compSign cs (i + 1) (c :: b)
        match compDigits cs i b with
        | (false, i', b') => (false, i', b'.tail)
        | r => r
      else (true, i, b)

/-- `read_rat_nos`: 数と、`/` の後ろの分母の数字。 -/
def compRatNos (cs : List Char) (i : Nat) (b : List Char) : Bool × Nat × List Char :=
  match compNum cs i b with
  | (false, i, b) => (false, i, b)
  | (true, i, b) =>
    if compAt cs i = '/' then
      match compDigits cs (i + 1) ('/' :: b) with
      | (false, i', b') => (false, i', b'.tail)
      | r => r
    else (true, i, b)

/-- `isimagunit`。 -/
def compImagUnit (c : Char) : Bool := c = 'i' || c = 'I' || c = 'j' || c = 'J'

/-- Complex の部分になる数: Integer、Float、Rational（既約で分母は正）。 -/
inductive CompNum where
  | int (n : Int)
  | flt (x : Float.Model)
  | rat (n : Int) (d : Nat)

/-- `String#to_c` の結果: 実部と虚部、0 で割った（ZeroDivisionError）、意味論の対象外。 -/
inductive CompParse where
  | ok (re im : CompNum)
  | zeroDiv
  | oom

/-- `str2num`: `/` を含めば `rb_cstr_to_rat`（`parse_rat`。0 の分母は ZeroDivisionError）、`.`・`e`・`E` を含めば
`rb_cstr_to_dbl`、ほかは 10 進の `rb_cstr_to_inum`。`b` は写した文字（逆順）。 -/
def compStr2Num (b : List Char) : Except Bool CompNum :=
  let s := b.reverse
  if s.contains '/' then
    match strToRat s with
    | .ok n d => .ok (.rat n d)
    | .zeroDiv => .error true
    | .oom => .error false
  else if s.contains '.' ∨ s.contains 'e' ∨ s.contains 'E' then
    match cstrToDbl ratSpace false s with
    | .ok x => .ok (.flt x)
    | _ => .error false
  else .ok (.int (parseInum ratSpace 10 s))

/-- `rb_complex_new2(re, im)` を、`str2num` の結果から作る（`.error true` は ZeroDivisionError、`.error false` は対象外）。 -/
def compMake (re im : Except Bool CompNum) : CompParse :=
  match re, im with
  | .ok r, .ok i => .ok r i
  | .error true, _ => .zeroDiv
  | .error false, _ => .oom
  | .ok _, .error true => .zeroDiv
  | .ok _, .error false => .oom

/-- `read_comp`（`strict` でない形）。`String#to_c` は続きを読まないので、読めたかは使わない。 -/
def compRead (cs : List Char) (i : Nat) : CompParse :=
  let zero : Except Bool CompNum := .ok (.int 0)
  let (sign, i, b) := compSign cs i []
  if compImagUnit (compAt cs i) then
    compMake zero (.ok (.int (if sign = some '-' then -1 else 1)))
  else
  match compRatNos cs i b with
  | (false, _, b) => compMake (compStr2Num b) zero
  | (true, i, b) =>
    let num := compStr2Num b
    let c := compAt cs i
    if compImagUnit c then compMake zero num
    else if c = '@' then
      let (_, i2, b2) := compSign cs (i + 1) []
      let (_, _, b2) := compRatNos cs i2 b2
      let polar : CompParse := match num with
        | .error true => .zeroDiv
        | _ => .oom
      match b2 with
      | d :: _ => if compDigit d then polar else compMake num zero
      | [] => compMake num zero
    else if c = '-' ∨ c = '+' then
      let (sign2, i, b2) := compSign cs i []
      if compImagUnit (compAt cs i) then compMake num (.ok (.int (if sign2 = some '-' then -1 else 1)))
      else
        match compRatNos cs i b2 with
        | (false, _, _) => compMake num zero
        | (true, i, b2) =>
          -- 虚数の印がなくても、分母が 0 なら `str2num` が ZeroDivisionError にする
          compMake num (if compImagUnit (compAt cs i) then compStr2Num b2 else (compStr2Num b2).map (fun _ => .int 0))
    else compMake num zero

/-- `String#to_c`（`parse_comp(s, FALSE, &num)`）: 先頭の空白を飛ばして `read_comp`。 -/
def strToComp (cs : List Char) : CompParse :=
  compRead cs (cs.takeWhile ratSpace).length

end SpinelSem
