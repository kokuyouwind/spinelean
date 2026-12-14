import SpinelSem.StrEditOps

/-!
# `Kernel#Integer` の文字列の読み取り

docs/decisions/2026-12-14-kernel-conversions.md。CRuby 4.0.4 の bignum.c の `rb_int_parse_cstr` を、読めないと例外にする形
（`badcheck`、`Integer("12")` が使う）で文字の並び（`List Char`）の上の関数に写した。`String#to_i` の寛い読み取り
（`parseInum`）と違い、数字の後ろに空白以外の文字があると読めない。評価器（`Eval.lean` の `nilConvO`）が使う。
-/

namespace SpinelSem

/-- 1桁目より後の数字の並び（`ruby_scan_digits` と `str2big_scan_digits`）: 数字の間に `_` を1つずつ置け、
数字の後ろは空白だけ（なくてもよい）。`_` で終わる・`_` が続く・空白の後ろに空白でない文字があると読めない（`none`）。 -/
def strictDigits (isSpace : Char → Bool) (b : Nat) (acc : Nat) : List Char → Option Nat
  | [] => some acc
  | [c] =>
    match digitIn b c with
    | some v => some (acc * b + v)
    | none => if c = '_' then none else if isSpace c then some acc else none
  | c :: d :: r =>
    match digitIn b c with
    | some v => strictDigits isSpace b (acc * b + v) (d :: r)
    | none =>
      if c = '_' then
        match digitIn b d with
        | some v => strictDigits isSpace b (acc * b + v) r
        | none => none
      else if isSpace c && (d :: r).all isSpace then some acc else none

/-- 先頭の `0` を読み飛ばす（`squeeze preceding 0s`）。`0` と、1つずつの `_` を読み、ほかの文字で止まる。
止まった文字が空白か文字列の終わりなら、最後に読んだ文字（`0` か `_`）から読み直す。`_` が2つ続いたら2つ目で止まる。 -/
def sqzZeros (isSpace : Char → Bool) (prev : Char) (us : Nat) : List Char → List Char
  | [] => [prev]
  | c :: r =>
    if c = '0' then sqzZeros isSpace '0' 0 r
    else if c = '_' then (if 2 ≤ us + 1 then c :: r else sqzZeros isSpace '_' (us + 1) r)
    else if isSpace c then prev :: c :: r
    else c :: r

/-- 2文字以上で `0` で始まる並びは、先頭の `0` を読み飛ばす（`sqzZeros`）。 -/
def sqzLead (isSpace : Char → Bool) : List Char → List Char
  | '0' :: t@(_ :: _) => sqzZeros isSpace '0' 0 t
  | r => r

/-- 先頭の符号（`-` は `some true`、`+` は `some false`、なければ `none`）と残り。 -/
def inumSign : List Char → Option Bool × List Char
  | '-' :: r => (some true, r)
  | '+' :: r => (some false, r)
  | r => (none, r)

/-- 接頭辞の後の数字の並び: 1文字目は基数 b の数字で、続きは `strictDigits`。 -/
def strictBody (isSpace : Char → Bool) (b : Nat) : List Char → Option Nat
  | c :: r => match digitIn b c with
    | some v => strictDigits isSpace b v r
    | none => none
  | [] => none

/-- `Integer(s, base)` の読み取りの結果: 読めた数、読めない（ArgumentError `invalid value for Integer(): ...`）、
基数が 2〜36 でない（ArgumentError `invalid radix n`）。 -/
inductive InumResult where
  | ok : Int → InumResult
  | bad : InumResult
  | radix : Int → InumResult
  deriving Repr, DecidableEq

/-- 接頭辞を読んで基数を決める。`base` が 0 以下なら接頭辞（`0x`・`0b`・`0o`・`0d`）で決め、`0` で始まるほかの2文字以上は 8、
それ以外は `-base`（`base < -1`）か 10。`base` が正ならその基数の接頭辞だけを読み飛ばす（1文字の文字列は読み飛ばさない）。
接頭辞の後ろに何もなければ読めない（`none`）。 -/
def inumPrefix (base : Int) (r : List Char) : Option (Int × List Char) :=
  if base ≤ 0 then
    match r with
    | '0' :: d :: t =>
      let l := d.toLower
      if l = 'x' ∨ l = 'b' ∨ l = 'o' ∨ l = 'd' then
        if t.isEmpty then none
        else some (if l = 'x' then 16 else if l = 'b' then 2 else if l = 'o' then 8 else 10, t)
      else some (8, r)
    | _ => some (if base < -1 then -base else 10, r)
  else
    match r with
    | '0' :: d :: t =>
      if basePrefix base.toNat = some d.toLower then (if t.isEmpty then none else some (base, t)) else some (base, r)
    | _ => some (base, r)

/-- `rb_int_parse_cstr` の `badcheck` の形。先頭の空白・符号・接頭辞を読み（それぞれの後ろに何もなければ読めない）、
基数を確かめ、先頭の `0` を読み飛ばしてから数字の並びを読む。 -/
def strictInum (isSpace : Char → Bool) (base : Int) (cs : List Char) : InumResult :=
  let r0 := cs.dropWhile isSpace
  if !cs.isEmpty && r0.isEmpty then .bad
  else
  let (sgn, r1) := inumSign r0
  if sgn.isSome && r1.isEmpty then .bad
  else
  match inumPrefix base r1 with
  | none => .bad
  | some (b, r) =>
    if ¬(2 ≤ b ∧ b ≤ 36) then .radix b
    else
    match strictBody isSpace b.toNat (sqzLead isSpace r) with
    | some n => .ok (if sgn = some true then -(n : Int) else n)
    | none => .bad

end SpinelSem
