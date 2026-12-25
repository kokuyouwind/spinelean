/-!
# 添字の代入・書記素で分ける String のメソッドの部品

docs/decisions/2026-12-13-string-misc.md。CRuby 4.0.4 の string.c（`rb_str_aset`・`rb_str_update_0`・`rb_range_beg_len`・
`rb_str_enumerate_grapheme_clusters`）の振る舞いを、文字の並び（`List Char`）の上の関数に写した。評価器（`Eval.lean` の
`strOwnO`・`strNewElems`・`strBlockItems`）が使う。
-/

namespace SpinelSem

/-- ASCII の文字の並びを書記素（grapheme cluster）に分ける。ASCII で2文字が1つになるのは `\r\n` だけ（Unicode の規則 GB3。
ほかの制御文字は前後で切る GB4・GB5、ほかの ASCII の文字の間も切る GB999）。 -/
def asciiGraphemes : List Char → List (List Char)
  | [] => []
  | '\r' :: '\n' :: cs => ['\r', '\n'] :: asciiGraphemes cs
  | c :: cs => [c] :: asciiGraphemes cs

/-- `s[beg, len] = t`（CRuby の `rb_str_update_0`）: len が負なら IndexError、beg が長さより後ろか、負で先頭より前なら IndexError。
負の beg は末尾から数え、len が残りより長ければ残りまでにする。`.error` はクラスと説明。 -/
def strUpdate (cs : List Char) (beg len : Int) (t : List Char) : Except (String × String) (List Char) :=
  let slen : Int := cs.length
  if len < 0 then .error ("IndexError", s!"negative length {len}")
  else if slen < beg ∨ (beg < 0 ∧ beg + slen < 0) then .error ("IndexError", s!"index {beg} out of string")
  else
    let b := if beg < 0 then beg + slen else beg
    let l := if slen < len ∨ slen < b + len then slen - b else len
    .ok (cs.take b.toNat ++ t ++ cs.drop (b + l).toNat)

/-- Range `a..b`（`x` なら `a...b`）の、長さ `n` の並びでの始まりと長さ（CRuby の `rb_range_component_beg_len` の err = 2 の場合。
`String#[]=` が使う）。始まりのない Range は 0 から、終わりのない Range は末尾まで（`x` によらない）。負の端は末尾から数える。
始まりが先頭より前か長さより後ろなら RangeError、終わりは長さで切り、長さが負なら 0。 -/
def rangeBegLen (n : Nat) (a b : Option Int) (x : Bool) : Except (String × String) (Int × Int) :=
  let len : Int := n
  let a0 := a.getD 0
  let beg := if a0 < 0 then a0 + len else a0
  if beg < 0 ∨ len < beg then .error ("RangeError", "out of range")
  else
    let e := match b with
      | some b => (if x then id else (· + 1)) (if b < 0 then b + len else b)
      | none => len
    let e := if len < e then len else e
    -- `LONG_MAX` を含む Range は、終わりに 1 を足して `long` をあふれさせる（`end++`）: 始まりが 0 なら長さは負になって 0、
    -- ほかは始まりを引くときにもう一度あふれて正になる
    if x = false ∧ b = some 9223372036854775807 then .ok (beg, if beg = 0 then 0 else 9223372036854775808 - beg)
    else .ok (beg, if e - beg < 0 then 0 else e - beg)

end SpinelSem
