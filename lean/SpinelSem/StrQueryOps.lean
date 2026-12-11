/-!
# String の問い合わせと新しい String を返すメソッドの部品

docs/decisions/2026-12-11-string-queries.md。CRuby 4.0.4 の string.c（`rb_str_strip`・`rb_str_chomp`・`rb_str_ljust`・
`rb_str_index_m`・`rb_str_rindex_m`・`rb_str_squeeze`・`rb_str_capitalize`・`rb_str_swapcase`・`str_casecmp`）を、
文字の並び（`List Char`）の上の関数に写した。評価器（`Eval.lean` の `strSendMore`）が使う。
意味論は ASCII の文字列だけを扱う（`strSendMore` が ASCII でない文字列を意味論の対象外にする）ので、大文字と小文字・空白は ASCII のもの。
-/

namespace SpinelSem

/-- `strip`・`lstrip`・`rstrip` が取り除く文字: NUL と空白（`\t\n\v\f\r` と ` `）。CRuby 4.0.4 は両端とも NUL を取り除く。 -/
def isStripChar (c : Char) : Bool :=
  c = '\x00' || c = ' ' || c = '\t' || c = '\n' || c = '\x0b' || c = '\x0c' || c = '\r'

/-- `lstrip`: 先頭の `isStripChar` を取り除く。 -/
def charsLstrip (cs : List Char) : List Char := cs.dropWhile isStripChar

/-- `rstrip`: 末尾の `isStripChar` を取り除く。 -/
def charsRstrip (cs : List Char) : List Char := (cs.reverse.dropWhile isStripChar).reverse

/-- 引数のない `chomp`: 末尾の `\r\n`・`\n`・`\r` を1つ取り除く。 -/
def charsChomp (cs : List Char) : List Char :=
  match cs.reverse with
  | '\n' :: '\r' :: r => r.reverse
  | '\n' :: r | '\r' :: r => r.reverse
  | _ => cs

/-- `chomp("")`: 末尾の `\n`・`\r\n` をあるだけ取り除く（`\r` だけは残す）。`r` は逆順の文字の並び。 -/
def chompParaRev : List Char → List Char
  | '\n' :: '\r' :: r => chompParaRev r
  | '\n' :: r => chompParaRev r
  | r => r

/-- `chomp(t)`: t が `"\n"` なら引数のない `chomp`、`""` なら `chompParaRev`、ほかは t で終わっていれば取り除く。 -/
def charsChompArg (cs t : List Char) : List Char :=
  if t = ['\n'] then charsChomp cs
  else if t = [] then (chompParaRev cs.reverse).reverse
  else if t.isSuffixOf cs then cs.take (cs.length - t.length) else cs

/-- `chop`: 最後の文字を取り除く（`\r\n` で終わっていれば2文字とも）。 -/
def charsChop (cs : List Char) : List Char :=
  match cs.reverse with
  | '\n' :: '\r' :: r => r.reverse
  | _ :: r => r.reverse
  | [] => []

/-- `capitalize`: 先頭を大文字、残りを小文字にする。 -/
def charsCapitalize : List Char → List Char
  | [] => []
  | c :: cs => c.toUpper :: cs.map Char.toLower

/-- 大文字と小文字を入れ替える。 -/
def swapCaseChar (c : Char) : Char :=
  if c.isUpper then c.toLower else if c.isLower then c.toUpper else c

/-- 詰め物の文字列 `p` をくり返して `k` 文字にしたもの（`p` は空でない）。 -/
def padChars (p : List Char) (k : Nat) : List Char := ((List.replicate (k / p.length + 1) p).flatten).take k

/-- `ljust`・`rjust`・`center` の値。`which` は 0 なら左寄せ（右に詰める）、1 なら右寄せ、2 なら中央（左に半分の切り捨て）。 -/
def charsJust (which : Nat) (cs : List Char) (w : Int) (p : List Char) : List Char :=
  let k := w.toNat - cs.length
  if w ≤ cs.length then cs
  else if which = 0 then cs ++ padChars p k
  else if which = 1 then padChars p k ++ cs
  else padChars p (k / 2) ++ cs ++ padChars p (k - k / 2)

/-- 位置 i から始まる並び `cs` の中で、t が始まる最初の位置。 -/
def charsIndexFrom (t : List Char) : (cs : List Char) → (i : Nat) → Option Nat
  | [], i => if t.isEmpty then some i else none
  | c :: cs, i => if t.isPrefixOf (c :: cs) then some i else charsIndexFrom t cs (i + 1)

/-- `s.index(t, pos)`: 負の pos は末尾から数える。0 より前、または長さより後ろなら nil。 -/
def charsIndex (cs t : List Char) (pos : Int) : Option Nat :=
  let p : Int := if pos < 0 then pos + cs.length else pos
  if p < 0 ∨ cs.length < p then none else charsIndexFrom t (cs.drop p.toNat) p.toNat

/-- `s.rindex(t, pos)`: 負の pos は末尾から数え、0 より前なら nil。長さより後ろなら長さにする。
`min(pos, 長さ - t の長さ)` から先頭へ向かって、t が始まる最初の位置。 -/
def charsRindex (cs t : List Char) (pos : Int) : Option Nat :=
  let p : Int := if pos < 0 then pos + cs.length else pos
  if p < 0 ∨ cs.length < t.length then none
  else
    let start := min p.toNat (cs.length - t.length)
    ((List.range (start + 1)).reverse).find? (fun i => t.isPrefixOf (cs.drop i))

/-- 引数のない `squeeze`: 同じ文字が続くところを1文字にする。 -/
def charsSqueeze : List Char → List Char
  | a :: b :: cs => if a = b then charsSqueeze (b :: cs) else a :: charsSqueeze (b :: cs)
  | cs => cs

end SpinelSem
