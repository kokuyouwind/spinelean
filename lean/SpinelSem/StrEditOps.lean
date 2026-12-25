/-!
# 文字の集合・置き換え・数の読み取りの String のメソッドの部品

docs/decisions/2026-12-12-string-edits.md。CRuby 4.0.4 の string.c（`tr_setup_table`・`trnext`・`tr_trans`・`rb_str_count`・
`rb_str_delete_bang`・`rb_str_squeeze_bang`・`rb_str_sum`・`rb_str_lines`・`rb_str_partition`・`rb_str_sub_bang`・`str_gsub`・
`rb_str_scan`）と bignum.c（`rb_int_parse_cstr`）の振る舞いを、文字の並び（`List Char`）の上の関数に写した。
評価器（`Eval.lean` の `strSendMore`・`strAllocO`・`strOwnO`）が使う。意味論は ASCII の文字列だけを扱う。
-/

namespace SpinelSem

/-! ## 文字の集合（`count`・`delete`・`squeeze`・`tr`・`strip` の引数） -/

/-- `c-d` の範囲の文字（`c ≤ d`）。 -/
def charRange (c d : Char) : List Char :=
  (List.range (d.toNat - c.toNat + 1)).map (fun i => Char.ofNat (c.toNat + i))

/-- 集合の指定の文字の並びを、範囲 `c-d` を広げて読む（`trnext`）。`-` は前後に文字があるときだけ範囲の印で、先頭と末尾の `-` は文字。
`c > d` の範囲は ArgumentError のメッセージ（両端が ASCII のときだけ範囲を書く）。`\` を含むものは `trExpandB` が読む。 -/
def trExpand : List Char → Except String (List Char)
  | c :: '-' :: d :: r =>
    if c.toNat ≤ d.toNat then (trExpand r).map (charRange c d ++ ·)
    else .error (if c.toNat < 0x80 ∧ d.toNat < 0x80 then s!"invalid range \"{c}-{d}\" in string transliteration"
      else "invalid range in string transliteration")
  | c :: r => (trExpand r).map (c :: ·)
  | [] => .ok []

/-- 集合の指定1つ: 2文字以上で `^` で始まれば補集合（`(true, 文字)`）。 -/
def parseSel (t : List Char) : Except String (Bool × List Char) :=
  match t with
  | '^' :: r@(_ :: _) => (trExpand r).map (true, ·)
  | t => (trExpand t).map (false, ·)

/-- 集合の指定の並びを読む（どれかが誤りなら最初の誤り）。 -/
def parseSels : List (List Char) → Except String (List (Bool × List Char))
  | [] => .ok []
  | t :: ts => match parseSel t, parseSels ts with
    | .ok s, .ok ss => .ok (s :: ss)
    | .error e, _ => .error e
    | _, .error e => .error e

/-- `trExpand` に、`\` の書き方を足したもの（`trnext`）: 後ろに文字がある `\` は読み飛ばし、次の文字をその文字として読む（`\-` は `-`、
`\\` は `\`）。末尾の `\` は文字。範囲の終わりの文字は `\` でも読み飛ばさない（`a-\` は a から `\` まで）。 -/
def trExpandB : List Char → Except String (List Char)
  | '\\' :: c :: '-' :: d :: r => range c d (trExpandB r)
  | '\\' :: c :: r => (trExpandB r).map (c :: ·)
  | c :: '-' :: d :: r => range c d (trExpandB r)
  | c :: r => (trExpandB r).map (c :: ·)
  | [] => .ok []
where
  range (c d : Char) (rest : Except String (List Char)) : Except String (List Char) :=
    match trExpand [c, '-', d] with
    | .ok cs => rest.map (cs ++ ·)
    | .error m => .error m

/-- `parseSel` の `trExpandB` の版。 -/
def parseSelB (t : List Char) : Except String (Bool × List Char) :=
  match t with
  | '^' :: r@(_ :: _) => (trExpandB r).map (true, ·)
  | t => (trExpandB t).map (false, ·)

/-- 文字 `c` が、集合の指定のどれにも入っているか（指定を並べると共通部分）。 -/
def selsMem (ss : List (Bool × List Char)) (c : Char) : Bool :=
  ss.all (fun s => s.2.contains c != s.1)

/-- 同じ文字が続くところのうち、`p` を満たす文字のものを1文字にする（`squeeze(set)`）。 -/
def charsSqueezeIf (p : Char → Bool) : List Char → List Char
  | a :: b :: cs => if a = b ∧ p a then charsSqueezeIf p (b :: cs) else a :: charsSqueezeIf p (b :: cs)
  | cs => cs

/-! ## `tr`・`tr_s` -/

/-- `tr(src, repl)` で文字 `c` が何になるか（`none` は変えない）。`neg` は src が `^` で始まる補集合のとき。
補集合なら src にない文字をみな repl の最後の文字にする。そうでなければ src の中で c が最後に現れる位置の repl の文字
（repl が短ければ最後の文字をくり返す）。`repl` は空でない。 -/
def trMap (neg : Bool) (src repl : List Char) (c : Char) : Option Char :=
  let last := repl.getLastD c
  if neg then (if src.contains c then none else some last)
  else
    match ((List.range src.length).reverse).find? (fun i => src.getD i c == c) with
    | some i => some (repl.getD i last)
    | none => none

/-- `tr`: 各文字を `trMap` で写す。 -/
def charsTr (neg : Bool) (src repl : List Char) (cs : List Char) : List Char :=
  cs.map (fun c => (trMap neg src repl c).getD c)

/-- `tr_s` で文字 `c` が何になるか。CRuby 4.0.4 の `tr_trans` の squeeze の場合は、番号が 256 以上の文字を src の表（`hash`）で引き、
表がない（src に番号が 256 以上の文字がない）ときは補集合でも写さない（squeeze でない `tr` は補集合なら repl の最後の文字に写す）。
`"日本".tr_s("^l", "*")` は `"日本"`、`"日本".tr("^l", "*")` は `"**"`（docs/decisions/2026-12-17-utf8-args.md）。 -/
def trMapSqueeze (neg : Bool) (src repl : List Char) (c : Char) : Option Char :=
  if neg && 256 ≤ c.toNat && !src.any (256 ≤ ·.toNat) then none else trMap neg src repl c

/-- `tr_s` の本体。`prev` は直前に出した文字が写した文字ならその文字。写した文字が直前の写した文字と同じなら出さない。 -/
def charsTrSqueeze (neg : Bool) (src repl : List Char) : Option Char → List Char → List Char
  | _, [] => []
  | prev, c :: cs =>
    match trMapSqueeze neg src repl c with
    | some r => if prev = some r then charsTrSqueeze neg src repl prev cs else r :: charsTrSqueeze neg src repl (some r) cs
    | none => c :: charsTrSqueeze neg src repl none cs

/-! ## 文字列で探す `sub`・`gsub`・`scan`・`partition` -/

/-- 空でない t が重ならずに現れるところで cs を分けた部分の並び（`fuel` が cs の長さより大きいとき）。t が k 回現れれば k+1 個。 -/
def splitOnN (t : List Char) : Nat → List Char → List (List Char)
  | 0, cs => [cs]
  | _ + 1, [] => [[]]
  | n + 1, c :: cs =>
    if t.isPrefixOf (c :: cs) then [] :: splitOnN t n ((c :: cs).drop t.length)
    else match splitOnN t n cs with
      | p :: ps => (c :: p) :: ps
      | [] => [[c]]

/-- 空でない t が重ならずに現れるところで cs を分ける。 -/
def splitOn (t cs : List Char) : List (List Char) := splitOnN t (cs.length + 1) cs

/-- `gsub(t, r)`（t・r は文字列）: t を左から重ならずにみな r にする。t が空なら各文字の前後に r を入れる。 -/
def charsGsub (t r cs : List Char) : List Char :=
  if t = [] then r ++ cs.flatMap (· :: r) else r.intercalate (splitOn t cs)

/-- `scan(t)`（t は文字列）: t が重ならずに現れる回数だけ t を並べる。t が空なら長さ + 1 個の空の文字列。 -/
def charsScan (t cs : List Char) : List (List Char) :=
  if t = [] then List.replicate (cs.length + 1) [] else List.replicate ((splitOn t cs).length - 1) t

/-- `sub(t, r)`: 最初に t が始まる位置 `i`（`charsIndex cs t 0`）で、t を r にする。 -/
def charsSubAt (t r cs : List Char) (i : Nat) : List Char := cs.take i ++ r ++ cs.drop (i + t.length)

/-- `lines`（引数なし）: `\n` の後ろで分ける（`\n` は前の行に残す）。 -/
def charsLines : List Char → List (List Char)
  | [] => []
  | c :: cs =>
    if c = '\n' then ['\n'] :: charsLines cs
    else match charsLines cs with
      | p :: ps => (c :: p) :: ps
      | [] => [[c]]

/-- 正規表現で特別な意味を持つ文字（`match?` の引数の String は正規表現にされるので、これを含むものは意味論の対象外）。 -/
def isRegexMeta (c : Char) : Bool := "\\.*+?()[]{}|^$".toList.contains c

/-! ## `hex`・`oct`・`to_i(base)`（bignum.c の `rb_int_parse_cstr`。badcheck なし） -/

/-- 文字の、基数 `b` の数字としての値（`0-9`・`a-z`・`A-Z`）。 -/
def digitIn (b : Nat) (c : Char) : Option Nat :=
  let v := if c.isDigit then c.toNat - '0'.toNat
    else if c.isLower then c.toNat - 'a'.toNat + 10
    else if c.isUpper then c.toNat - 'A'.toNat + 10
    else 36
  if v < b then some v else none

/-- 数字の並びを読む（1文字目は数字であること）。数字の間には `_` を1つずつ置ける。`_` が続くか数字でない文字で止まる。 -/
def readBaseRest (b : Nat) (acc : Nat) : List Char → Nat
  | c :: r =>
    match digitIn b c with
    | some v => readBaseRest b (acc * b + v) r
    | none =>
      if c = '_' then
        match r with
        | d :: r' => match digitIn b d with
          | some v => readBaseRest b (acc * b + v) r'
          | none => acc
        | [] => acc
      else acc
  | [] => acc

/-- 1文字目が数字なら読み、そうでなければ 0。 -/
def readBase (b : Nat) : List Char → Nat
  | c :: r => match digitIn b c with
    | some v => readBaseRest b v r
    | none => 0
  | [] => 0

/-- 基数 b（2〜36）の接頭辞の文字（`0x`・`0b`・`0o`・`0d` の2文字目の小文字）。ほかの基数は接頭辞を持たない。 -/
def basePrefix (b : Nat) : Option Char :=
  if b = 16 then some 'x' else if b = 2 then some 'b' else if b = 8 then some 'o' else if b = 10 then some 'd' else none

/-- 接頭辞から決める基数（`0x`・`0b`・`0o`・`0d`。2文字を読み飛ばす）。`0` で始まるほかの2文字以上は 8、それ以外は `dflt`
（`oct` は 8、`to_i(0)` は 10）。 -/
def detectBase (dflt : Nat) : List Char → Nat × List Char
  | '0' :: d :: r =>
    let l := d.toLower
    if l = 'x' then (16, r) else if l = 'b' then (2, r) else if l = 'o' then (8, r) else if l = 'd' then (10, r)
    else (8, '0' :: d :: r)
  | r => (dflt, r)

/-- 基数を決めたあと、その基数の接頭辞（`0x` など）があれば読み飛ばす。 -/
def dropPrefix (b : Nat) : List Char → List Char
  | '0' :: d :: r => if basePrefix b = some d.toLower then r else '0' :: d :: r
  | r => r

/-- 先頭の空白・符号のあとを読む。`base` が 0 なら接頭辞で決めて既定は 10、-8 なら既定は 8（`oct`）、2〜36 ならその基数。
空白は `isSpace`（評価器の `isRubySpace` を渡す）。 -/
def parseInum (isSpace : Char → Bool) (base : Int) (cs : List Char) : Int :=
  let r := cs.dropWhile isSpace
  let (neg, r) : Bool × List Char := match r with
    | '-' :: r => (true, r)
    | '+' :: r => (false, r)
    | r => (false, r)
  let (b, r) := if base = 0 then detectBase 10 r else if base = -8 then detectBase 8 r
    else (base.toNat, dropPrefix base.toNat r)
  let n := readBase b r
  if neg then -(n : Int) else n

/-! ## 部分の取り出し -/

/-- `s[i, len]`・`slice(i, len)`・`byteslice(i, len)`: 負の i は末尾から数える。0 より前か長さより後ろ、または len が負なら nil
（`none`）。 -/
def charsSlice2 (cs : List Char) (i len : Int) : Option (List Char) :=
  let j : Int := if i < 0 then i + cs.length else i
  if j < 0 ∨ cs.length < j ∨ len < 0 then none else some ((cs.drop j.toNat).take len.toNat)

end SpinelSem
