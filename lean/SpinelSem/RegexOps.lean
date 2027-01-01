import SpinelSem.UnicodeCaseOps
import SpinelSem.UnicodeNormOps
import SpinelSem.UnicodeCtypeData

/-!
# 正規表現の読み取りと照合

docs/decisions/2026-12-13-regexp.md。Regexp のリテラルの中身（ASCII）を木（`ReNode`）に読み、文字の並びの上で
後戻りしながら照合する。CRuby の正規表現エンジン（Onigmo）の、ここで扱う書き方での振る舞い（左から順に試し、
`*`・`+`・`?`・`{n,m}` は長い方から、`*?` などは短い方から、`|` は左から）を写した。
扱う書き方: 文字、`.`、`[...]`（範囲・否定・`\d\w\s\h` とその否定）、`\d\D\w\W\s\S\h\H`、`^ $ \A \z \Z \b \B`、
`(...)`・`(?:...)`、`|`、`* + ? {n} {n,} {n,m} {,m}` とその `?` つき（短い方から）。オプションは `i`（ASCII の大文字・小文字を
同じに見る）と `m`（`.` が改行にも当たる）と `x`（読み取りで空白とコメントを飛ばす）。
後から足した書き方（名前つきの組・先読み・後読み・後方参照、中に書くオプション `(?imx-imx)`・`(?imx-imx:…)`）は
docs/decisions/2026-12-13-regexp-more.md・2026-12-13-regexp-lookaround.md・2026-12-14-regexp-inline-options.md。
ほかの書き方は読まない（`none`）。

照合は fuel つきで、fuel が切れたときと、`*` などの繰り返しの1回が空に当たったとき（Onigmo は空の繰り返しを特別に扱う）は
「決めない」（`MRes.stuck`、評価器は意味論の対象外にする）。評価器（`Eval.lean` の `reStrSend` ほか）が使う。
-/

namespace SpinelSem

/-- `[[:名前:]]`・`\p{名前}` の文字の種類。`propPunct` は `\p{Punct}`（ASCII の `$+<=>^`|~` に当たらない）。 -/
inductive ReCtype where
  | alnum | alpha | ascii | blank | cntrl | digit | graph | lower | print | punct | propPunct | space | upper | word | xdigit
  /-- `\p{L}` のように `\p{…}` だけで書ける種類（`UnicodeCtypeData.propRanges` の名前） -/
  | prop (name : String)
  deriving Repr, DecidableEq, Inhabited

/-- 文字クラスの項目。`digit b` などの `b` は肯定（`\d`）か否定（`\D`）か。 -/
inductive ReItem where
  | ch : Char → ReItem
  | range : Char → Char → ReItem
  | digit : Bool → ReItem
  | word : Bool → ReItem
  | space : Bool → ReItem
  | hex : Bool → ReItem
  /-- `[[:名前:]]`・`\p{名前}`（`ctype t false` は否定）。 -/
  | ctype : ReCtype → Bool → ReItem
  /-- 入れ子の文字クラスと `&&`: 何にも当たらないもの・どちらか・両方・否定。 -/
  | nothing : ReItem
  | or : ReItem → ReItem → ReItem
  | and : ReItem → ReItem → ReItem
  | not : ReItem → ReItem
  deriving Repr, DecidableEq, Inhabited

/-- 否定の項目（`\D`・`[:^alpha:]`・`[^…]` など）を、入れ子の中にでも含むか。 -/
def ReItem.hasNeg : ReItem → Bool
  | .ch _ | .range _ _ | .nothing => false
  | .digit b | .word b | .space b | .hex b | .ctype _ b => !b
  | .or a b | .and a b => a.hasNeg || b.hasNeg
  | .not _ => true

/-- 正規表現の木。`group (some g)` は g 番目の組（1から）、`group none` は `(?:...)`。
`rep a m mx g` は a の m 回以上 mx 回以下（`none` は上限なし）の繰り返しで、g なら長い方から試す。 -/
inductive ReNode where
  | ch : Char → ReNode
  | any : ReNode
  | cls : Bool → List ReItem → ReNode
  | bol : ReNode
  | eol : ReNode
  | bos : ReNode
  | eos : ReNode
  | eosNl : ReNode
  | wordB : Bool → ReNode
  | group : Option Nat → ReNode → ReNode
  | cat : List ReNode → ReNode
  | alt : List ReNode → ReNode
  | rep : ReNode → Nat → Option Nat → Bool → ReNode
  /-- 先読み `(?=…)`（`ahead false`）と否定の先読み `(?!…)`（`ahead true`）。 -/
  | ahead : Bool → ReNode → ReNode
  /-- 後読み `(?<=…)`・否定の後読み `(?<!…)` の1つの枝: 長さ `len` に決まる木が、いまの位置で終わるか。 -/
  | behind : Bool → Nat → ReNode → ReNode
  /-- 後方参照 `\1`〜`\9`・`\k<名前>`（g 番目の組と同じ文字の並び）。 -/
  | bref : Nat → ReNode
  /-- 中に書くオプション（`(?i-m:…)`・`(?i)`）: `i`・`m` を、`some` なら付けるか外すかに変えて a を照合する（`none` はそのまま）。
  `x` は読み取りだけで使うので、木には残さない。 -/
  | opt : Option Bool → Option Bool → ReNode → ReNode
  /-- `(?>…)`: 中が一度当たったら、後戻りで入り直さない。 -/
  | atomic : ReNode → ReNode
  /-- `\G`: 探し始めた位置（照合の前に `ReNode.setG` が入れる）。 -/
  | gpos : Nat → ReNode
  /-- `\K`: 当たったところの始まりを、いまの位置にする（組の並びの最後の、`\K` 用の場所に覚える）。 -/
  | keep : Nat → ReNode
  /-- `\k<名前>` で同じ名前の組がいくつもあるとき: 後ろの組から順に、当たっていて同じ文字の並びがあるもの。 -/
  | brefs : List Nat → ReNode
  /-- `(?(g)a|b)`: g 番目の組が当たっていれば a、そうでなければ b。 -/
  | cond : Nat → ReNode → ReNode → ReNode
  /-- 断る `(?(g)…)`（枝が3つ以上あるか、0 なら名前つきの組があるのに番号で書いた。ほかの誤りとの順を守るために、読み取りの途中だけ
  木に置く）。 -/
  | condBad : Nat → ReNode → ReNode
  /-- `\g<名前>`・`\g<番号>`（番号がなければ 0。読み取りの途中だけで、行き先の組の木に置き換える）。 -/
  | call : String → Nat → ReNode
  /-- `i` のとき、1文字ずつでは比べられない文字の並び（`ss` は `ß` にも当たる）。畳み込んだ並びどうしを比べる。 -/
  | run : List Char → ReNode
  /-- `i` のときの文字クラス: 否定か・項目・そのうち ASCII の内と外を組にしてよいもの・2文字以上の並びとして当たるもの・
  その並びを ASCII だけの文字列でも試すか（UTF-8 に決まっている正規表現）。 -/
  | clsF : Bool → List ReItem → List ReItem → List (List Char) → Bool → ReNode
  /-- `\X`: 書記素1つ。 -/
  | grapheme : ReNode
  /-- 中に組か `\K` のある肯定の後読み（中で当たった組が残る）。 -/
  | behindC : Nat → ReNode → ReNode
  deriving Repr, Inhabited

/-! ## 文字の種類（ASCII） -/

def reIsDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
def reIsWord (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || reIsDigit c || c == '_'
/-- `\s`: 空白・`\t \n \v \f \r`（Onigmo の Ruby の構文）。 -/
def reIsSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c.toNat == 11 || c.toNat == 12 || c == '\r'
def reIsHex (c : Char) : Bool := reIsDigit c || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

def reLower (c : Char) : Char := if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c
def reUpper (c : Char) : Char := if 'a' ≤ c && c ≤ 'z' then Char.ofNat (c.toNat - 32) else c

/-- 文字の番号 n が範囲の並びに入るか。 -/
def reInRanges (rs : List (Nat × Nat)) (n : Nat) : Bool := rs.any fun (lo, hi) => lo ≤ n && n ≤ hi

/-- 文字の種類 t に ASCII の文字 c が当たるか。 -/
def reCtypeAscii (t : ReCtype) (c : Char) : Bool :=
  let alpha := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')
  let graph := 32 < c.toNat && c.toNat < 127
  match t with
  | .alnum => alpha || reIsDigit c
  | .alpha => alpha
  | .ascii => true
  | .blank => c == ' ' || c == '\t'
  | .cntrl => c.toNat < 32 || c.toNat == 127
  | .digit => reIsDigit c
  | .graph => graph
  | .lower => 'a' ≤ c && c ≤ 'z'
  | .print => graph || c == ' '
  | .punct => graph && !alpha && !reIsDigit c
  | .propPunct => graph && !alpha && !reIsDigit c && !"$+<=>^`|~".toList.contains c
  | .space => reIsSpace c
  | .upper => 'A' ≤ c && c ≤ 'Z'
  | .word => reIsWord c
  | .xdigit => reIsHex c
  | .prop p => reInRanges ((UnicodeCtypeData.propRanges.lookup p).getD []) c.toNat

/-- 文字の種類 t に文字 c が当たるか（ASCII でない文字は `UnicodeCtypeData.lean` の表で決める）。 -/
def reCtypeHit (t : ReCtype) (c : Char) : Bool :=
  let n := c.toNat
  if n < 128 then reCtypeAscii t c
  else match t with
  | .alnum => reInRanges UnicodeCtypeData.alphaRanges n || reInRanges UnicodeCtypeData.digitRanges n
  | .alpha => reInRanges UnicodeCtypeData.alphaRanges n
  | .ascii | .xdigit => false
  | .blank => reInRanges UnicodeCtypeData.blankRanges n
  | .cntrl => reInRanges UnicodeCtypeData.cntrlRanges n
  | .digit => reInRanges UnicodeCtypeData.digitRanges n
  | .graph => reInRanges UnicodeCtypeData.graphRanges n
  | .lower => reInRanges UnicodeCtypeData.lowerRanges n
  | .print => reInRanges UnicodeCtypeData.graphRanges n || reInRanges UnicodeCtypeData.blankRanges n
  | .punct | .propPunct => reInRanges UnicodeCtypeData.punctRanges n
  | .space => reInRanges UnicodeCtypeData.spaceRanges n
  | .upper => reInRanges UnicodeCtypeData.upperRanges n
  | .word => reInRanges UnicodeCtypeData.wordRanges n
  | .prop p => reInRanges ((UnicodeCtypeData.propRanges.lookup p).getD []) n

/-- 項目 `it` に文字 `c` が当たるか（大文字・小文字を区別する）。 -/
def ReItem.hit (c : Char) : ReItem → Bool
  | .ch d => c == d
  | .range a b => a ≤ c && c ≤ b
  | .digit b => reIsDigit c == b
  | .word b => reIsWord c == b
  | .space b => reIsSpace c == b
  | .hex b => reIsHex c == b
  | .ctype t b => reCtypeHit t c == b
  | .nothing => false
  | .or a b => a.hit c || b.hit c
  | .and a b => a.hit c && b.hit c
  | .not a => !a.hit c

/-- 項目の並びを1つの項目にする。 -/
def ReItem.ofList (its : List ReItem) : ReItem := its.foldr .or .nothing

/-- 文字クラスに当たるか。`i` オプションなら、小文字・大文字に直したものも試す。 -/
def reClsHit (icase neg : Bool) (items : List ReItem) (c : Char) : Bool :=
  let h (d : Char) := items.any (·.hit d)
  let r := if icase then h c || h (reLower c) || h (reUpper c) else h c
  r != neg

/-- 1文字どうしが同じか。`i` なら、畳み込んで同じになるもの（ASCII の文字どうしは小文字に直して比べる）も。 -/
def reChEq (icase : Bool) (a b : Char) : Bool :=
  if icase then
    if a.toNat < 128 && b.toNat < 128 then reLower a == reLower b else ucFold a == ucFold b
  else a == b

/-! ## 読み取りの結果と例外の文 -/

/-- 読めない理由。`bad m` は CRuby（Onigmo）が文 m の RegexpError にする書き方、`unsupported` は意味論がまだ扱わない書き方。 -/
inductive ReErr where
  | unsupported : ReErr
  | bad (msg : String) : ReErr
  deriving Repr, DecidableEq, Inhabited

/-- 名前の入る例外の文（CRuby は名前が長いと切り詰める）。 -/
def reBadName (pre : String) (nm : List Char) (post : String) : ReErr :=
  let bytes := (String.ofList nm).utf8ByteSize
  if bytes ≤ 47 then .bad (pre ++ String.ofList nm ++ post)
  else if nm.all (·.toNat < 128) then .bad (pre ++ String.ofList (nm.take 47) ++ "..." ++ post)
  else .unsupported

def reBadGroup (nm : List Char) : ReErr := reBadName "invalid group name <" nm ">"
def reBadGroupChar (nm : List Char) : ReErr := reBadName "invalid char in group name <" nm ">"
def reBadUnmatched : ReErr := .bad "end pattern with unmatched parenthesis"
def reBadBackref : ReErr := .bad "invalid backref number/name"
def reBadOption : ReErr := .bad "undefined group option"

/-- 例外の文の中の正規表現（CRuby の `rb_reg_expr_str`）: `/` は `\/`、印字できない文字は `\xHH`。どちらかがあれば、ASCII でない文字も `\u` で書く。 -/
def reExprStr (src : List Char) : List Char :=
  let pr (c : Char) : Bool := 32 ≤ c.toNat && c.toNat < 127
  if src.all (fun c => 128 ≤ c.toNat || (c != '/' && pr c)) then src
  else go src
where
  go : List Char → List Char
    | [] => []
    | '\\' :: c :: r => '\\' :: c :: go r
    | c :: r =>
      (if 128 ≤ c.toNat then (ucEscape c).toList
      else if c == '/' then ['\\', '/']
      else if (32 ≤ c.toNat && c.toNat < 127) || reIsSpace c then [c]
      else '\\' :: 'x' :: (if c.toNat < 16 then ['0'] else []) ++ (hexUpper c.toNat).toList) ++ go r

/-! ## 下ごしらえ（CRuby の `unescape_nonascii`） -/

/-- 数字1つの値（`base` 進。数字でなければ none）。 -/
def reDigitVal (base : Nat) (c : Char) : Option Nat :=
  let n := if reIsDigit c then c.toNat - 48 else if 'a' ≤ c && c ≤ 'f' then c.toNat - 87 else if 'A' ≤ c && c ≤ 'F' then c.toNat - 55 else 99
  if n < base then some n else none

/-- `base` 進の数字を、多くても k 個読む。返すのは値・読んだ数・残り。 -/
def reNumber (base : Nat) : Nat → List Char → Nat → Nat → Nat × Nat × List Char
  | k + 1, c :: cs, v, n => match reDigitVal base c with
    | some d => reNumber base k cs (v * base + d) (n + 1)
    | none => (v, n, c :: cs)
  | _, cs, v, n => (v, n, cs)

/-- 10進の数字の並びの値と残り。 -/
def reDecimal (cs : List Char) : Nat × Nat × List Char := reNumber 10 cs.length cs 0 0

/-- `\x41` のように2桁の16進で書いた、ASCII の文字。 -/
def reHexEsc (n : Nat) : List Char :=
  let d (k : Nat) : Char := if k < 10 then Char.ofNat (48 + k) else Char.ofNat (55 + k)
  ['\\', 'x', d (n / 16), d (n % 16)]

/-- バイトを表すエスケープ1つ（`read_escaped_byte`）。`cs` は `\` の後ろから。`m`・`c` は `\M-`・`\C-` の中か。 -/
def reEscByte : Nat → Bool → Bool → List Char → Except ReErr (Nat × List Char)
  | 0, _, _, _ => .error .unsupported
  | fuel + 1, m, k, cs =>
    let fin (v : Nat) (r : List Char) : Except ReErr (Nat × List Char) :=
      if 255 < v then .error (.bad "invalid escape code")
      else
        let v := if k then v % 32 else v
        .ok (if m && v < 128 then v + 128 else v, r)
    match cs with
    | [] => .error (.bad "too short escape sequence")
    | '\\' :: r => fin 92 r
    | 'n' :: r => fin 10 r
    | 't' :: r => fin 9 r
    | 'r' :: r => fin 13 r
    | 'f' :: r => fin 12 r
    | 'v' :: r => fin 11 r
    | 'a' :: r => fin 7 r
    | 'e' :: r => fin 27 r
    | 'x' :: r => match reNumber 16 2 r 0 0 with
      | (_, 0, _) => .error (.bad "invalid hex escape")
      | (v, _, r) => fin v r
    | 'M' :: r =>
      if m then .error (.bad "duplicate meta escape")
      else match r with
        | '-' :: '\\' :: r => reEscByte fuel true k r
        | '-' :: c :: r => if c.toNat < 128 then
              (let v := if k then c.toNat % 32 else c.toNat; .ok (v + 128, r))
            else .error (.bad "too short meta escape")
        | _ => .error (.bad "too short meta escape")
    | c :: r =>
      if c == 'C' || c == 'c' then
        match (if c == 'c' then some r else match r with | '-' :: r => some r | _ => none) with
        | none => .error (.bad "too short control escape")
        | some r =>
          if k then .error (.bad "duplicate control escape")
          else match r with
            | '\\' :: r => reEscByte fuel m true r
            | d :: r => if d.toNat < 128 then .ok (d.toNat % 32 + (if m then 128 else 0), r) else .error (.bad "too short control escape")
            | [] => .error (.bad "too short control escape")
      else if (reDigitVal 8 c).isSome then
        match reNumber 8 3 (c :: r) 0 0 with
        | (v, _, r) => fin v r
      else .error (.bad "unexpected escape sequence")

/-- UTF-8 のバイトの並び（前から）: 1文字になったか（`some (some c)`）、まだ足りないか（`some none`）、正しくないか（none）。 -/
def reUtf8 (bs : List Nat) : Option (Option Nat) :=
  let cont (b : Nat) := 128 ≤ b && b < 192
  match bs with
  | [] => some none
  | b :: r =>
    if b < 128 then some (some b)
    else
      let need := if 0xC2 ≤ b && b < 0xE0 then 1 else if 0xE0 ≤ b && b < 0xF0 then 2 else if 0xF0 ≤ b && b < 0xF5 then 3 else 0
      if need == 0 || !r.all cont then none
      else
        let second := match r with
          | [] => true
          | c :: _ => !(b == 0xE0 && c < 0xA0) && !(b == 0xED && 0xA0 ≤ c) && !(b == 0xF0 && c < 0x90) && !(b == 0xF4 && 0x90 ≤ c)
        if !second then none
        else if r.length < need then some none
        else some (some (r.foldl (fun v c => v * 64 + (c - 128)) (if need == 1 then b - 0xC0 else if need == 2 then b - 0xE0 else b - 0xF0)))

/-- `\xe3\x81\x82` のように続けて書いたバイトを、1文字になるまで読む。`cs` は `\` から。 -/
def reEscChar : Nat → List Nat → List Char → Except ReErr (Nat × List Char)
  | 0, _, _ => .error .unsupported
  | fuel + 1, bs, cs =>
    match cs with
    | '\\' :: r => do
      let (b, r) ← reEscByte 6 false false r
      let bs := bs ++ [b]
      match reUtf8 bs with
      | none => .error (.bad "invalid multibyte escape")
      | some (some v) => .ok (v, r)
      | some none => reEscChar fuel bs r
    | _ => .error (.bad "too short escaped multibyte character")

/-- 番号で書いた文字（ASCII なら `\xHH` のまま残す。続きの文字の並びとまとめて扱わないため）。 -/
def reUniChar (v : Nat) : Except ReErr (List Char) :=
  if v.isValidChar then .ok (if v < 128 then reHexEsc v else [Char.ofNat v]) else .error (.bad "invalid Unicode range")

/-- `\u{61 62}` の `{` の後ろを読む。 -/
def reUniList : Nat → List Char → List Char → Except ReErr (List Char × List Char)
  | 0, _, _ => .error .unsupported
  | fuel + 1, cs, acc =>
    let cs := cs.dropWhile reIsSpace
    match reNumber 16 cs.length cs 0 0 with
    | (_, 0, _) => match cs with
      | '}' :: r => if acc.isEmpty then .error (.bad "invalid Unicode list") else .ok (acc, r)
      | _ => .error (.bad "invalid Unicode list")
    | (v, n, r) => if 6 < n then .error (.bad "invalid Unicode range") else do reUniList fuel r (acc ++ (← reUniChar v))

/-- 下ごしらえの途中の状態: `x` オプションがあるか・文字クラスの深さ・閉じていない括弧の数（`(?x:` で入れ子に読んでいるときだけ使う）。 -/
structure RePre where
  ext : Bool
  cls : Nat := 0
  parens : Nat := 0

/-- `(?` の後ろに `x` の付け外しがあるか。`some (true, b)` は `:` まで、`some (false, b)` は `)` までで、`x` を b に変える。 -/
def rePreFlags (ext : Bool) : Bool → Option Bool → List Char → Option (Bool × Bool)
  | inv, loc, c :: r =>
    if c == 'x' then rePreFlags ext inv (some !inv) r
    else if c == '-' then rePreFlags ext true loc r
    else if c == ':' || c == ')' then loc.bind (fun b => if b == ext then none else some (c == ':', b))
    else if "imadu".toList.contains c then rePreFlags ext inv loc r
    else none
  | _, _, [] => none

/-- `(?#…)` の `#` の後ろから `)` の後ろまで飛ばす（閉じていなければ `some none`）。2つ目は、ASCII でない文字があったか。 -/
def rePreComment : List Char → Bool → Option (Option (List Char) × Bool)
  | '\\' :: r, u => match r with
    | _ :: r => rePreComment r u
    | [] => none
  | ')' :: r, u => some (some r, u)
  | c :: r, u => rePreComment r (u || 128 ≤ c.toNat)
  | [], u => some (none, u)

/-- コメントの中に、ASCII でないバイトの書き方（`\M-a`・`\xE3`・`\343`）がありうるか。CRuby は作るときには読み飛ばし、ASCII でない
文字列と照合するときに ArgumentError にする。 -/
def reByteEsc : List Char → Bool
  | '\\' :: c :: r => "Mx23".toList.contains c || reByteEsc r
  | _ :: r => reByteEsc r
  | [] => false

/-- 正規表現の全体の、バイトや番号で書いた文字を文字に直し、コメントを消す（CRuby の `unescape_nonascii0`。ここで見つかる誤りは、
ほかの誤りより先に RegexpError になる）。`st` の先頭がいまの状態で、残りは `(?x:` の外側。返すのは直した並びと、UTF-8 の正規表現に
決まるか（ASCII でない文字か `\p` がある）。 -/
def rePre : Nat → List RePre → List Char → List Char → Bool → Except ReErr (List Char × Bool)
  | 0, _, _, _, _ => .error .unsupported
  | _, [], _, _, _ => .error .unsupported
  | fuel + 1, st :: sts, cs, acc, u =>
    match cs with
    | [] => .ok (acc.reverse, u)
    | '\\' :: r =>
      match r with
      | [] => .error (.bad "too short escape sequence")
      | 'u' :: '{' :: r => do
        let (e, r) ← reUniList (r.length + 1) r []
        rePre fuel (st :: sts) r (e.reverse ++ acc) (u || e.any (fun c => 128 ≤ c.toNat))
      | 'u' :: r =>
        if r.isEmpty then .error (.bad "too short escape sequence")
        else match reNumber 16 4 r 0 0 with
        | (v, 4, r) => do
          let e ← reUniChar v
          rePre fuel (st :: sts) r (e.reverse ++ acc) (u || e.any (fun c => 128 ≤ c.toNat))
        | _ => .error (.bad "invalid Unicode escape")
      | c :: r =>
        if c == 'x' || c == 'c' || c == 'C' || c == 'M' || c == '0' || ('1' ≤ c && c ≤ '7' && 127 < (reNumber 8 3 (c :: r) 0 0).1) then do
          let (v, r) ← reEscChar 5 [] ('\\' :: c :: r)
          if v < 128 then rePre fuel (st :: sts) r ((reHexEsc v).reverse ++ acc) u
          else rePre fuel (st :: sts) r (Char.ofNat v :: acc) true
        else rePre fuel (st :: sts) r (c :: '\\' :: acc) (u || 128 ≤ c.toNat || c == 'p' || c == 'P')
    | c :: r =>
      let inner := !sts.isEmpty
      if c == '#' && st.ext && st.cls == 0 then
        let skipped := r.takeWhile (· != '\n')
        if reByteEsc skipped then .error .unsupported
        else rePre fuel (st :: sts) (r.drop (skipped.length + 1)) acc (u || skipped.any (fun c => 128 ≤ c.toNat))
      else if c == '[' then rePre fuel ({ st with cls := st.cls + 1 } :: sts) r (c :: acc) u
      else if c == ']' then rePre fuel ({ st with cls := st.cls - 1 } :: sts) r (c :: acc) u
      else if c == ')' && st.cls == 0 && inner then
        if st.parens ≤ 1 then rePre fuel sts r (c :: acc) u
        else rePre fuel ({ st with parens := st.parens - 1 } :: sts) r (c :: acc) u
      else if c == '(' && st.cls == 0 then
        match r with
        | '?' :: '#' :: r2 =>
          match rePreComment r2 false with
          | none => .error (.bad "invalid multibyte character")
          | some (none, v) => rePre fuel (st :: sts) r (c :: acc) (u || v)
          | some (some r3, v) => if reByteEsc (r2.take (r2.length - r3.length)) then .error .unsupported else rePre fuel (st :: sts) r3 acc (u || v)
        | '?' :: d :: r2 =>
          let st := { st with parens := st.parens + 1 }
          match rePreFlags st.ext false none (d :: r2) with
          | none => rePre fuel (st :: sts) r (c :: acc) u
          | some (true, b) => rePre fuel ({ ext := b, parens := 1 } :: st :: sts) r (c :: acc) u
          | some (false, b) => rePre fuel ({ st with ext := b } :: sts) r (c :: acc) u
        | _ => rePre fuel ({ st with parens := st.parens + 1 } :: sts) r (c :: acc) u
      else rePre fuel (st :: sts) r (c :: acc) (u || 128 ≤ c.toNat)

/-! ## 大文字・小文字の畳み込み -/

/-- c と同じものに畳み込まれる文字（c を含む）。 -/
def reSiblings (c : Char) : List Char :=
  let f := ucFold c
  let cand : List Nat := match f with
    | [d] =>
      let inv (rs : List (Nat × Nat × Nat × Int)) : List Nat := rs.filterMap (fun (lo, hi, st, dl) =>
        let x := (d.toNat : Int) - dl
        if (lo : Int) ≤ x ∧ x ≤ hi ∧ (x.toNat - lo) % st = 0 then some x.toNat else none)
      d.toNat :: inv UnicodeData.foldRuns ++ inv UnicodeData.lowerRuns
    | _ => (UnicodeData.foldMulti.filter (fun (_, m) => ucChars m == f)).map (·.1)
  (c :: (cand.map Char.ofNat).filter (fun x => x != c && ucFold x == f)).eraseDups

/-- 2文字以上に畳み込まれる文字の、畳み込んだ並び。 -/
def reFoldSeqs : List (List Char) := UnicodeData.foldMulti.map (fun (_, m) => ucChars m)

/-- `i` で照合するときに、1文字ずつでは比べられない並びか（`ß` と `ss` など）。 -/
def reFoldsMulti (cs : List Char) : Bool :=
  let f := cs.flatMap ucFold
  f.length != cs.length || ((f.length != 1) && reFoldSeqs.any (fun q => (List.range f.length).any (fun i => q.isPrefixOf (f.drop i))))

/-- 2文字以上に畳み込まれる文字の畳み込みが、となりの文字と合わせて別の並びも作るか。`/ſß/i` は `ſ` と `ß` の頭の `s` で `ss` にもなるが、
Onigmo は `ß` を分けないので、`"ßs"` に当たるかが `/sss/i` と違う。 -/
def reFoldsAcross (cs : List Char) : Bool :=
  let fs := cs.map ucFold
  let f := fs.flatten
  (List.range fs.length).any (fun k =>
    let b := ((fs.take k).map List.length).sum
    let l := (fs[k]?.getD []).length
    1 < l && reFoldSeqs.any (fun q => (List.range f.length).any (fun i =>
      q.isPrefixOf (f.drop i) && i < b + l && b < i + q.length && !(b ≤ i && i + q.length ≤ b + l))))

/-- 畳み込んだ並び f に、文字の並び s の頭から1文字ずつ畳み込んで合わせる。ちょうど合った終わりの位置。 -/
def reFoldRun (f : List Char) : List Char → Nat → Option Nat
  | s, i => match f with
    | [] => some i
    | _ => match s with
      | [] => none
      | c :: s =>
        let g := ucFold c
        if g.isPrefixOf f then reFoldRun (f.drop g.length) s (i + 1) else none

/-! ## 文字クラスの読み取り -/

/-- 読み取りのときのオプション。`named` は名前つきの組があるか（名前のない `(...)` を組にしない）、`uni` は `(?u)` の中か、
`fixed` は UTF-8 の正規表現に決まっているか。 -/
structure ReEnv where
  named : Bool
  ext : Bool
  ic : Bool
  ml : Bool
  uni : Bool := false
  fixed : Bool := false
  /-- 名前つきの組がある正規表現を読み直すときの、読み直す前の組の名前の並び -/
  first : List String := []

/-- `\` の後ろの1文字が表す種類（`\d` など）。 -/
def reClassEsc (uni : Bool) (c : Char) : Option ReItem :=
  let pick (a : Bool → ReItem) (t : ReCtype) (b : Bool) : Option ReItem := some (if uni then .ctype t b else a b)
  match c with
  | 'd' => pick .digit .digit true | 'D' => pick .digit .digit false
  | 'w' => pick .word .word true | 'W' => pick .word .word false
  | 's' => pick .space .space true | 'S' => pick .space .space false
  | 'h' => some (.hex true) | 'H' => some (.hex false)
  | _ => none

/-- `\` の後ろの1文字が表す文字（`\n` などと、その文字そのもの）。 -/
def reCharEsc (c : Char) : Char :=
  if c == 'n' then '\n' else if c == 't' then '\t' else if c == 'r' then '\r'
  else if c == 'f' then Char.ofNat 12 else if c == 'v' then Char.ofNat 11 else if c == 'b' then Char.ofNat 8
  else if c == 'e' then Char.ofNat 27 else if c == 'a' then Char.ofNat 7 else c

/-- 文字の種類の名前（`[[:名前:]]`）。 -/
def reCtypeNames : List (String × ReCtype) :=
  [("alnum", .alnum), ("alpha", .alpha), ("ascii", .ascii), ("blank", .blank), ("cntrl", .cntrl), ("digit", .digit), ("graph", .graph),
   ("lower", .lower), ("print", .print), ("punct", .punct), ("space", .space), ("upper", .upper), ("word", .word), ("xdigit", .xdigit)]

/-- `\p{名前}` だけで使う、上の種類の別の名前。 -/
def rePropAlias : List (String × ReCtype) :=
  [("punct", .propPunct), ("xposixpunct", .punct), ("alphabetic", .alpha), ("lowercase", .lower), ("uppercase", .upper),
   ("whitespace", .space), ("wspace", .space)]

/-- `\p{…}` の名前の種類（大文字・小文字と空白・`-`・`_` は区別しない）。 -/
def rePropKind (nm : List Char) : Except ReErr ReCtype :=
  let bad := reBadName "invalid character property name {" nm "}"
  let key := String.ofList ((nm.filter (fun c => c != ' ' && c != '-' && c != '_')).map reLower)
  if nm.any (fun c => 128 ≤ c.toNat) then .error bad
  else match rePropAlias.lookup key with
  | some t => .ok t
  | none => match reCtypeNames.lookup key with
    | some t => .ok t
    | none =>
      if (UnicodeCtypeData.propRanges.lookup key).isSome then .ok (.prop key)
      else if UnicodeCtypeData.propOther.contains key then .error .unsupported
      else .error bad

/-- `\p{`・`\P{` の後ろを `}` まで読む。返すのは種類と、肯定か。 -/
def reProp (pos : Bool) (cs : List Char) : Except ReErr (ReCtype × Bool × List Char) :=
  let (pos, cs) := match cs with
    | '^' :: r => (!pos, r)
    | cs => (pos, cs)
  let nm := cs.takeWhile (fun c => !"}(){|".toList.contains c)
  match cs.drop nm.length with
  | '}' :: r => (rePropKind nm).map (·, pos, r)
  -- 閉じていなければ、途中で終わった所の前までを名前として断る
  | [] => .error (reBadName "invalid character property name {" nm.dropLast "}")
  | _ => .error (reBadName "invalid character property name {" nm "}")

/-- `[:` の後ろに、`]` より前に `:]` があるか（なければ `[` は入れ子の文字クラス）。 -/
def rePosixAhead : List Char → Bool
  | '\\' :: r => match r with
    | _ :: r => rePosixAhead r
    | [] => false
  | ':' :: ']' :: _ => true
  | ']' :: _ => false
  | _ :: r => rePosixAhead r
  | [] => false

/-- `[[:alpha:]]`・`[[:^alpha:]]` の `[:` の後ろを `:]` まで読む。種類の書き方でなければ none（`[` はただの文字）。 -/
def rePosix (cs : List Char) : Except ReErr (Option (ReItem × List Char)) :=
  let bad : ReErr := .bad "invalid POSIX bracket type"
  let (pos, cs) := match cs with
    | '^' :: r => (false, r)
    | cs => (true, cs)
  -- CRuby は、後ろに 7 文字ないと種類の名前を探さない
  let known := if cs.length < 7 then none else reCtypeNames.find? (fun (n, _) => n.toList.isPrefixOf cs)
  match known with
  | some (n, t) => match cs.drop n.length with
    | ':' :: ']' :: r => .ok (some (.ctype t pos, r))
    | _ => .error bad
  | none =>
    let w := cs.takeWhile (fun c => c != ':' && c != ']')
    if 20 < w.length then .ok none
    else match cs.drop w.length with
      | ':' :: ']' :: _ => .error bad
      | _ => .ok none

/-- 文字クラスの中の1つの記号。 -/
inductive ReClsTok where
  | close | dash | open_ | both | eot
  | ch (c : Char)
  | item (it : ReItem)
  deriving Repr

/-- 文字クラスの中の記号を1つ読む（`fetch_token_in_cc`）。 -/
def reClsTok (uni : Bool) : List Char → Except ReErr (ReClsTok × List Char)
  | [] => .ok (.eot, [])
  | ']' :: r => .ok (.close, r)
  | '-' :: r => .ok (.dash, r)
  | '&' :: '&' :: r => .ok (.both, r)
  | '[' :: ':' :: r =>
    if rePosixAhead r then do
      match ← rePosix r with
      | some (it, r) => .ok (.item it, r)
      | none => .ok (.ch '[', ':' :: r)
    else .ok (.open_, ':' :: r)
  | '[' :: r => .ok (.open_, r)
  | '\\' :: 'p' :: '{' :: r => do let (t, b, r) ← reProp true r; .ok (.item (.ctype t b), r)
  | '\\' :: 'P' :: '{' :: r => do let (t, b, r) ← reProp false r; .ok (.item (.ctype t b), r)
  | '\\' :: c :: r =>
    match reClassEsc uni c with
    | some it => .ok (.item it, r)
    | none =>
      if c == 'x' then (match reNumber 16 2 r 0 0 with | (v, _, r) => .ok (.ch (Char.ofNat v), r))
      else if '1' ≤ c && c ≤ '7' then (match reNumber 8 3 (c :: r) 0 0 with | (v, _, r) => .ok (.ch (Char.ofNat v), r))
      else .ok (.ch (reCharEsc c), r)
  | ['\\'] => .error (.bad "end pattern at escape")
  | c :: r => .ok (.ch c, r)

/-- 文字クラスの途中の状態。 -/
inductive ReClsSt where
  | start | value | range | complete
  deriving DecidableEq

mutual
/-- 文字クラス `[...]` の `[` の後ろを `]` まで読む（`parse_char_class`）。返すのは否定か・項目・残り。 -/
def reClass (uni : Bool) : Nat → List Char → Except ReErr (Bool × List ReItem × List Char)
  | 0, _ => .error .unsupported
  | fuel + 1, cs =>
    let (neg, cs) := match cs with
      | '^' :: r => (true, r)
      | cs => (false, cs)
    match cs with
    | ']' :: r =>
      -- `[]a]`: 後ろにまだ `]` があれば、最初の `]` はただの文字
      if r.contains ']' then do let (its, r) ← reClassGo uni fuel r .value (some ']') [] none; .ok (neg, its, r)
      else .error (.bad "empty char-class")
    | _ => do let (its, r) ← reClassGo uni fuel cs .start none [] none; .ok (neg, its, r)

/-- 文字クラスの中身。`pend` は、範囲の始まりになるかもしれない、まだ入れていない文字（種類の後ろなら none）。`left` は `&&` の左。 -/
def reClassGo (uni : Bool) : Nat → List Char → ReClsSt → Option Char → List ReItem → Option ReItem → Except ReErr (List ReItem × List Char)
  | 0, _, _, _, _, _ => .error .unsupported
  | fuel + 1, cs, st, pend, acc, left => do
    let flush := match st, pend with
      | .value, some c => ReItem.ch c :: acc
      | _, _ => acc
    let val (c : Char) (r : List Char) : Except ReErr (List ReItem × List Char) :=
      match st with
      | .range =>
        let a := pend.getD c
        if a ≤ c then reClassGo uni fuel r .complete (some c) (.range a c :: acc) left else .error (.bad "empty range in char class")
      | _ => reClassGo uni fuel r .value (some c) flush left
    let (t, r) ← reClsTok uni cs
    match t with
    | .eot => .error (.bad "premature end of char-class")
    | .close => match left with
      | none => .ok (flush.reverse, r)
      | some l => .ok ([.and l (.ofList flush.reverse)], r)
    | .both =>
      let now := ReItem.ofList flush.reverse
      reClassGo uni fuel r .start none [] (some (match left with | none => now | some l => .and l now))
    | .ch c => val c r
    | .item it =>
      if st = .range then .error (.bad "char-class value at end of range")
      else reClassGo uni fuel r .value none (it :: flush) left
    | .dash => match st with
      | .start => val '-' r
      | .range => val '-' r
      | .complete =>
        -- `[a-c-e]` の2つ目の `-` は、ただの文字
        val '-' r
      | .value =>
        match r with
        | ']' :: _ | '&' :: '&' :: _ => val '-' r
        | _ =>
          if pend.isNone then .error (.bad "unmatched range specifier in char-class")
          else reClassGo uni fuel r .range pend acc left
    | .open_ => do
      let (neg, its, r) ← reClass uni fuel r
      -- `[a[^\D]]`・`[a[^[\D]]]`・`[[^\S[^a]]]` のような二重の否定は、CRuby の答えが集合の計算と合わないことがある
      -- （Onigmo の誤りと見られる）ので読まない
      if neg && its.any ReItem.hasNeg then .error .unsupported
      else reClassGo uni fuel r st pend ((if neg then .not (.ofList its) else .ofList its) :: acc) left
end

/-- 項目のうち、ASCII の文字と ASCII でない文字を大文字・小文字の組にしてよいもの（`\w`・`[:word:]`・`[:ascii:]` を除く。
`asc_cc`）。 -/
def ReItem.crossing : ReItem → ReItem
  | .word _ | .ctype .word _ | .ctype .ascii _ => .nothing
  | .or a b => .or a.crossing b.crossing
  | .and a b => .and a.crossing b.crossing
  | .not a => .not a.crossing
  | it => it

/-- 文字と範囲だけでできた項目が、ちょうど1文字だけか。 -/
def ReItem.single : ReItem → Option (Option Char)
  | .ch c => some (some c)
  | .range a b => if a = b then some (some a) else none
  | .nothing => some none
  | .or a b => match a.single, b.single with
    | some none, r | r, some none => r
    | some (some x), some (some y) => if x = y then some (some x) else none
    | _, _ => none
  | _ => none

/-- 文字と範囲だけでできた項目か。 -/
def ReItem.plain : ReItem → Bool
  | .ch _ | .range _ _ | .nothing => true
  | .or a b => a.plain && b.plain
  | _ => false

/-- 当たるのが ASCII の文字だけとわかる項目か。 -/
def ReItem.asciiOnly : ReItem → Bool
  | .ch c | .range _ c => c.toNat < 128
  | .nothing | .digit true | .word true | .space true | .hex true => true
  | .or a b => a.asciiOnly && b.asciiOnly
  | .and a b => a.asciiOnly || b.asciiOnly
  | _ => false

/-- 2つ以上の文字に当たるとわかる項目か。 -/
def ReItem.several : ReItem → Bool
  | .digit _ | .word _ | .space _ | .hex _ => true
  | .ctype (.prop p) true => match (UnicodeCtypeData.propRanges.lookup p).getD [] with
    | [] => false
    | [(lo, hi)] => lo < hi
    | _ => true
  | .ctype _ _ => true
  | .or a b => a.several || b.several
  | _ => false

/-- いろいろな種類の、ASCII でない文字。 -/
def reSampleChars : List Char := "éèÉÈßαβжШあいアイ漢字한글٣٤".toList ++ [0x85, 0xa0, 0x3000, 0x1f600, 0x1f601].map Char.ofNat

/-- 2文字以上に畳み込まれる文字のうち項目に当たるものの、畳み込んだ並び（短いものから）。 -/
def reClsSeqs (items : List ReItem) : List (List Char) :=
  let qs := ((UnicodeData.foldMulti.filter (fun (n, _) => items.any (·.hit (Char.ofNat n)))).map (fun (_, m) => ucChars m)).eraseDups
  qs.filter (·.length ≤ 2) ++ qs.filter (2 < ·.length)

/-- `i` のときの文字クラス。`[s]` のようにちょうど1文字のものは、その文字を返す。 -/
def reClassFold (e : ReEnv) (neg : Bool) (items : List ReItem) : Except ReErr (Char ⊕ ReNode) :=
  let all := ReItem.ofList items
  let node : ReNode := .clsF neg items (items.map ReItem.crossing) (if neg then [] else reClsSeqs items) e.fixed
  if neg then .ok (.inr node)
  else match all.single with
  | some (some c) => .ok (.inl c)
  | some none => .ok (.inr node)
  | none =>
    if all.plain || all.several || 2 ≤ (reSampleChars.filter all.hit).length then .ok (.inr node)
    else
      -- `&&` などで1文字だけになる文字クラスも、CRuby はただの文字に直す。ASCII でない文字が入りうるなら、1文字かを決めない
      match (List.range 128).filter (fun n => all.hit (Char.ofNat n)), all.asciiOnly with
      | [n], true => .ok (.inl (Char.ofNat n))
      | [], false | [_], false => .error .unsupported
      | _, _ => .ok (.inr node)

/-! ## 名前と繰り返しの記号 -/

/-- 名前の閉じる記号まで、誤りの範囲を数える（`fetch_name` の `teardown`）。`n` は読んだ文字の数で、返すのは名前の長さ（none は最後まで）。 -/
def reNameTear (close : Char) : List Char → Nat → Option Nat
  | c :: r, n => if c == close || c == ')' then (if r.isEmpty then none else some n) else reNameTear close r (n + 1)
  | [], _ => none

/-- `fetch_name` の繰り返しの部分。`k` は 0 が名前、1 が数、2 が `-` だけ。返すのは名前の長さ・`k`・閉じた後ろ。 -/
def reNameGo (close : Char) (whole : List Char) : List Char → Nat → Nat → Except ReErr (Nat × Nat × List Char)
  | [], _, _ => .error (reBadGroup whole)
  | c :: r, n, k =>
    let cut (o : Option Nat) := (o.map whole.take).getD whole
    if c == close || c == ')' then
      if k == 2 then .error (reBadGroup (cut (reNameTear close r (n + 1))))
      else if c == close then .ok (n, k, r)
      else .error (reBadGroup whole)
    else if k == 0 then reNameGo close whole r (n + 1) k
    else if reIsDigit c then reNameGo close whole r (n + 1) 1
    else .error ((if reCtypeHit .word c then reBadGroup else reBadGroupChar) (cut (reNameTear close r (n + 1))))

/-- 名前か番号（番号なら `some`）。 -/
def reNameNum (nm : List Char) (k : Nat) : Except ReErr (Option Int) :=
  if k == 0 then .ok none
  else
    let (neg, ds) := match nm with
      | '-' :: r => (true, r)
      | r => (false, r)
    let v := (reDecimal ds).1
    if 2 ^ 31 ≤ v then .error (.bad "too big number")
    else if v == 0 then .error (reBadGroup nm)
    else .ok (some (if neg then -(v : Int) else v))

/-- 組の名前を、閉じる記号 `close` まで読む（`fetch_name`）。`ref` なら番号（`\g<1>` など）も書ける。 -/
def reFetchName (close : Char) (ref : Bool) (cs : List Char) : Except ReErr (List Char × Option Int × List Char) :=
  match cs with
  | [] => .error (.bad "group name is empty")
  | c :: r =>
    if c == close then .error (.bad "group name is empty")
    else
      let num := reIsDigit c || c == '-'
      if num && !ref then .error (reBadGroup (((reNameTear close r 1).map cs.take).getD cs))
      else do
        let (n, k, r) ← reNameGo close cs r 1 (if reIsDigit c then 1 else if c == '-' then 2 else 0)
        let nm := cs.take n
        .ok (nm, ← reNameNum nm k, r)

/-- `\k<…>` の名前か番号（`fetch_name_with_level`）。`k<a+1>` のような深さつきは読まない。 -/
def reFetchRef (close : Char) (cs : List Char) : Except ReErr (List Char × Option Int × List Char) :=
  match cs with
  | [] => .error (.bad "group name is empty")
  | c :: r =>
    if c == close then .error (.bad "group name is empty")
    else go cs r 1 (if reIsDigit c then 1 else if c == '-' then 2 else 0) false c
where
  /-- `bad` は、数の後ろに数字でない文字があったか。`last` は最後に読んだ文字。 -/
  go (whole : List Char) : List Char → Nat → Nat → Bool → Char → Except ReErr (List Char × Option Int × List Char)
    | [], n, _, bad, last =>
      if bad then .error (reBadGroup (whole.take (n - 1)))
      else if last == '+' || last == '-' then .error (reBadGroupChar (whole.take (n - 1 + (if n == 1 then 1 else 0))))
      else .error (reBadGroup whole)
    | c :: r, n, k, bad, _ =>
      if c == close || c == ')' || c == '+' || c == '-' then
        if bad || k == 2 then .error (reBadGroup (whole.take n))
        else if c == close then do
          let nm := whole.take n
          match reNameNum nm k with
          | .ok v => .ok (nm, v, r)
          | .error (.bad m) => .error (if m == "too big number" then .bad m else reBadGroup whole)
          | .error x => .error x
        else if c == ')' then .error (reBadGroup whole)
        else match r with
          | [] => .error (reBadGroupChar (whole.take n))
          | d :: _ =>
            if !reIsDigit d then .error (reBadGroup whole)
            else match reDecimal r with
              | (v, _, r) => if 2 ^ 31 ≤ v then .error (.bad "too big number")
                else if r.head? == some close then .error .unsupported else .error (reBadGroup whole)
      else if k == 0 then go whole r (n + 1) k bad c
      else if reIsDigit c then go whole r (n + 1) 1 bad c
      else go whole r (n + 1) 0 true c

/-- 繰り返しの記号1つ: 下限・上限・長い方からか・`(?>…)` と同じか。 -/
structure ReQuant where
  lo : Nat
  hi : Option Nat
  greedy : Bool := true
  possessive : Bool := false

/-- 繰り返しの記号を読む（なければ none）。回数として読めない `{` は、ただの文字。`{n}` の後ろの `?` と、`{n,m}` の後ろの `+` は、
別の繰り返し。 -/
def reQuantTok (cs : List Char) : Except ReErr (Option (ReQuant × List Char)) :=
  let suffix (lo : Nat) (hi : Option Nat) (r : List Char) : Except ReErr (Option (ReQuant × List Char)) :=
    match r with
    | '?' :: r => .ok (some ({ lo, hi, greedy := false }, r))
    | '+' :: r => .ok (some ({ lo, hi, possessive := true }, r))
    | r => .ok (some ({ lo, hi }, r))
  match cs with
  | '*' :: r => suffix 0 none r
  | '+' :: r => suffix 1 none r
  | '?' :: r => suffix 0 (some 1) r
  | '{' :: r =>
    let big : Except ReErr (Option (ReQuant × List Char)) := .error (.bad "too big number for repeat range")
    let (lo, nl, r) := reDecimal r
    if 100000 < lo then big
    else match r with
      | '}' :: r => if nl == 0 then .ok none else .ok (some ({ lo, hi := some lo }, r))
      | ',' :: r =>
        let (hi, nh, r) := reDecimal r
        if 100000 < hi then big
        else if nl == 0 && nh == 0 then .ok none
        else match r with
          | '}' :: r =>
            if nh != 0 && hi < lo then .error (.bad "upper is smaller than lower in repeat range")
            else
              let hi := if nh == 0 then none else some hi
              (match r with
              | '?' :: r => .ok (some ({ lo, hi, greedy := false }, r))
              | _ => .ok (some ({ lo, hi }, r)))
          | _ => .ok none
      | _ => .ok none
  | _ => .ok none

/-- 組にしない括弧と、1つだけの並びを外す。 -/
def ReNode.peel : ReNode → ReNode
  | .group none a => a.peel
  | .cat [a] => a.peel
  | a => a

/-- `?`・`*`・`+`・`??`・`*?`・`+?` の番号（ほかの繰り返しは none）。 -/
def rePopular (lo : Nat) (hi : Option Nat) (greedy : Bool) : Option Nat :=
  (match lo, hi with
  | 0, some 1 => some 0
  | 0, none => some 1
  | 1, none => some 2
  | _, _ => none).map (· + if greedy then 0 else 3)

/-- 繰り返し q を a に付ける。繰り返しの繰り返しは、Onigmo と同じ表（`ReduceTypeTable`）で1つにまとめる。 -/
def reApplyQuant (q : ReQuant) (a : ReNode) : ReNode :=
  if q.lo == 1 && q.hi == some 1 then a
  else
    let plain : ReNode := .rep a q.lo q.hi q.greedy
    let n : ReNode := match a.peel with
      | .rep b lo hi g =>
        let t : ReNode := .rep b lo hi g
        match rePopular lo hi g, rePopular q.lo q.hi q.greedy with
        | some i, some o =>
          let all : ReNode := .rep b 0 none true
          let allLazy : ReNode := .rep b 0 none false
          let optLazy : ReNode := .rep b 0 (some 1) false
          let plusOpt : ReNode := .rep (.rep b 1 none true) 0 (some 1) false
          let asis : ReNode := .rep t q.lo q.hi q.greedy
          let row : List ReNode := match i with
            | 0 => [t, all, all, optLazy, allLazy, asis]
            | 1 => [t, t, t, plusOpt, plusOpt, t]
            | 2 => [all, all, t, asis, plusOpt, t]
            | 3 => [t, allLazy, allLazy, t, allLazy, allLazy]
            | 4 => [t, t, t, t, t, t]
            | _ => [asis, asis, asis, allLazy, allLazy, t]
          row.getD o plain
        | some i, none =>
          -- `(?:a*){n,m}` は `(?:a*){n,n}` と同じ
          if (i == 1 || i == 2) && q.greedy && q.hi.any (1 < ·) then
            .rep t q.lo (some (if q.lo == 0 then 1 else q.lo)) q.greedy
          else .rep t q.lo q.hi q.greedy
        | _, _ => .rep t q.lo q.hi q.greedy
      | _ => plain
    if q.possessive then .atomic n else n

/-! ## 木の全体の読み取り -/

/-- 読み取りで外へ持ち出すもの: 開いた組の名前（名前のない組は `""`）と、番号の後方参照があったか。 -/
structure ReSt where
  ns : List String := []
  num : Bool := false

/-- 組の名前の番号（1から）。名前つきの組がない正規表現や、ない名前は none。 -/
def reNameIdx (names : List String) (nm : String) : Option Nat :=
  (names.idxOf? nm).map (· + 1)

/-- 同じ名前の組の番号の全部。 -/
def reNameAll (names : List String) (nm : String) : List Nat :=
  (names.zipIdx.filter (·.1 == nm)).map (·.2 + 1)

/-- 読み飛ばすもの: `(?#…)`（中の `\` は次の1文字も飛ばす）と、`x` オプション（`ext`）の空白と、`#` から行の終わりまで。
`mode` は 0 が外、1 が `#` の中、2 が `(?#` の中。 -/
def reSkip (ext : Bool) : Nat → List Char → Except ReErr (List Char)
  | 0, '(' :: '?' :: '#' :: r => reSkip ext 2 r
  | 0, c :: r =>
    if ext && (c == ' ' || c == '\t' || c == '\n' || c == '\r' || c.toNat == 12) then reSkip ext 0 r
    else if ext && c == '#' then reSkip ext 1 r
    else .ok (c :: r)
  | 1, c :: r => if c == '\n' then reSkip ext 0 r else reSkip ext 1 r
  | 2, '\\' :: _ :: r => reSkip ext 2 r
  | 2, c :: r => if c == ')' then reSkip ext 0 r else reSkip ext 2 r
  | 2, [] => .error (.bad "end pattern in group")
  | _, cs => .ok cs

/-- 中に書くオプション（`(?` の後ろ）を `)` か `:` まで読む。返すのは変えたオプションと、`:` で終わったか。 -/
def reOptFlags (e : ReEnv) : Bool → List Char → Except ReErr (ReEnv × Bool × List Char)
  | _, [] => .error (.bad "end pattern in group")
  | neg, c :: r =>
    if c == ':' then .ok (e, true, r)
    else if c == ')' then .ok (e, false, r)
    else if c == '-' then reOptFlags e true r
    else if c == 'x' then reOptFlags { e with ext := !neg } neg r
    else if c == 'i' then reOptFlags { e with ic := !neg } neg r
    else if c == 'm' then reOptFlags { e with ml := !neg } neg r
    else if (c == 'a' || c == 'u' || c == 'd') && !neg then
      -- `(?a)` は、`[[:alpha:]]` なども ASCII だけにする。まだ扱わない
      if c == 'a' then (match reOptFlags e neg r with | .error (.bad m) => .error (.bad m) | _ => .error .unsupported)
      else reOptFlags { e with uni := c == 'u' } neg r
    else .error reBadOption

/-- 並びの中の1つのもの。 -/
inductive RePiece where
  /-- 前の文字と続けて1つの文字列になる文字 -/
  | str (c : Char)
  /-- `\xHH`（前とも後ろともつながらない） -/
  | raw (c : Char)
  /-- `[s]`（後ろとだけつながる） -/
  | one (c : Char)
  | node (a : ReNode)

/-- 続けて書いた文字（逆順）の木。`i` のときに1文字ずつでは比べられない並びは、まとめて `run` にする。返すのは逆順。 -/
def reRunNodes (ic : Bool) (run : List Char) : List ReNode :=
  if run.isEmpty then []
  else if ic && reFoldsMulti run.reverse then [.run run.reverse]
  else run.map .ch

/-- `\R`。 -/
def reLinebreak : ReNode :=
  .atomic (.alt [.cat [.ch '\r', .ch '\n'],
    .cls false [.range '\n' '\r', .ch (Char.ofNat 0x85), .range (Char.ofNat 0x2028) (Char.ofNat 0x2029)]])

mutual
/-- `|` で並べたもの。返すのは木と、残りの文字と、状態。`paren` は括弧の中か。 -/
def reAlt (e : ReEnv) (paren : Bool) : Nat → List Char → ReSt → Except ReErr (ReNode × List Char × ReSt)
  | 0, _, _ => .error .unsupported
  | fuel + 1, cs, st => do
    let (a, r, st) ← reCat e paren fuel cs st [] []
    match r with
    | '|' :: r =>
      let (b, r, st) ← reAlt e paren fuel r st
      match b with
      | .alt bs => .ok (.alt (a :: bs), r, st)
      | b => .ok (.alt [a, b], r, st)
    | _ => .ok (a, r, st)

/-- 続けて並べたもの（`|`・`)`・終わりまで）。`run` は、後ろの文字とつながる文字の並び（逆順）。 -/
def reCat (e : ReEnv) (paren : Bool) : Nat → List Char → ReSt → List ReNode → List Char → Except ReErr (ReNode × List Char × ReSt)
  | 0, _, _, _, _ => .error .unsupported
  | fuel + 1, cs0, st, acc, run => do
    let cs ← reSkip e.ext 0 cs0
    let flush := reRunNodes e.ic run ++ acc
    match cs with
    | [] => if paren then .error reBadUnmatched else .ok (.cat flush.reverse, [], st)
    | '|' :: _ => .ok (.cat flush.reverse, cs, st)
    | ')' :: _ => if paren then .ok (.cat flush.reverse, cs, st) else .error (.bad "unmatched close parenthesis")
    | _ =>
      let q0 ← reQuantTok cs
      if q0.isSome then .error (.bad "target of repeat operator is not specified")
      else
        -- `(?imx-imx)`: 囲む組の終わりまで（後ろの `|` の枝も含めて）を、そのオプションで読む（Onigmo。`/a(?i)b|c/` は `a(?i:b|c)`）
        let here : Option (Except ReErr (ReEnv × Bool × List Char)) := match cs with
          | '(' :: '?' :: c :: r => if "-imxadu".toList.contains c then some (reOptFlags e false (c :: r)) else none
          | _ => none
        match here with
        | some (.error x) => .error x
        | some (.ok (e2, false, r)) =>
          let (b, r, st) ← reAlt e2 paren fuel r st
          .ok (.cat (flush.reverse ++ [.opt (some e2.ic) (some e2.ml) b]), r, st)
        | _ =>
          let (p, r, st) ← reAtom e fuel cs st
          -- 後ろに続く繰り返しは、つながった文字の最後の1つだけに付く
          let (acc, run, last) : List ReNode × List Char × Option ReNode := match p with
            | .str c => (acc, c :: run, none)
            | .raw c => (flush, [c], none)
            | .one c => (flush, [c], none)
            | .node a => (flush, [], some a)
          let r1 ← reSkip e.ext 0 r
          match ← reQuantTok r1 with
          | none =>
            match p, last with
            | .raw _, _ => reCat e paren fuel r st (reRunNodes e.ic run ++ acc) []
            | _, some a => reCat e paren fuel r st (a :: acc) []
            | _, none => reCat e paren fuel r st acc run
          | some (q, r) =>
            let (acc, a) := match last, run with
              | some a, _ => (acc, a)
              | none, c :: cs => (reRunNodes e.ic cs ++ acc, (match reRunNodes e.ic [c] with | [a] => a | as => .cat as))
              | none, [] => (acc, .cat [])
            let (a, r) ← reQuants e fuel r (reApplyQuant q a)
            reCat e paren fuel r st (a :: acc) []

/-- 続く繰り返しの記号を、あるだけ a に付ける。 -/
def reQuants (e : ReEnv) : Nat → List Char → ReNode → Except ReErr (ReNode × List Char)
  | 0, _, _ => .error .unsupported
  | fuel + 1, cs, a => do
    let r ← reSkip e.ext 0 cs
    match ← reQuantTok r with
    | some (q, r) => reQuants e fuel r (reApplyQuant q a)
    | none => .ok (a, r)

/-- 1つのもの（繰り返しの記号の前）。 -/
def reAtom (e : ReEnv) : Nat → List Char → ReSt → Except ReErr (RePiece × List Char × ReSt)
  | 0, _, _ => .error .unsupported
  | fuel + 1, cs, st =>
    -- 括弧の中身を `)` の後ろまで
    let inner (e : ReEnv) (r : List Char) (st : ReSt) (f : ReNode → ReNode) : Except ReErr (RePiece × List Char × ReSt) := do
      let (a, r, st) ← reAlt e true fuel r st
      .ok (.node (f a), r.drop 1, st)
    -- 組を開く: 番号は開いた順。同じ名前を2度使ってよい
    let open_ (nm : String) (r : List Char) : Except ReErr (RePiece × List Char × ReSt) :=
      inner e r { st with ns := st.ns ++ [nm] } (.group (some (st.ns.length + 1)))
    let named (close : Char) (r : List Char) : Except ReErr (RePiece × List Char × ReSt) := do
      let (nm, _, r) ← reFetchName close false r
      open_ (String.ofList nm) r
    -- `\k<名前>`・`\k<番号>`・`\k<-番号>`。番号なら `num` を立てる
    let ref (close : Char) (r : List Char) : Except ReErr (List Nat × List Char × ReSt) := do
      let (nm, n, r) ← reFetchRef close r
      match n with
      | some n =>
        let g : Int := if n < 0 then st.ns.length + 1 + n else n
        if g ≤ 0 then .error reBadBackref else .ok ([g.toNat], r, { st with num := true })
      | none => match reNameAll st.ns (String.ofList nm) with
        | [] => .error (reBadName "undefined name <" nm "> reference")
        | gs => .ok (gs, r, st)
    let kref (close : Char) (r : List Char) : Except ReErr (RePiece × List Char × ReSt) := do
      let (gs, r, st) ← ref close r
      .ok (.node (match gs with | [g] => .bref g | gs => .brefs gs), r, st)
    let call (close : Char) (r : List Char) : Except ReErr (RePiece × List Char × ReSt) := do
      let zero := match r with
        | '0' :: c :: _ => c == close
        | _ => false
      if zero then .error .unsupported
      else
        let (rel, r) := match r with
          | '+' :: r => (true, r)
          | '0' :: r => (false, r)
          | r => (false, r)
        let (nm, n, r) ← reFetchName close true r
        match n with
        | none => if rel then .error .unsupported else .ok (.node (.call (String.ofList nm) 0), r, st)
        | some n =>
          let g : Int := if rel then st.ns.length + n else if n < 0 then st.ns.length + 1 + n else n
          -- 名前つきの組があれば番号では呼べない（`reCallee` が断る）ので、読み直しでは番号を確かめない
          if g ≤ 0 && !e.named then .error reBadBackref else .ok (.node (.call (String.ofList nm) (max g.toNat 1)), r, st)
    let item (it : ReItem) (r : List Char) : Except ReErr (RePiece × List Char × ReSt) := .ok (.node (.cls false [it]), r, st)
    let prop (pos : Bool) (r : List Char) : Except ReErr (RePiece × List Char × ReSt) := do
      let (t, b, r) ← reProp pos r
      let its := [ReItem.ctype t true]
      -- `/\P{Upper}/i` は、大文字・小文字を同じに見てから否定する（文字クラスの中の `[\P{Upper}]` は否定してから）
      if e.ic && t != .ascii then .ok (.node (.clsF (!b) its its (if b then reClsSeqs its else []) e.fixed), r, st)
      else .ok (.node (.cls (!b) its), r, st)
    let node (a : ReNode) (r : List Char) : Except ReErr (RePiece × List Char × ReSt) := .ok (.node a, r, st)
    let num (c : Char) (r : List Char) : Except ReErr (RePiece × List Char × ReSt) :=
      let (v, _, r1) := reDecimal (c :: r)
      if v ≤ 1000 && (v ≤ st.ns.length || v ≤ 9) then .ok (.node (.bref v), r1, { st with num := true })
      else if c == '8' || c == '9' then .ok (.str c, r, st)
      else match reNumber 8 3 (c :: r) 0 0 with
        | (v, _, r) => .ok (.raw (Char.ofNat v), r, st)
    match cs with
    | [] => .error .unsupported
    | '(' :: [] => .error reBadUnmatched
    | '(' :: '?' :: [] => .error (.bad "end pattern in group")
    | '(' :: '?' :: '<' :: [] => .error reBadUnmatched
    | '(' :: '?' :: '<' :: '=' :: r => inner e r st (.behind false 0)
    | '(' :: '?' :: '<' :: '!' :: r => inner e r st (.behind true 0)
    | '(' :: '?' :: '(' :: r =>
      let cond (g : Nat) (r : List Char) (st : ReSt) : Except ReErr (RePiece × List Char × ReSt) := do
        let (a, r, st) ← reAlt e true fuel r st
        match a.peel with
        | .alt [a, b] => .ok (.node (.cond g a b), r.drop 1, st)
        | .alt (_ :: _ :: _ :: _) => .ok (.node (.condBad g a), r.drop 1, st)
        | p =>
          -- `i` のとき Onigmo は文字や文字クラスを `|` の木に直してから枝を数えるので、`(?(1)[^b])` の枝の数が決まらない
          let single : ReNode → Bool
            | .ch _ | .cls .. | .clsF .. | .run _ => true
            | .cat as => as.all (fun a => match a.peel with | .ch _ => true | _ => false)
            | _ => false
          if e.ic && single p then .error .unsupported else .ok (.node (.cond g a (.cat [])), r.drop 1, st)
      match r with
      | [] => .error reBadOption
      | c :: r2 =>
        if reIsDigit c then do
          let (_, n, r) ← reFetchName ')' true r
          let g := (n.getD 0).toNat
          if !e.named then cond g r st
          else if e.first.length < g && e.first.contains "" then .error reBadBackref
          -- 名前つきの組があれば番号は使えない（`reFinish` が断る）
          else inner e r st (.condBad 0)
        else if c == '<' || c == '\'' then do
          let (gs, r, st) ← ref (if c == '<' then '>' else c) r2
          match r with
          | ')' :: r => cond (gs.headD 0) r st
          | _ => .error reBadOption
        else .error (.bad "invalid conditional pattern")
    | '(' :: '?' :: c :: r =>
      if c == ':' then inner e r st (.group none)
      else if c == '=' then inner e r st (.ahead false)
      else if c == '!' then inner e r st (.ahead true)
      else if c == '>' then inner e r st .atomic
      else if c == '~' then .error .unsupported
      else if c == '<' then named '>' r
      else if c == '\'' then named '\'' r
      else if "-imxadu".toList.contains c then do
        let (e2, _, r) ← reOptFlags e false (c :: r)
        inner e2 r st (.opt (some e2.ic) (some e2.ml))
      else .error reBadOption
    | '(' :: r =>
      -- 名前のない組を外した跡は、`(?:…)` と違って、後ろの繰り返しとまとめない（`opt none none`）
      if e.named then inner e r st (.opt none none) else open_ "" r
    | '[' :: r => do
      let (neg, its, r) ← reClass e.uni (2 * r.length + 2) r
      if e.ic then
        match ← reClassFold e neg its with
        | .inl c => .ok (.one c, r, st)
        | .inr a => .ok (.node a, r, st)
      else .ok (.node (.cls neg its), r, st)
    | '.' :: r => node .any r
    | '^' :: r => node .bol r
    | '$' :: r => node .eol r
    | '\\' :: [] => .error (.bad "end pattern at escape")
    | '\\' :: 'k' :: '<' :: r => kref '>' r
    | '\\' :: 'k' :: '\'' :: r => kref '\'' r
    | '\\' :: 'g' :: '<' :: r => call '>' r
    | '\\' :: 'g' :: '\'' :: r => call '\'' r
    | '\\' :: 'p' :: '{' :: r => prop true r
    | '\\' :: 'P' :: '{' :: r => prop false r
    | '\\' :: c :: r =>
      if c == 'A' then node .bos r
      else if c == 'z' then node .eos r
      else if c == 'Z' then node .eosNl r
      else if c == 'b' then node (.wordB true) r
      else if c == 'B' then node (.wordB false) r
      else if c == 'G' then node (.gpos 0) r
      else if c == 'K' then node (.keep 0) r
      else if c == 'R' then node reLinebreak r
      else if c == 'X' then node .grapheme r
      else if '1' ≤ c && c ≤ '9' then num c r
      else if c == 'x' then (match reNumber 16 2 r 0 0 with | (v, _, r) => .ok (.raw (Char.ofNat v), r, st))
      else match reClassEsc e.uni c with
        | some it => item it r
        | none => .ok (.str (reCharEsc c), r, st)
    | c :: r => .ok (.str c, r, st)
end

/-! ## 木の検査と仕上げ -/

mutual
/-- 木のどこかに p が成り立つものがあるか。p には、そこが `i` の中かも渡す（`ic` は外側）。 -/
def ReNode.hasAt (p : Bool → ReNode → Bool) (ic : Bool) : ReNode → Bool
  | .group g a => p ic (.group g a) || a.hasAt p ic
  | .ahead n a => p ic (.ahead n a) || a.hasAt p ic
  | .behind n l a => p ic (.behind n l a) || a.hasAt p ic
  | .behindC l a => p ic (.behindC l a) || a.hasAt p ic
  | .rep a m mx g => p ic (.rep a m mx g) || a.hasAt p ic
  | .opt i m a => p ic (.opt i m a) || a.hasAt p (i.getD ic)
  | .atomic a => p ic (.atomic a) || a.hasAt p ic
  | .condBad g a => p ic (.condBad g a) || a.hasAt p ic
  | .cond g a b => p ic (.cond g a b) || a.hasAt p ic || b.hasAt p ic
  | .cat as => p ic (.cat as) || reHasAny p ic as
  | .alt as => p ic (.alt as) || reHasAny p ic as
  | n => p ic n
termination_by structural n => n

def reHasAny (p : Bool → ReNode → Bool) (ic : Bool) : List ReNode → Bool
  | [] => false
  | a :: as => a.hasAt p ic || reHasAny p ic as
termination_by structural as => as
end

/-- 木のどこかに p が成り立つものがあるか。 -/
def ReNode.has (p : ReNode → Bool) (n : ReNode) : Bool := n.hasAt (fun _ => p) false

mutual
/-- 木の中の組の番号。 -/
def ReNode.groups : ReNode → List Nat
  | .group (some g) a => g :: a.groups
  | .group none a | .ahead _ a | .behind _ _ a | .behindC _ a | .rep a _ _ _ | .opt _ _ a | .atomic a | .condBad _ a => a.groups
  | .cond _ a b => a.groups ++ b.groups
  | .cat as | .alt as => reGroupsAll as
  | _ => []
termination_by structural n => n

def reGroupsAll : List ReNode → List Nat
  | [] => []
  | a :: as => a.groups ++ reGroupsAll as
termination_by structural as => as
end

mutual
/-- 後読みの中に書ける木の長さ（文字の数）。決まらなければ none。 -/
def ReNode.fixLen : ReNode → Option Nat
  | .ch _ | .any | .cls _ _ | .clsF .. => some 1
  | .run cs => some cs.length
  | .bol | .eol | .bos | .wordB _ | .gpos _ | .keep _ | .behind .. | .behindC .. => some 0
  | .group _ a | .opt _ _ a => a.fixLen
  | .cat as => (reFixLens as).map List.sum
  | .alt as => match reFixLens as with
    | some (l :: ls) => if ls.all (· == l) then some l else none
    | _ => none
  | .rep a m (some mx) _ => if m == mx then a.fixLen.map (· * m) else none
  | _ => none
termination_by structural n => n

/-- 並びのそれぞれの長さ（決まらないものがあれば none）。 -/
def reFixLens : List ReNode → Option (List Nat)
  | [] => some []
  | a :: as => match a.fixLen, reFixLens as with
    | some l, some ls => some (l :: ls)
    | _, _ => none
termination_by structural as => as
end

mutual
/-- 空に当たりうる木か（わからなければ true）。 -/
def ReNode.nullable : ReNode → Bool
  | .ch _ | .any | .cls _ _ | .clsF .. | .run _ | .grapheme => false
  | .group _ a | .opt _ _ a | .atomic a => a.nullable
  | .cat as => reAllNull as
  | .alt as => reAnyNull as
  | .rep a m _ _ => m == 0 || a.nullable
  | _ => true
termination_by structural n => n

def reAllNull : List ReNode → Bool
  | [] => true
  | a :: as => a.nullable && reAllNull as
termination_by structural as => as

def reAnyNull : List ReNode → Bool
  | [] => false
  | a :: as => a.nullable || reAnyNull as
termination_by structural as => as
end

mutual
/-- Onigmo のバイトコードの大きさの上限の見積もり（小さい繰り返しを展開するかを決める）。 -/
def ReNode.size : ReNode → Nat
  | .ch c => if c.toNat < 128 then 2 else 8
  | .any | .bol | .eol | .bos | .eos | .eosNl | .wordB _ | .gpos _ | .keep _ => 1
  | .cls _ _ => 33
  | .group (some _) a => a.size + 6
  | .group none a => a.size
  | .opt _ _ a => a.size
  | .atomic a => a.size + 2
  | .ahead _ a => a.size + 7
  | .cat as => reSizes as
  | .alt as => reSizes as + 10 * as.length
  | .rep a m mx _ => match mx with
    | none => a.size * (m + 1) + 16
    | some k => (a.size + 5) * (max m k) + 20
  | .bref _ => 3
  | _ => 1000
termination_by structural n => n

def reSizes : List ReNode → Nat
  | [] => 0
  | a :: as => a.size + reSizes as
termination_by structural as => as
end

/-- 後読みの木を、いちばん外の `|` の枝に分ける。 -/
def ReNode.branches : ReNode → List ReNode
  | .group none a | .opt none none a => a.branches
  | .cat [a] => a.branches
  | .alt as => as
  | a => [a]

/-- 後読み `(?<=…)`（`neg` なら `(?<!…)`）の木: いちばん外の `|` の枝ごとに長さを決める。中に組か `\K` のある肯定の後読みは、
組の位置を残すために `behindC` にする。書けないものがあれば、CRuby と同じ例外。 -/
def reBehind (fixed neg : Bool) (a : ReNode) : Except ReErr ReNode :=
  let bad : ReErr := .bad "invalid pattern in look-behind"
  let no (n : ReNode) : Bool := match n with
    | .bref _ | .brefs _ | .eos | .eosNl | .ahead _ _ | .atomic _ | .cond .. | .condBad .. | .grapheme => true
    | .group (some _) _ => neg
    | _ => false
  let multi (n : ReNode) : Bool := match n with
    | .run _ => true
    | .clsF _ _ _ seqs _ => !seqs.isEmpty
    | _ => false
  let keeps (n : ReNode) : Bool := match n with
    | .group (some _) _ | .keep _ | .behindC .. => true
    | _ => false
  if a.has no then .error bad
  else if fixed && a.has multi then .error .unsupported
  else if neg && a.has keeps then .error .unsupported
  else match a.branches.mapM (fun (b : ReNode) => b.fixLen.map (fun l =>
      if !neg && b.has keeps then ReNode.behindC l b else ReNode.behind neg l b)) with
    | none => .error bad
    | some ns => .ok (if neg then .cat ns else .alt ns)

/-- 仕上げに使うもの: 組の数・名前・UTF-8 に決まっているか・木の全体・全体のオプション。 -/
structure ReFin where
  ng : Nat
  names : List String
  fixed : Bool
  root : ReNode
  ic : Bool
  ml : Bool
  fuel : Nat

/-- g 番目の組の木と、そこでのオプション（`\g<…>` が使う）。 -/
def reFindGroup (g : Nat) : Nat → Bool → Bool → List ReNode → Option (ReNode × Bool × Bool)
  | 0, _, _, _ => none
  | _, _, _, [] => none
  | fuel + 1, ic, ml, n :: ns =>
    let hit := match n with
      | .group (some h) a => if h == g then some (n, ic, ml) else reFindGroup g fuel ic ml [a]
      | .group none a | .ahead _ a | .behind _ _ a | .behindC _ a | .rep a _ _ _ | .atomic a | .condBad _ a => reFindGroup g fuel ic ml [a]
      | .opt i m a => reFindGroup g fuel (i.getD ic) (m.getD ml) [a]
      | .cond _ a b => reFindGroup g fuel ic ml [a, b]
      | .cat as | .alt as => reFindGroup g fuel ic ml as
      | _ => none
    match hit with
    | some r => some r
    | none => reFindGroup g fuel ic ml ns

/-- `\g<…>` の行き先の番号（誤りは CRuby と同じ例外）。 -/
def reCallee (fe : ReFin) (nm : String) (g : Nat) : Except ReErr Nat :=
  if g != 0 then
    if fe.names.any (· != "") then .error (.bad "numbered backref/call is not allowed. (use name)")
    else if fe.ng < g then .error (reBadName "undefined group <" nm.toList "> reference")
    else .ok g
  else match reNameAll fe.names nm with
    | [] => .error (reBadName "undefined name <" nm.toList "> reference")
    | [g] => .ok g
    | _ => .error (reBadName "multiplex definition name <" nm.toList "> call")

mutual
/-- 木の中の `\g<…>` の行き先を、前から順に確かめる。 -/
def ReNode.checkCalls (fe : ReFin) : ReNode → Except ReErr Unit
  | .call nm g => (reCallee fe nm g).map (fun _ => ())
  | .group _ a | .ahead _ a | .behind _ _ a | .behindC _ a | .rep a _ _ _ | .opt _ _ a | .atomic a | .condBad _ a => a.checkCalls fe
  | .cond _ a b => do a.checkCalls fe; b.checkCalls fe
  | .cat as | .alt as => reCheckCalls fe as
  | _ => .ok ()
termination_by structural n => n

def reCheckCalls (fe : ReFin) : List ReNode → Except ReErr Unit
  | [] => .ok ()
  | a :: as => do a.checkCalls fe; reCheckCalls fe as
termination_by structural as => as
end

mutual
/-- `\g<…>` を、行き先の組の木（そこでのオプションのまま）に置き換える。`st` は囲んでいる組で、そこへの呼び出し（再帰）は読まない。
`k` は残りの置き換えの回数。 -/
def reInline (fe : ReFin) : Nat → List Nat → Nat → ReNode → Except ReErr (ReNode × Nat)
  | 0, _, _, _ => .error .unsupported
  | fuel + 1, st, k, n =>
    let one (a : ReNode) (f : ReNode → ReNode) : Except ReErr (ReNode × Nat) := (reInline fe fuel st k a).map (fun (a, k) => (f a, k))
    match n with
    | .call nm g => do
      let g ← reCallee fe nm g
      match k, reFindGroup g fe.fuel fe.ic fe.ml [fe.root] with
      | k + 1, some (a, ic, ml) => (reInline fe fuel st k a).map (fun (a, k) => (.opt (some ic) (some ml) a, k))
      | _, _ => .error .unsupported
    | .group (some g) a => if st.contains g then .error .unsupported else (reInline fe fuel (g :: st) k a).map (fun (a, k) => (.group (some g) a, k))
    | .group none a => one a (.group none)
    | .ahead b a => one a (.ahead b)
    | .behind b l a => if a.has (fun n => match n with | .call .. => true | _ => false) then .error .unsupported else one a (.behind b l)
    -- `/(()a)\g<2>{1,2}?/` が `a` に当たらない（CRuby の誤りと見られる）ので、呼び出しの控えめな2回以上の繰り返しは読まない
    | .rep a m mx g =>
      if !g && mx != none && mx != some 1 && a.has (fun n => match n with | .call .. => true | _ => false) then .error .unsupported
      else one a (.rep · m mx g)
    | .opt i m a => one a (.opt i m)
    | .atomic a => one a .atomic
    | .condBad g a => one a (.condBad g)
    | .cond g a b => do
      let (a, k) ← reInline fe fuel st k a
      let (b, k) ← reInline fe fuel st k b
      .ok (.cond g a b, k)
    | .cat as => (reInlines fe fuel st k as).map (fun (as, k) => (.cat as, k))
    | .alt as => (reInlines fe fuel st k as).map (fun (as, k) => (.alt as, k))
    | n => .ok (n, k)

def reInlines (fe : ReFin) : Nat → List Nat → Nat → List ReNode → Except ReErr (List ReNode × Nat)
  | 0, _, _, _ => .error .unsupported
  | _, _, k, [] => .ok ([], k)
  | fuel + 1, st, k, a :: as => do
    let (a, k) ← reInline fe fuel st k a
    let (as, k) ← reInlines fe fuel st k as
    .ok (a :: as, k)
end

/-- a を0回か1回（`g` なら1回から）。空に当たった1回も、ふつうに続ける（Onigmo は `?` では空の繰り返しを調べない）。 -/
def reOnce (g : Bool) (a : ReNode) : ReNode := if g then .alt [a, .cat []] else .alt [.cat [], a]

/-- a を多くても k 回（長い方から）。 -/
def reUpTo (a : ReNode) : Nat → ReNode
  | 0 => .cat []
  | 1 => reOnce true a
  | k + 1 => reOnce true (.cat [a, reUpTo a k])

/-- 空に当たりうる a の、上限のある繰り返し。Onigmo は小さいものをその回数だけ並べて書き、空の繰り返しを調べない。 -/
def reFinRep (a : ReNode) (m : Nat) (mx : Option Nat) (g : Bool) : ReNode :=
  match mx with
  | none => .rep a m none g
  | some mx =>
  if !a.nullable || mx == 0 then .rep a m (some mx) g
  else if m == 0 && mx == 1 then reOnce g a
  else if g && (a.size + 5) * mx ≤ 50 then .cat (List.replicate m a ++ [reUpTo a (mx - m)])
  else .rep a m (some mx) g

/-- `i` のときに、くり返すと `ss` のような並びができる文字列の、2回以上の繰り返しか（`s{2}` など）。Onigmo は必須の回を1つの文字列に
するので `ß` にも当たるはずだが、`/s{2}|f/i` は当たらない（探し始めを決める表の誤りと見られる）。ASCII の文字列だけで照合する。 -/
def ReNode.repFolds (ic : Bool) : ReNode → Bool
  | .rep a m _ _ =>
    let ch (n : ReNode) : Option Char := match n.peel with
      | .ch c => some c
      | _ => none
    let cs := match a.peel with
      | .cat as => as.filterMap ch
      | a => (ch a).toList
    ic && 1 < m && !cs.isEmpty && reFoldsMulti (cs ++ cs)
  | _ => false

mutual
/-- 最短の長さを数えるときに見る後方参照の番号。 -/
def ReNode.minRefs : ReNode → List Nat
  | .bref g => [g]
  | .group _ a | .opt _ _ a | .atomic a | .condBad _ a => a.minRefs
  | .cond _ a b => a.minRefs ++ b.minRefs
  | .cat as | .alt as => reMinRefs as
  | .rep a m _ _ => if 0 < m then a.minRefs else []
  | _ => []
termination_by structural n => n

def reMinRefs : List ReNode → List Nat
  | [] => []
  | a :: as => a.minRefs ++ reMinRefs as
termination_by structural as => as
end

/-- 番号の組から後方参照をたどって、ない組に当たるか。くり返しは、中を確かめる前に最短の長さを数えるので、後読みの誤りより先に知らせる。 -/
def reBadRef (fe : ReFin) : Nat → List Nat → List Nat → Bool
  | 0, _, _ | _, _, [] => false
  | fuel + 1, seen, g :: gs =>
    if fe.ng < g then true
    else if seen.contains g then reBadRef fe fuel seen gs
    else reBadRef fe fuel (g :: seen) (((reFindGroup g fe.fuel fe.ic fe.ml [fe.root]).map (·.1.minRefs)).getD [] ++ gs)

mutual
/-- 当たるには必ず g 番目の組への後方参照を通る木か。組 g の中身がこうなら、組 g は1度も当たらない。 -/
def ReNode.needsRef (g : Nat) : ReNode → Bool
  | .bref h => g == h
  | .group _ a | .opt _ _ a | .atomic a | .ahead false a => a.needsRef g
  | .cat as => reAnyNeeds g as
  | .alt as => reAllNeed g as
  | .rep a m _ _ => 0 < m && a.needsRef g
  | _ => false
termination_by structural n => n

def reAnyNeeds (g : Nat) : List ReNode → Bool
  | [] => false
  | a :: as => a.needsRef g || reAnyNeeds g as
termination_by structural as => as

def reAllNeed (g : Nat) : List ReNode → Bool
  | [] => true
  | a :: as => a.needsRef g && reAllNeed g as
termination_by structural as => as
end

mutual
/-- 前から順に、後方参照の番号と後読みを確かめ、後読み・`\K`・空に当たりうる繰り返しを照合できる形にする。`st` は囲んでいる組のうち、自分の中への
後方参照を読まないもの（`reFinish` の `group`）。 -/
def reFinish (fe : ReFin) (st : List Nat) : ReNode → Except ReErr ReNode
  | .bref g =>
    if fe.ng < g then .error reBadBackref
    else if st.contains g then .error .unsupported else .ok (.bref g)
  | .brefs gs => if gs.any st.contains then .error .unsupported else .ok (.brefs gs)
  | .keep _ => .ok (.keep (fe.ng + 1))
  -- 自分の中への後方参照は、くり返しの前の回や、後戻りで捨てた回に組が閉じた位置を見るので読まない。必ずその後方参照を通る組だけは、
  -- 1度も閉じないので、後方参照はいつも当たらない
  | .group (some g) a => (reFinish fe (if a.needsRef g then st else g :: st) a).map (.group (some g))
  | .group none a => (reFinish fe st a).map (.group none)
  | .ahead b a => (reFinish fe st a).map (.ahead b)
  | .behind b _ a => do
    let _ ← reBehind fe.fixed b a
    reBehind fe.fixed b (← reFinish fe st a)
  | .opt i m a => (reFinish fe st a).map (.opt i m)
  | .atomic a => (reFinish fe st a).map .atomic
  | .rep a m mx g => if mx != some 0 && reBadRef fe (16 * fe.fuel) [] a.minRefs then .error reBadBackref else
    (reFinish fe st a).map (reFinRep · m mx g)
  | .cond g a b => if fe.ng < g then .error reBadBackref else if st.contains g then .error .unsupported else do .ok (.cond g (← reFinish fe st a) (← reFinish fe st b))
  | .condBad 0 _ => .error (.bad "numbered backref/call is not allowed. (use name)")
  | .condBad g a => if fe.ng < g then .error reBadBackref else (reFinish fe st a).map (.condBad g)
  | .call .. => .error .unsupported
  | .cat as => (reFinishes fe st as).map .cat
  | .alt as => (reFinishes fe st as).map .alt
  | n => .ok n
termination_by structural n => n

def reFinishes (fe : ReFin) (st : List Nat) : List ReNode → Except ReErr (List ReNode)
  | [] => .ok []
  | a :: as => do .ok ((← reFinish fe st a) :: (← reFinishes fe st as))
termination_by structural as => as
end

/-- 正規表現の中身を読む。返すのは木と組の名前の並び（名前つきの組がなければ、組の数だけの `""`）。
名前つきの組があれば、名前のない `(...)` を組にしないで読み直す。`ext`・`ic`・`ml` は `x`・`i`・`m` オプション、`utf8` は `u` などで
UTF-8 に決めているか。 -/
def reParseE (src : String) (ext ic ml utf8 : Bool) : Except ReErr (ReNode × List String) := do
  let cs := src.toList
  let (cs, u) ← rePre (2 * cs.length + 2) [{ ext }] cs [] utf8
  let fuel := 4 * cs.length + 8
  let e : ReEnv := { named := false, ext, ic, ml, fixed := u }
  let (n, _, st) ← reAlt e false fuel cs {}
  let named := st.ns.any (· != "")
  if named && st.num then .error (.bad "numbered backref/call is not allowed. (use name)")
  else
    let (n, ns) ← if named then (reAlt { e with named := true, first := st.ns } false fuel cs {}).map (fun (n, _, st) => (n, st.ns)) else .ok (n, st.ns)
    let fe : ReFin := { ng := ns.length, names := ns, fixed := u, root := n, ic, ml, fuel }
    let hasCall := n.has (fun n => match n with | .call .. => true | _ => false)
    let n ← if hasCall then do
        n.checkCalls fe
        (reInline fe (16 * fuel) [] 12 n).map (·.1)
      else .ok n
    let n ← reFinish fe [] n
    if n.has (fun n => match n with | .condBad .. => true | _ => false) then .error (.bad "invalid conditional pattern")
    else .ok (n, ns)

def reParse (src : String) (ext : Bool := false) (ic : Bool := false) (ml : Bool := false) (utf8 : Bool := false) :
    Option (ReNode × List String) := (reParseE src ext ic ml utf8).toOption

/-! ## 照合 -/

/-- 組の位置（0番は全体）。当たっていない組は none。 -/
abbrev ReCaps := List (Option (Nat × Nat))

/-- 照合の結果。`stuck` は決めない（fuel 切れか、繰り返しの1回が空に当たった）。 -/
inductive MRes where
  | ok : Nat → ReCaps → MRes
  | fail : MRes
  | stuck : MRes
  deriving Repr, Inhabited, DecidableEq

/-- 照合の文脈: 対象の文字の並びとオプション（`i`・`m`）。 -/
structure ReCtx where
  s : List Char
  icase : Bool
  multi : Bool

/-- 位置 i の前後が単語の境目か。`\w` と違って、ASCII でない文字も単語の文字になる（Onigmo の Ruby の構文）。 -/
def reAtWordB (s : List Char) (i : Nat) : Bool :=
  let before := match i with
    | 0 => false
    | j + 1 => (s[j]?.map (reCtypeHit .word)).getD false
  let after := (s[i]?.map (reCtypeHit .word)).getD false
  before != after

/-- 繰り返しの1回が空に当たったとき（Onigmo の `NULL_CHECK_END_MEMST`）。`old`・`new` はその回の前と後の組、`gs` は中の組。 -/
inductive ReNull where
  /-- 繰り返しを終えて、続きに進む -/
  | stop : ReNull
  /-- もう1回くり返す -/
  | again : ReNull
  /-- その回を当たらなかったことにする -/
  | fail : ReNull
  deriving Repr, DecidableEq

/-- 中の組がその回で変わったかで決める。前に当たっていなかった組か、前は空でなく当たった組が変わっていれば、もう1回。前は別の位置で
空に当たっていた組が変わっていれば、その回は当たらない。 -/
def reNullCheck (gs : List Nat) (old new : ReCaps) : ReNull :=
  let changed := gs.filter (fun g => old[g]? != new[g]?)
  if changed.any (fun g => match old[g]?.getD none with
    | none => true
    | some (b, e) => b != e) then .again
  else if changed.isEmpty then .stop
  else .fail

/-- `i` のときの文字クラスに文字 c が当たるか。c と畳み込んで同じになる文字のどれかが項目に当たればよい。ASCII の文字と ASCII で
ない文字の組（`k` と U+212A など）は、`asc` に当たるものだけ。 -/
def reClsFoldHit (neg : Bool) (items asc : List ReItem) (c : Char) : Bool :=
  (reSiblings c).any (fun d => items.any (·.hit d) &&
    (decide (c.toNat < 128) == decide (d.toNat < 128) || asc.any (·.hit d))) != neg

/-- 文字の並び s の頭の書記素の長さ（空なら none）。 -/
def reCluster (s : List Char) : Option Nat := (ucGraphemes s).head?.map List.length

/-- 組 g の文字の並びが、位置 i から同じに続くか。続けば長さ。`i` のときは1文字ずつ畳み込んで比べる（Onigmo は先に、残りが組の
バイト数だけあるかを見る）。 -/
def reBrefLen (cx : ReCtx) (caps : ReCaps) (g i : Nat) : Option Nat :=
  match caps[g]? with
  | some (some (b, e)) =>
    let t := (cx.s.drop b).take (e - b)
    let r := cx.s.drop i
    if t.length ≤ r.length ∧ (t.zip r).all (fun (x, y) => reChEq cx.icase x y) ∧
        (!cx.icase || (t.map Char.utf8Size).sum ≤ (r.map Char.utf8Size).sum) then some t.length else none
  | _ => none

/-- 木 n を位置 i から照合し、当たったら続き k に終わりの位置と組を渡す（後戻りは k が fail を返したとき）。 -/
def reM (cx : ReCtx) : Nat → ReNode → Nat → ReCaps → (Nat → ReCaps → MRes) → MRes
  | 0, _, _, _, _ => .stuck
  | fuel + 1, n, i, caps, k =>
    match n with
    | .ch c =>
      match cx.s[i]? with
      | some d => if reChEq cx.icase c d then k (i + 1) caps else .fail
      | none => .fail
    | .any =>
      match cx.s[i]? with
      | some d => if d == '\n' && !cx.multi then .fail else k (i + 1) caps
      | none => .fail
    | .cls neg items =>
      match cx.s[i]? with
      | some d => if reClsHit cx.icase neg items d then k (i + 1) caps else .fail
      | none => .fail
    -- 改行の後ろでも、文字列の終わりでは当たらない（Onigmo。`"a\n" =~ /^\z/` は nil）
    | .bol => if i == 0 || (i < cx.s.length && (match i with | 0 => false | j + 1 => cx.s[j]? == some '\n')) then k i caps else .fail
    | .eol => if i == cx.s.length || cx.s[i]? == some '\n' then k i caps else .fail
    | .bos => if i == 0 then k i caps else .fail
    | .eos => if i == cx.s.length then k i caps else .fail
    | .eosNl =>
      if i == cx.s.length || (i + 1 == cx.s.length && cx.s[i]? == some '\n') then k i caps else .fail
    | .wordB b => if reAtWordB cx.s i == b then k i caps else .fail
    | .group none a => reM cx fuel a i caps k
    | .group (some g) a => reM cx fuel a i caps (fun j c => k j (c.set g (some (i, j))))
    | .cat [] => k i caps
    | .cat (a :: as) => reM cx fuel a i caps (fun j c => reM cx fuel (.cat as) j c k)
    | .alt [] => .fail
    | .alt (a :: as) =>
      match reM cx fuel a i caps k with
      | .fail => reM cx fuel (.alt as) i caps k
      | r => r
    | .ahead neg a =>
      -- 先読みの中は1回だけ照合し、後戻りで入り直さない（Onigmo）。肯定の先読みの中で当たった組は残る
      match reM cx fuel a i caps (fun j c => .ok j c) with
      | .ok _ c => if neg then .fail else k i c
      | .fail => if neg then k i caps else .fail
      | .stuck => .stuck
    | .behind neg len a =>
      let r := if len ≤ i then reM cx fuel a (i - len) caps (fun j c => if j == i then .ok j c else .fail) else .fail
      match r with
      | .ok _ _ => if neg then .fail else k i caps
      | .fail => if neg then k i caps else .fail
      | .stuck => .stuck
    | .bref g =>
      -- 当たっていない組への後方参照は当たらない
      match caps[g]? with
      | some (some (b, e)) =>
        let t := (cx.s.drop b).take (e - b)
        -- `i` のとき、Onigmo は先に、残りが組のバイト数だけあるかを見る
        if i + t.length ≤ cx.s.length ∧ (t.zip (cx.s.drop i)).all (fun (x, y) => reChEq cx.icase x y) ∧
            (!cx.icase || (t.map Char.utf8Size).sum ≤ ((cx.s.drop i).map Char.utf8Size).sum) then
          k (i + t.length) caps
        else .fail
      | _ => .fail
    | .gpos p => if i == p then k i caps else .fail
    | .keep slot => k i (caps.set slot (some (i, i)))
    | .brefs gs =>
      match gs.reverse.findSome? (fun g => reBrefLen cx caps g i) with
      | some l => k (i + l) caps
      | none => .fail
    | .cond g a b =>
      match caps[g]? with
      | some (some _) => reM cx fuel a i caps k
      | _ => reM cx fuel b i caps k
    | .condBad _ _ | .call _ _ => .stuck
    | .run cs =>
      match reFoldRun (cs.flatMap ucFold) (cx.s.drop i) i with
      | some j => k j caps
      | none => .fail
    | .clsF neg items asc seqs always =>
      -- 1文字で当たらないか続きが当たらなければ、2文字以上の並びを短い方から試す
      let multi (_ : Unit) : MRes :=
        if seqs.isEmpty || !(always || cx.s.any (fun c => 128 ≤ c.toNat)) then .fail
        else (seqs.filterMap (fun q => reFoldRun q (cx.s.drop i) i)).foldl (fun r j => match r with
          | .fail => k j caps
          | r => r) .fail
      match cx.s[i]? with
      | some d =>
        if reClsFoldHit neg items asc d then
          match k (i + 1) caps with
          | .fail => multi ()
          | r => r
        else multi ()
      | none => .fail
    | .grapheme =>
      match reCluster (cx.s.drop i) with
      | some l => k (i + l) caps
      | none => .fail
    | .behindC len a => if len ≤ i then reM cx fuel a (i - len) caps (fun j c => if j == i then k j c else .fail) else .fail
    -- 中に書くオプションは a の中だけ（続き k は外のオプションのまま）
    | .opt ic ml a => reM { cx with icase := ic.getD cx.icase, multi := ml.getD cx.multi } fuel a i caps k
    -- 中が当たったら、続きが当たらなくても中には戻らない
    | .atomic a =>
      match reM cx fuel a i caps (fun j c => .ok j c) with
      | .ok j c => k j c
      | r => r
    | .rep a m mx g =>
      match m with
      -- 上限のない繰り返しの必須の回が空に当たり、`reNullCheck` が `fail` なら、Onigmo は中の大きさで振る舞いを変えるので決めない
      | m + 1 => reM cx fuel a i caps (fun j c =>
          if j == i && mx.isNone && reNullCheck a.groups caps c == .fail then .stuck
          else reM cx fuel (.rep a m (mx.map (· - 1)) g) j c k)
      | 0 =>
        if mx == some 0 then k i caps
        else
          let more := fun (_ : Unit) =>
            reM cx fuel a i caps (fun j c =>
              if j == i then
                if mx.isSome then .stuck
                else match reNullCheck a.groups caps c with
                  | .stop => k j c
                  | .again => reM cx fuel (.rep a 0 mx g) j c k
                  | .fail => .fail
              else reM cx fuel (.rep a 0 (mx.map (· - 1)) g) j c k)
          if g then
            match more () with
            | .fail => k i caps
            | r => r
          else
            match k i caps with
            | .fail => more ()
            | r => r

/-- 木の大きさ（繰り返しの回数の上限を掛けたもの）。fuel を決めるのに使う。 -/
def ReNode.weight : ReNode → Nat
  | .group _ a | .ahead _ a | .behind _ _ a | .behindC _ a | .opt _ _ a | .atomic a => a.weight + 1
  | .cond _ a b => a.weight + b.weight + 1
  | .cat as => (as.map ReNode.weight).sum + 1
  | .alt as => (as.map ReNode.weight).sum + 1
  | .rep a m mx _ => (a.weight + 1) * (max m (mx.getD 0) + 2)
  | _ => 1

/-- 正規表現（組の数 ng）を、位置 i から始まるものとして照合する（左端を i に決めた1回）。 -/
def reMatchAt (n : ReNode) (ng : Nat) (cx : ReCtx) (i : Nat) : MRes :=
  let fuel := 64 + 4 * (cx.s.length + 2) * (n.weight + 2)
  reM cx fuel n i (List.replicate (ng + 1) none) (fun j c => .ok j c)

/-- 位置 `start` から右へ、最初に当たるところを探す。返すのは組の位置（0番が全体）。
`none` は決めない（意味論の対象外）、`some none` は当たらない。 -/
def reSearchFrom (n : ReNode) (ng : Nat) (cx : ReCtx) : Nat → Nat → Option (Option ReCaps)
  | 0, _ => some none
  | cnt + 1, i =>
    match reMatchAt n ng cx i with
    | .ok j c => some (some (c.set 0 (some (i, j))))
    | .stuck => none
    | .fail => reSearchFrom n ng cx cnt (i + 1)

/-- 位置 `start`（長さより後ろなら当たらない）から探す。 -/
def reSearch (n : ReNode) (ng : Nat) (cx : ReCtx) (start : Nat) : Option (Option ReCaps) :=
  if cx.s.length < start then some none
  else reSearchFrom n ng cx (cx.s.length + 1 - start) start

/-! ## 正規表現のオブジェクトと、それを使う String のメソッド -/

/-- オプションの数（`Regexp::IGNORECASE` = 1、`EXTENDED` = 2、`MULTILINE` = 4 の和）。 -/
def reOptsOk (o : Int) : Bool := (0 ≤ o && o < 8) || (16 ≤ o && o < 24)

/-- オプションの数 o に b（1・2・4）が入っているか。 -/
def reOptHas (o : Int) (b : Nat) : Bool := reOptsOk o && (o.toNat / b) % 2 == 1

/-- 読んだ正規表現: 木・組の数・`i`・`m` と、組の名前（名前つきの組がなければ空。あれば組の順の名前）。 -/
structure ReProg where
  node : ReNode
  ng : Nat
  icase : Bool
  multi : Bool
  names : List String := []
  /-- `i` で照合する部分があるか -/
  foldsCase : Bool := false
  /-- 対象が ASCII の文字だけのときだけ照合できるか（`i` の後読みの中に `ss` のような並びがあるときと、`ReNode.repFolds`） -/
  asciiOnly : Bool := false
  /-- `\G` があるか -/
  hasG : Bool := false
  /-- `\K` があるか -/
  hasK : Bool := false

/-- 畳み込んでも UTF-8 のバイト数が変わらない文字か。Onigmo は `i` でも、畳み込んだ後の長さで探す場所を絞るので、長さの変わる `ſ` に
`/S\z/i` は当たらず、`/.S\z/i` は当たる。 -/
def reFoldKeepsSize (c : Char) : Bool := c.toNat < 128 || ((ucFold c).map Char.utf8Size).sum == c.utf8Size

/-- 対象の文字の並び s で照合できるか。 -/
def ReProg.okOn (p : ReProg) (s : List Char) : Bool :=
  s.all (·.toNat < 128) || (!p.asciiOnly && (!p.foldsCase || s.all reFoldKeepsSize))

/-- g 番目の組が空の並びに当たりうるか。 -/
def ReNode.emptyGroup (n : ReNode) (g : Nat) : Bool := n.has (fun n => match n with
  | .group (some h) a => g == h && a.nullable && !a.needsRef h
  | _ => false)

mutual
/-- 空の並びに当たった後方参照の後、1文字も読まずに `^`・`$`・`\Z`・`\b`・`\B` に着きうるか。`root` は全体の木、`st` は囲んでいる組、
`on` は空の後方参照の直後か。返すのは、着きうるかと、読み終えたところが直後か。 -/
def ReNode.staleAnchor (root : ReNode) (st : List Nat) (on : Bool) : ReNode → Bool × Bool
  | .bol | .eol | .eosNl | .wordB _ => (on, on)
  | .bos | .eos | .gpos _ | .keep _ | .condBad .. | .call .. => (false, on)
  | .ch _ | .any | .cls .. | .clsF .. | .run _ | .grapheme => (false, false)
  -- 自分の中への後方参照は当たらない（`reFinish` の `group`）
  | .bref g => (false, !st.contains g && root.emptyGroup g)
  | .brefs gs => (false, gs.any root.emptyGroup)
  | .group (some g) a => ReNode.staleAnchor root (g :: st) on a
  | .group none a | .opt _ _ a | .atomic a => ReNode.staleAnchor root st on a
  | .ahead _ a => ((ReNode.staleAnchor root st on a).1, on)
  | .behind _ _ a | .behindC _ a =>
    let (bad, out) := ReNode.staleAnchor root st false a
    (bad, on || out)
  | .rep a m mx _ =>
    let (bad, out) := ReNode.staleAnchor root st on a
    let again := if mx == some 1 then false else (ReNode.staleAnchor root st (on || out) a).1
    (bad || again, out || (m == 0 && on))
  | .cond _ a b =>
    let (x, p) := ReNode.staleAnchor root st on a
    let (y, q) := ReNode.staleAnchor root st on b
    (x || y, p || q)
  | .cat as => reStaleCat root st on as
  | .alt as => reStaleAlt root st on as
termination_by structural n => n

def reStaleCat (root : ReNode) (st : List Nat) (on : Bool) : List ReNode → Bool × Bool
  | [] => (false, on)
  | a :: as =>
    let (x, p) := ReNode.staleAnchor root st on a
    let (y, q) := reStaleCat root st p as
    (x || y, q)
termination_by structural as => as

def reStaleAlt (root : ReNode) (st : List Nat) (on : Bool) : List ReNode → Bool × Bool
  | [] => (false, false)
  | a :: as =>
    let (x, p) := ReNode.staleAnchor root st on a
    let (y, q) := reStaleAlt root st on as
    (x || y, p || q)
termination_by structural as => as
end

/-- 読めても、CRuby が書いてあるとおりに照合しない木か（どれも CRuby の誤りと見られる）。
* `\1` が空の並びに当たった直後の `^`・`$`・`\Z`・`\b`・`\B` は、1つ前の文字の代わりにいまの文字を見る（`/(k?)\1^./` が `"ak\n"` の
  `"k"` の後に当たる）。
* 繰り返しの中の `\G` は、照合を速くするための記録と混ざって当たる所が変わる（`/(?:(?:A\b)*\Gb?){2}/`）。
* 空に当たりうる2回以上の繰り返しの中の `\X*?` は、後の回が先の回の分まで伸びない（`/(\X*?){2}c/` の組が `.*?` のときと違う）。
* `reFoldsAcross` -/
def ReNode.misread (n : ReNode) : Bool :=
  (ReNode.staleAnchor n [] false n).1 ||
    n.has (fun n => match n with
      | .run cs => reFoldsAcross cs
      | .rep a m mx _ => (mx != some 1 && a.has (fun n => match n with | .gpos _ => true | _ => false)) ||
        (1 < m && a.nullable && a.has (fun n => match n with
          | .rep b _ _ false => b.has (fun n => match n with | .grapheme => true | _ => false)
          | _ => false))
      | _ => false)

/-- 中身とオプションから読む。読めなければその理由。 -/
def reCompileE (src : String) (o : Int) : Except ReErr ReProg :=
  if !reOptsOk o then .error .unsupported
  else do
    let (n, ns) ← reParseE src (reOptHas o 2) (reOptHas o 1) (reOptHas o 4) (16 ≤ o)
    -- Spinel は 32 個以上の組を RegexpError にする（CRuby は 32767 個まで）
    if 31 < ns.length || n.misread then .error .unsupported
    else
      let multi (n : ReNode) : Bool := match n with
        | .run _ => true
        | .clsF _ _ _ seqs _ => !seqs.isEmpty
        | _ => false
      .ok { node := n, ng := ns.length, icase := reOptHas o 1, multi := reOptHas o 4, names := if ns.any (· != "") then ns else [],
            foldsCase := reOptHas o 1 || n.has (fun n => match n with | .opt ic _ _ => ic == some true | _ => false),
            asciiOnly := n.hasAt ReNode.repFolds (reOptHas o 1) || n.has (fun n => match n with | .behind _ _ a | .behindC _ a => a.has multi | _ => false),
            hasG := n.has (fun n => match n with | .gpos _ => true | _ => false),
            hasK := n.has (fun n => match n with | .keep _ => true | _ => false) }

/-- 中身とオプションから読む。 -/
def reCompile (src : String) (o : Int) : Option ReProg := (reCompileE src o).toOption

/-- 正しくない正規表現の RegexpError の文。意味論がまだ扱わない書き方なら none。 -/
def reBadMsg (src : String) (o : Int) : Option String :=
  match reCompileE src o with
  | .error (.bad m) =>
    some (m ++ ": /" ++ String.ofList (reExprStr src.toList) ++ "/" ++ (if reOptHas o 4 then "m" else "") ++
      (if reOptHas o 1 then "i" else "") ++ (if reOptHas o 2 then "x" else ""))
  | _ => none

mutual
/-- `\G` に、探し始めた位置 p を入れる。 -/
def ReNode.setG (p : Nat) : ReNode → ReNode
  | .gpos _ => .gpos p
  | .group g a => .group g (a.setG p)
  | .ahead n a => .ahead n (a.setG p)
  | .behind n l a => .behind n l (a.setG p)
  | .behindC l a => .behindC l (a.setG p)
  | .rep a m mx g => .rep (a.setG p) m mx g
  | .opt i m a => .opt i m (a.setG p)
  | .atomic a => .atomic (a.setG p)
  | .cond g a b => .cond g (a.setG p) (b.setG p)
  | .cat as => .cat (reSetGs p as)
  | .alt as => .alt (reSetGs p as)
  | n => n
termination_by structural n => n

def reSetGs (p : Nat) : List ReNode → List ReNode
  | [] => []
  | a :: as => a.setG p :: reSetGs p as
termination_by structural as => as
end

/-- 探す木（`\G` に探し始めの位置 start を入れたもの）。 -/
def ReProg.nodeAt (p : ReProg) (start : Nat) : ReNode := if p.hasG then p.node.setG start else p.node

/-- 照合で使う組の場所の数（`\K` があれば1つ多い）。 -/
def ReProg.slots (p : ReProg) : Nat := if p.hasK then p.ng + 1 else p.ng

/-- 全体の始まりと終わり。 -/
def capWhole (caps : ReCaps) : Nat × Nat := (caps[0]?.getD none).getD (0, 0)

/-- `\K` の位置を、当たったところの始まりにする。 -/
def ReProg.keepFix (p : ReProg) (caps : ReCaps) : ReCaps :=
  if !p.hasK then caps
  else match caps[0]?.getD none, caps[p.ng + 1]?.getD none with
    | some (_, e), some (b, _) => (caps.take (p.ng + 1)).set 0 (some (min b e, e))
    | _, _ => caps.take (p.ng + 1)

/-! ### `.*` で始まり `m` のつく正規表現

Onigmo は、どこから始めても先頭の `.*` が始まりを含むものとして、探し始めの位置だけを試す（regcomp.c の `optimize_node_left` と、
regexec.c の `begin_position`）。`"ab".rindex(/.*b/m)` は nil になる。Spinel はふつうに探す。
docs/decisions/2027-01-01-object-show-order-keys.md -/

/-- 木の先頭について Onigmo が調べること。 -/
structure ReLead where
  /-- 当たる長さがいつも 0 か -/
  zero : Bool := false
  /-- 先頭が `m` のつく `.*` か -/
  star : Bool := false
  /-- 先頭に肯定の後読みがあるか（あれば `.*` の特別扱いをしない） -/
  behind : Bool := false
  /-- 先頭に `\A` があるか（こちらが優先） -/
  bos : Bool := false
  /-- 最後に `\z`・`\Z` があるか（こちらが優先） -/
  eos : Bool := false
  /-- 上のどれかを決めていないか -/
  unsure : Bool := false

/-- 並べた2つの木。 -/
def ReLead.append (a b : ReLead) : ReLead where
  zero := a.zero && b.zero
  star := a.star || (a.zero && b.star)
  behind := a.behind || (a.zero && b.behind)
  bos := a.bos || (a.zero && b.bos)
  eos := b.eos || (b.zero && a.eos)
  unsure := a.unsure || (a.zero && b.unsure)

/-- 枝の2つ。 -/
def ReLead.or (a b : ReLead) : ReLead where
  zero := a.zero && b.zero
  star := a.star && b.star
  behind := a.behind && b.behind
  bos := a.bos && b.bos
  eos := a.eos && b.eos
  unsure := a.unsure || b.unsure

/-- 組 g が後方参照か条件で使われるか。 -/
def ReNode.refersTo (n : ReNode) (g : Nat) : Bool := n.has fun n => match n with
  | .bref h | .cond h _ _ => g == h
  | .brefs hs => hs.contains g
  | _ => false

/-- かっこだけの組を外す。 -/
def ReNode.bare : ReNode → ReNode
  | .group none a => a.bare
  | .cat [a] => a.bare
  | n => n

/-- 繰り返しの中がまた繰り返しのとき、Onigmo がまとめた `.*`（`ReduceTypeTable`）になるか。`none` は決めない。 -/
def reNestedStar (lo : Nat) (hi : Option Nat) (greedy : Bool) (lo' : Nat) (hi' : Option Nat) (greedy' : Bool) : Option Bool :=
  match greedy, greedy', hi, hi' with
  | true, true, none, none => if lo ≤ 1 && lo' ≤ 1 then some (lo == 0 || lo' == 0) else none
  | true, true, none, some 1 => if lo ≤ 1 && lo' == 0 then some true else none
  | true, true, some 1, none => if lo == 0 && lo' ≤ 1 then some true else none
  | _, _, _, _ => none

mutual
/-- `m` は `.` が改行に当たるか、`used g` は組 g が後方参照に使われるか。 -/
def ReNode.lead (used : Nat → Bool) (m : Bool) : ReNode → ReLead
  | .ch _ | .any | .cls _ _ | .clsF .. | .run _ | .grapheme => {}
  | .bol | .eol | .wordB _ | .gpos _ | .keep _ | .ahead _ _ | .behind true _ _ => { zero := true }
  | .behind false _ _ | .behindC _ _ => { zero := true, behind := true }
  | .bos => { zero := true, bos := true }
  | .eos | .eosNl => { zero := true, eos := true }
  | .group none a | .atomic a => a.lead used m
  | .group (some g) a => let r := a.lead used m; if used g then { r with star := false } else r
  | .opt _ m' a => a.lead used (m'.getD m)
  | .cat as => reLeadCat used m as
  | .alt as => reLeadAlt used m as
  | .rep a lo hi greedy =>
    let r := a.lead used m
    let zero := r.zero || hi == some 0
    match a.bare with
    | .any => { zero, star := lo == 0 && hi == none && greedy && m }
    | .rep b lo' hi' greedy' => match b.bare, reNestedStar lo hi greedy lo' hi' greedy' with
      | .any, some star => { zero, star := star && m }
      | .any, none => if 0 < lo && hi != none then { r with zero } else { zero, unsure := true }
      | _, _ => if 0 < lo then { r with zero } else { zero }
    | _ => if 0 < lo then { r with zero } else { zero }
  | _ => { zero := true, unsure := true }
termination_by structural n => n

def reLeadCat (used : Nat → Bool) (m : Bool) : List ReNode → ReLead
  | [] => { zero := true }
  | a :: as => (a.lead used m).append (reLeadCat used m as)
termination_by structural as => as

def reLeadAlt (used : Nat → Bool) (m : Bool) : List ReNode → ReLead
  | [] => { zero := true, star := true, behind := true, bos := true, eos := true }
  | a :: as => (a.lead used m).or (reLeadAlt used m as)
termination_by structural as => as
end

/-- 探し始めの位置だけを試す正規表現か。`none` は決めない。 -/
def ReProg.startsOnly (p : ReProg) : Option Bool :=
  if !p.multi && !p.node.has (fun n => match n with | .opt _ (some true) _ => true | _ => false) then some false
  else
    let r := p.node.lead p.node.refersTo p.multi
    if r.unsure then none else some (r.star && !r.behind && !r.bos && !r.eos)

/-- ふつうに探した答え r を、`startsOnly` の正規表現なら CRuby の答えにする。`cruby` はどちらの答えが要るか（`none` は両方。違えば決めない）。
前へ探すとき（`back` でない）は、始めの文字が1バイトなら、その次の位置も試す（`if (s == range)`）。ただし肯定の先読みがあると、先に
その文字を探してやめることがあるので決めない。 -/
def ReProg.pin (p : ReProg) (cruby : Option Bool) (back : Bool) (s : List Char) (start : Nat) (r : Option (Option ReCaps)) : Option (Option ReCaps) :=
  match r with
  | some (some c) =>
    let b := (capWhole c).1
    if b = start ∨ cruby = some false then r
    else match p.startsOnly with
      | some false => r
      | only =>
        let gone := if cruby = some true ∧ only = some true then some none else none
        if back = false ∧ b = start + 1 then
          match s[start]? with
          | some ch =>
            if ch.toNat < 128 then
              if p.node.has (fun n => match n with | .ahead false _ => true | _ => false) then none else r
            -- バイト列の String の1バイトかもしれない
            else if ch.toNat < 256 then none else gone
          | none => gone
        else gone
  | r => r

/-- 文字の並び s の位置 start から探す（`none` は決めない、`some none` は当たらない）。 -/
def ReProg.exec (p : ReProg) (s : List Char) (start : Nat) (cruby : Option Bool := none) : Option (Option ReCaps) :=
  (p.pin cruby false s start (reSearch (p.nodeAt start) p.slots ⟨s, p.icase, p.multi⟩ start)).map (·.map p.keepFix)

/-- 先頭から探して当たったとき、`\K` が始まりを動かしたか。`s =~ re` は動かす前の始まりを返すが、MatchData はそれを持たない。 -/
def ReProg.keepMoves (p : ReProg) (s : List Char) : Bool :=
  p.hasK && p.okOn s && match reSearch (p.nodeAt 0) p.slots ⟨s, p.icase, p.multi⟩ 0 with
    | some (some caps) => capWhole caps != capWhole (p.keepFix caps)
    | _ => false

/-- 組 g の部分（当たっていなければ none）。 -/
def capStr (s : List Char) (caps : ReCaps) (g : Nat) : Option (List Char) :=
  match caps[g]? with
  | some (some (b, e)) => some ((s.drop b).take (e - b))
  | _ => none

/-- 名前 nm の組の番号（1から）。同じ名前の組がいくつもあれば、当たったうちの最後の組、どれも当たっていなければ最後の組
（CRuby の `onig_name_to_backref_number`）。ない名前は none。 -/
def reNameCap (names : List String) (caps : ReCaps) (nm : String) : Option Nat :=
  let gs := (names.zipIdx.filter (·.1 == nm)).map (·.2 + 1)
  ((gs.filter (fun g => (caps[g]?.getD none).isSome)).getLast?).orElse (fun _ => gs.getLast?)

/-- 置き換えで起きる例外（クラスとメッセージ）。 -/
abbrev ReExc := String × String

/-- 組の名前がないときの例外（CRuby の `name_to_backref_error`）。 -/
def reNameErr (nm : String) : ReExc := ("IndexError", "undefined group name reference: " ++ nm)

/-- 組の最後の当たったもの（`\+`。なければ 0）。 -/
def reLastCap (caps : ReCaps) : Nat :=
  match ((List.range caps.length).reverse.filter (fun g => 0 < g ∧ (caps[g]?.getD none).isSome)).head? with
  | some g => g
  | none => 0

/-- 置き換えの文字列（`sub`・`gsub` の2つ目の引数）の `\0`〜`\9`・`\&`・`` \` ``・`\'`・`\\`・`\k<名前>`・`\+` を、
当たったところで埋める（CRuby の `rb_reg_regsub`）。名前つきの組のある正規表現（`names` が空でない）では `\1`〜`\9` は
何も出さない。`\k<名前>` のない名前は IndexError、`>` で閉じない `\k<` は RuntimeError。ほかの `\c` はそのまま。 -/
def reSubst (names : List String) (s : List Char) (caps : ReCaps) : List Char → Except ReExc (List Char)
  | [] => .ok []
  | '\\' :: c :: r =>
    let rest := reSubst names s caps r
    let (b, e) := capWhole caps
    let grp (g : Nat) : Except ReExc (List Char) := rest.map (fun t => (capStr s caps g).getD [] ++ t)
    if reIsDigit c then
      if c != '0' && !names.isEmpty then rest else grp (c.toNat - '0'.toNat)
    else if c == '&' then grp 0
    else if c == '`' then rest.map (fun t => s.take b ++ t)
    else if c == '\'' then rest.map (fun t => s.drop e ++ t)
    else if c == '\\' then rest.map (fun t => '\\' :: t)
    else if c == '+' then (if reLastCap caps == 0 then rest else grp (reLastCap caps))
    else if c == 'k' then
      match r with
      | '<' :: r2 =>
        let nm := r2.takeWhile (· != '>')
        match _h : r2.drop nm.length with
        | '>' :: r3 =>
          match reNameCap names caps (String.ofList nm) with
          | some g => (reSubst names s caps r3).map (fun t => (capStr s caps g).getD [] ++ t)
          | none => .error (reNameErr (String.ofList nm))
        | _ => .error ("RuntimeError", "invalid group name reference format")
      | _ => rest.map (fun t => '\\' :: 'k' :: t)
    else rest.map (fun t => '\\' :: c :: t)
  | c :: r => (reSubst names s caps r).map (c :: ·)
termination_by cs => cs.length
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := congrArg List.length _h; simp at this; omega)

/-- 当たったところを順に集める（`gsub`・`scan` の進め方: 空に当たったら1文字進める）。
返すのは当たったところの組の並び。`none` は決めない。 -/
def reAllFrom (p : ReProg) (s : List Char) : Nat → Nat → Option (List ReCaps)
  | 0, _ => none
  | fuel + 1, start =>
    match p.exec s start with
    | none => none
    | some none => some []
    | some (some caps) =>
      let (b, e) := capWhole caps
      if b == e ∧ s.length ≤ e then some [caps]
      else (reAllFrom p s fuel (if b == e then e + 1 else e)).map (caps :: ·)

/-- 文字の並び s で当たるところすべて。 -/
def reAll (p : ReProg) (s : List Char) : Option (List ReCaps) := reAllFrom p s (s.length + 2) 0

/-- `gsub` の組み立て: 前の終わり `off` から次の当たりまでをそのまま、当たったところを置き換えの文字の並びにする
（CRuby の `str_gsub`）。並びは当たったところとその置き換えの組。 -/
def reGsubPieces (s : List Char) : Nat → List (ReCaps × List Char) → List Char
  | off, [] => s.drop off
  | off, (caps, t) :: cs =>
    let (b, e) := capWhole caps
    if b == e then
      -- 空に当たったら、その後ろの1文字を写して進める（末尾なら終わり）
      if s.length ≤ e then (s.drop off).take (b - off) ++ t
      else (s.drop off).take (b - off) ++ t ++ (s.drop e).take 1 ++ reGsubPieces s (e + 1) cs
    else (s.drop off).take (b - off) ++ t ++ reGsubPieces s e cs

/-- 当たったところを置き換えの文字列 t で置き換える（`sub` は最初の1つだけ）。`none` は決めない。 -/
def reSubAll (p : ReProg) (all : Bool) (s t : List Char) : Option (Except ReExc (List Char)) :=
  let ms := if all then reAll p s else (p.exec s 0).map (fun r => r.toList)
  ms.map (fun ms => (ms.mapM (fun caps => (reSubst p.names s caps t).map (caps, ·))).map (reGsubPieces s 0))

/-- 当たったところ（`sub` は最初の1つだけ）。`gsub`・`sub` のブロックと Hash の置き換えが使う。`none` は決めない。 -/
def reHits (p : ReProg) (all : Bool) (s : List Char) : Option (List ReCaps) :=
  if all then reAll p s else (p.exec s 0).map (fun r => r.toList)

/-- 位置 `start` から左へ、最初に当たる始まりを探す（`rindex`・`rpartition`。CRuby の `rb_reg_search` の後ろ向き）。
始まりを決めたあとの照合はふつうと同じ。`none` は決めない、`some none` は当たらない。 -/
def reSearchBack (n : ReNode) (ng : Nat) (cx : ReCtx) : Nat → Option (Option ReCaps)
  | 0 =>
    match reMatchAt n ng cx 0 with
    | .ok j c => some (some (c.set 0 (some (0, j))))
    | .stuck => none
    | .fail => some none
  | i + 1 =>
    match reMatchAt n ng cx (i + 1) with
    | .ok j c => some (some (c.set 0 (some (i + 1, j))))
    | .stuck => none
    | .fail => reSearchBack n ng cx i

/-- 文字の並び s の位置 start（長さより後ろなら長さ）から左へ探す。 -/
def ReProg.execBack (p : ReProg) (s : List Char) (start : Nat) (cruby : Option Bool := none) : Option (Option ReCaps) :=
  let start := min start s.length
  (p.pin cruby true s start (reSearchBack (p.nodeAt start) p.slots ⟨s, p.icase, p.multi⟩ start)).map (·.map p.keepFix)

/-- `split(re, limit)` の区切り（CRuby の `rb_str_split_m` の正規表現の場合）。`beg` はまだ出していない部分の始まり、
`start` は探し始め、`lastNull` は前に空に当たって1文字進めたか、`i` は出した区切りの数に1を足したもの、`lim` は正の limit
（0 なら limit なし）。返すのは出した部分（組も入る）と、最後の部分の始まり。 -/
def reSplitLoop (p : ReProg) (s : List Char) (lim : Nat) :
    Nat → Nat → Nat → Bool → Nat → Option (List (List Char) × Nat)
  | 0, _, _, _, _ => none
  | fuel + 1, beg, start, lastNull, i =>
    match p.exec s start with
    | none => none
    | some none => some ([], beg)
    | some (some caps) =>
      let (b, e) := capWhole caps
      let groups := (List.range p.ng).filterMap (fun g => capStr s caps (g + 1))
      -- 部分 piece を出して、beg と start を進める（limit に届いたら終わり）
      let emit (piece : List Char) (beg' start' : Nat) : Option (List (List Char) × Nat) :=
        if 0 < lim ∧ lim ≤ i + 1 then some (piece :: groups, beg')
        else (reSplitLoop p s lim fuel beg' start' false (i + 1)).map (fun (r, z) => (piece :: groups ++ r, z))
      if start == b ∧ b == e then
        if lastNull then emit ((s.drop beg).take 1) start start
        else reSplitLoop p s lim fuel beg (start + 1) true i
      else emit ((s.drop beg).take (b - beg)) e e

/-- 後ろの空の部分を消す。 -/
def dropTrailingEmpty (xs : List (List Char)) : List (List Char) :=
  (xs.reverse.dropWhile (·.isEmpty)).reverse

/-- `s.split(re, lim)`（`lim` = 0 は limit なしと同じ）。limit が 1 なら全体（空なら空の配列）。正の limit は区切りの数を
`lim - 1` までにして、残りを（空でも）最後に出す。負の limit は後ろの空の部分を消さない。 -/
def reSplitN (p : ReProg) (s : List Char) (lim : Int) : Option (List (List Char)) :=
  if lim == 1 then some (if s.isEmpty then [] else [s])
  else
    let limN := if 1 < lim then lim.toNat else 0
    (reSplitLoop p s limN (2 * s.length + 4) 0 0 false 1).map (fun (xs, beg) =>
      let xs := if !s.isEmpty ∧ (0 < limN ∨ beg < s.length ∨ lim < 0) then xs ++ [s.drop beg] else xs
      if lim == 0 then dropTrailingEmpty xs else xs)

/-- `s.split(re)`。 -/
def reSplit (p : ReProg) (s : List Char) : Option (List (List Char)) := reSplitN p s 0

end SpinelSem
