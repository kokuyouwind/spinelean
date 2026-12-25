import SpinelSem.UnicodeCaseOps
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

/-- 番号 a から b までに、大文字・小文字の写しに出てくる ASCII でない文字がありうるか（あるほうに倒す）。 -/
def reCasedIn (a b : Nat) : Bool :=
  let run (rs : List (Nat × Nat × Nat × Int)) := rs.any fun (lo, hi, _, _) => 128 ≤ hi && lo ≤ b && a ≤ hi
  let multi (ms : List (Nat × List Nat)) := ms.any fun (n, _) => a ≤ n && n ≤ b
  128 ≤ b && (run UnicodeData.upperRuns || run UnicodeData.lowerRuns || run UnicodeData.foldRuns ||
    multi UnicodeData.upperMulti || multi UnicodeData.lowerMulti || multi UnicodeData.foldMulti)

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

def reChEq (icase : Bool) (a b : Char) : Bool := if icase then reLower a == reLower b else a == b

/-! ## 読み取り -/

/-- `\` の後ろの1文字が、文字クラスの外で表す項目（`\d` など）。 -/
def reClassEsc : Char → Option ReItem
  | 'd' => some (.digit true) | 'D' => some (.digit false)
  | 'w' => some (.word true) | 'W' => some (.word false)
  | 's' => some (.space true) | 'S' => some (.space false)
  | 'h' => some (.hex true) | 'H' => some (.hex false)
  | _ => none

/-- `\` の後ろの1文字が表す文字（`\n` などと、記号そのもの）。意味のない英字（`\q` など）はその文字。意味のある英字・数字と
ASCII でない文字は読まない。 -/
def reCharEsc (c : Char) : Option Char :=
  if c == 'n' then some '\n' else if c == 't' then some '\t' else if c == 'r' then some '\r'
  else if c == 'f' then some (Char.ofNat 12) else if c == 'v' then some (Char.ofNat 11)
  else if c == 'e' then some (Char.ofNat 27) else if c == 'a' then some (Char.ofNat 7)
  else if "EFIijJlLmNoOqQTUVyY".toList.contains c then some c
  else if reIsWord c then none
  else if c.toNat < 32 ∨ 127 ≤ c.toNat then none
  else some c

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

/-- 文字の番号の文字（サロゲートと範囲の外は none）。 -/
def reScalar (n : Nat) : Option Char := if n.isValidChar then some (Char.ofNat n) else none

/-- `\u{61 62}` の `{` の後ろを `}` まで読む。 -/
def reUniList : Nat → List Char → List Char → Option (List Char × List Char)
  | 0, _, _ => none
  | fuel + 1, cs, acc =>
    match cs.dropWhile (· == ' ') with
    | '}' :: r => if acc.isEmpty then none else some (acc.reverse, r)
    | cs =>
      match reNumber 16 6 cs 0 0 with
      | (_, 0, _) => none
      | (v, _, r) =>
        if (r.head?.map (fun c => c == ' ' || c == '}')).getD false then (reScalar v).bind (fun c => reUniList fuel r (c :: acc))
        else none

/-- `\` の後ろの、文字を番号で書くエスケープ: `\xHH`・`\uHHHH`・`\u{…}`・`\0oo`・`\cX`。返すのは文字の並び（`\u{…}` は
いくつか書ける）と残り。128 以上の `\x`・`\0oo` はバイトを表すので読まない。 -/
def reNumEsc (cs : List Char) : Option (List Char × List Char) :=
  let byte (r : Nat × Nat × List Char) : Option (List Char × List Char) :=
    if r.1 < 128 then some ([Char.ofNat r.1], r.2.2) else none
  match cs with
  | 'x' :: r => match reNumber 16 2 r 0 0 with
    | (_, 0, _) => none
    | r => byte r
  | '0' :: r => byte (reNumber 8 2 r 0 0)
  | 'u' :: '{' :: r => reUniList (r.length + 1) r []
  | 'u' :: r => match reNumber 16 4 r 0 0 with
    | (v, 4, r) => (reScalar v).map (fun c => ([c], r))
    | _ => none
  | 'c' :: c :: r => if ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') then some ([Char.ofNat (c.toNat % 32)], r) else none
  | 'C' :: '-' :: c :: r => if ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') then some ([Char.ofNat (c.toNat % 32)], r) else none
  | _ => none

/-- 文字の種類の名前（`[[:名前:]]`）。 -/
def reCtypeNames : List (String × ReCtype) :=
  [("alnum", .alnum), ("alpha", .alpha), ("ascii", .ascii), ("blank", .blank), ("cntrl", .cntrl), ("digit", .digit), ("graph", .graph),
   ("lower", .lower), ("print", .print), ("punct", .punct), ("space", .space), ("upper", .upper), ("word", .word), ("xdigit", .xdigit)]

/-- `[[:alpha:]]`・`[[:^alpha:]]` の `[:` の後ろを `:]` まで読む。 -/
def rePosix (cs : List Char) : Option (ReItem × List Char) :=
  let (pos, cs) := match cs with
    | '^' :: r => (false, r)
    | cs => (true, cs)
  let nm := cs.takeWhile (fun c => 'a' ≤ c && c ≤ 'z')
  match cs.drop nm.length with
  | ':' :: ']' :: r => (reCtypeNames.lookup (String.ofList nm)).map (fun t => (.ctype t pos, r))
  | _ => none

/-- `\p{Alpha}`・`\p{^Alpha}`・`\P{Alpha}` の `\` の後ろを読む（名前は `[[:名前:]]` にあるものだけ。大文字・小文字は区別しない）。 -/
def reProp (cs : List Char) : Option (ReItem × List Char) :=
  let go (pos : Bool) (cs : List Char) : Option (ReItem × List Char) :=
    let (pos, cs) := match cs with
      | '^' :: r => (!pos, r)
      | cs => (pos, cs)
    let nm := cs.takeWhile reIsWord
    match cs.drop nm.length with
    | '}' :: r =>
      let name := String.ofList ((nm.filter (· != '_')).map reLower)
      match reCtypeNames.lookup name with
      | some t => some (.ctype (if t = .punct then .propPunct else t) pos, r)
      | none => if (UnicodeCtypeData.propRanges.lookup name).isSome then some (.ctype (.prop name) pos, r) else none
    | _ => none
  match cs with
  | 'p' :: '{' :: r => go true r
  | 'P' :: '{' :: r => go false r
  | _ => none

/-- 数字の並びを読む（`{n,m}` の中）。 -/
def reDigits : List Char → Nat → Nat × List Char
  | c :: cs, n => if reIsDigit c then reDigits cs (n * 10 + (c.toNat - '0'.toNat)) else (n, c :: cs)
  | [], n => (n, [])

/-- `{` の後ろを、繰り返しの回数として読む（`{n}`・`{n,}`・`{n,m}`・`{,m}`）。読めなければ none。 -/
def reBraces (cs : List Char) : Option ((Nat × Option Nat) × List Char) :=
  match cs with
  | c :: _ =>
    if reIsDigit c then
      let (n, r) := reDigits cs 0
      match r with
      | '}' :: r => some ((n, some n), r)
      | ',' :: '}' :: r => some ((n, none), r)
      | ',' :: d :: r =>
        if reIsDigit d then
          let (m, r) := reDigits (d :: r) 0
          match r with
          | '}' :: r => if n ≤ m then some ((n, some m), r) else none
          | _ => none
        else none
      | _ => none
    else if c == ',' then
      match cs.drop 1 with
      | d :: r =>
        if reIsDigit d then
          let (m, r) := reDigits (d :: r) 0
          match r with
          | '}' :: r => some ((0, some m), r)
          | _ => none
        else none
      | [] => none
    else none
  | [] => none

/-- `{` の後ろが回数の形（`2}`・`2,}`・`,3}`・`2,3}`）でなく、`{` がただの文字になるか。 -/
def reBraceLit (cs : List Char) : Bool :=
  match reDigits cs 0 with
  | (_, '}' :: _) => cs.head? == some '}'
  | (_, ',' :: r) => match reDigits r 0 with
    | (_, '}' :: _) => cs.head? == some ',' && r.head? == some '}'
    | _ => true
  | _ => true

/-- 繰り返しの記号を読み、繰り返しの木を作る関数を返す。`*`・`+`・`?` の後ろの `+` は、長さを決めたら戻らない（`(?>…)` と同じ）。
`{n,m}` の後ろの `+` は、その全体の1回以上の繰り返し。`a**` の2つ目の `*` は意味を変えない（Onigmo は1つにまとめる）。
`{n}?` は最短一致ではなく「`{n}` を0回か1回」（Onigmo の Ruby の構文。`{n,n}?` は最短一致）。 -/
def reQuant (cs : List Char) : Option (Option ((ReNode → ReNode) × List Char)) :=
  let lazy (q : Nat × Option Nat) (r : List Char) : Option (Option ((ReNode → ReNode) × List Char)) :=
    match r with
    | '?' :: r => some (some ((fun a => .rep a q.1 q.2 false), r))
    | '+' :: r =>
      if cs.head? = some '{' then none else some (some ((fun a => .atomic (.rep a q.1 q.2 true)), r))
    | '*' :: r => if cs.head? = some '{' then none else some (some ((fun a => .rep (.rep a q.1 q.2 true) 0 none true), r))
    | _ => some (some ((fun a => .rep a q.1 q.2 true), r))
  match cs with
  | '*' :: r => lazy (0, none) r
  | '+' :: r => lazy (1, none) r
  | '?' :: r => lazy (0, some 1) r
  | '{' :: r => match reBraces r with
    | some ((n, mx), '?' :: r2) =>
      -- `{n}` の形（`,` のない数だけ）なら、`?` は0回か1回
      if (r.dropWhile reIsDigit).head? = some '}' then
        some (some ((fun a => if n = 0 then .rep a 0 (some 0) true else .rep (.rep a n (some n) true) 0 (some 1) true), r2))
      else lazy (n, mx) ('?' :: r2)
    | some (q, r) => lazy q r
    -- 回数として読めない `{` は、ただの文字
    | none => if reBraceLit r then some none else none
  | _ => some none

/-- 文字クラスの中の1つの文字（範囲の端になりうる）。`c :: cs` の頭から読む。`\u{61 62}` のように2つ以上になるものは none。 -/
def reClassChar (c : Char) (cs : List Char) : Option (Char × List Char) :=
  if c != '\\' then some (c, cs)
  else match cs with
    | [] => none
    | 'b' :: r => some (Char.ofNat 8, r)
    | d :: r =>
      if '1' ≤ d && d ≤ '7' then
        match reNumber 8 3 cs 0 0 with
        | (v, _, r) => if v < 128 then some (Char.ofNat v, r) else none
      else if d == 'x' || d == '0' || d == 'u' || d == 'c' || d == 'C' then
        match reNumEsc cs with
        | some ([e], r) => some (e, r)
        | _ => none
      else (reCharEsc d).map (·, r)

/-- 文字クラス `[...]` の中身（`[` と `^` の後ろ）を `]` まで読む。入れ子の `[…]` と `&&`、`[:alpha:]` も読む。`\d` などの
種類を範囲の端に書いたもの（Onigmo は断るか警告する）は読まない。 -/
def reClassItems : Nat → List Char → List ReItem → Option (List ReItem × List Char)
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | fuel + 1, c :: cs, acc =>
    -- 種類の後ろの `-` は、`]` の前でだけただの文字
    let set (it : ReItem) (r : List Char) : Option (List ReItem × List Char) :=
      match r with
      | '-' :: d :: _ => if d == ']' then reClassItems fuel r (it :: acc) else none
      | _ => reClassItems fuel r (it :: acc)
    if c == ']' then (if acc.isEmpty then none else some (acc.reverse, cs))
    else if c == '[' then
      match cs with
      | ':' :: r => (rePosix r).bind (fun (it, r) => set it r)
      | '^' :: r => (reClassItems fuel r []).bind (fun (its, r) =>
        -- `[a[^\D]]`・`[a[^[\D]]]`・`[[^\S[^a]]]` のような二重の否定は、CRuby の答えが集合の計算と合わないことがある
        -- （Onigmo の誤りと見られる）ので読まない
        if its.any ReItem.hasNeg then none else set (.not (.ofList its)) r)
      | r => (reClassItems fuel r []).bind (fun (its, r) => set (.ofList its) r)
    else if c == '&' ∧ cs.head? = some '&' then
      if acc.isEmpty then none
      else (reClassItems fuel (cs.drop 1) []).map (fun (its, r) => ([.and (.ofList acc) (.ofList its)], r))
    else
      let kind : Option (ReItem × List Char) := if c != '\\' then none else match cs with
        | d :: r => match reClassEsc d with
          | some it => some (it, r)
          | none => match reProp cs with
            | some x => some x
            | none => match reNumEsc cs with
              | some (e :: e2 :: es, r) => some (.ofList ((e :: e2 :: es).map .ch), r)
              | _ => none
        | [] => none
      match kind with
      | some (it, r) => set it r
      | none =>
        match reClassChar c cs with
        | none => none
        | some (a, r) =>
          match r with
          | '-' :: d :: r2 =>
            if d == ']' then reClassItems fuel ('-' :: d :: r2) (.ch a :: acc)
            else if d == '[' then none
            else match reClassChar d r2 with
              | some (b, r3) => if a ≤ b then reClassItems fuel r3 (.range a b :: acc) else none
              | none => none
          | _ => reClassItems fuel r (.ch a :: acc)

/-- 名前つきの組の名前を、閉じる記号 `close` まで読む（英字か `_` で始まり、英字・数字・`_` が続く）。読めなければ none。 -/
def reGroupName (close : Char) (cs : List Char) : Option (String × List Char) :=
  let nm := cs.takeWhile reIsWord
  match cs.drop nm.length, nm with
  | c :: r, d :: _ => if c == close && !reIsDigit d then some (String.ofList nm, r) else none
  | _, _ => none

/-- 組の名前の番号（1から）。名前つきの組がない正規表現や、ない名前は none。 -/
def reNameIdx (names : List String) (nm : String) : Option Nat :=
  (names.idxOf? nm).map (· + 1)

/-- 読み飛ばすもの: `(?#…)`（中の `\` は次の1文字も飛ばす。閉じなければ、読めない書き方として `(` から残す）と、`x` オプション
（`ext`）の空白と、`#` から行の終わりまで。`mode` は 0 が外、1 が `#` の中、2 が `(?#` の中。`back` は `(?#` から先。 -/
def reSkip (ext : Bool) : Nat → List Char → List Char → List Char
  | 0, _, '(' :: '?' :: '#' :: r => reSkip ext 2 ('(' :: '?' :: '#' :: r) r
  | 0, _, c :: r =>
    if ext && reIsSpace c then reSkip ext 0 [] r
    else if ext && c == '#' then reSkip ext 1 [] r
    else c :: r
  | 1, _, c :: r => if c == '\n' then reSkip ext 0 [] r else reSkip ext 1 [] r
  | 2, back, '\\' :: _ :: r => reSkip ext 2 back r
  | 2, back, c :: r => if c == ')' then reSkip ext 0 [] r else reSkip ext 2 back r
  | 2, back, [] => back
  | _, _, cs => cs

/-- 中に書くオプションの文字の並び（`imx` のどれかが0個以上、あれば `-` と `imx` のどれかが0個以上）を、`)` か `:` の前まで読む。
返すのは `i`・`m`・`x` のそれぞれを付けるか外すか（書いていなければ none）と、`)` か `:` から始まる残り。`imx` でない文字（`a`・`d`・`u` など）は読まない。 -/
def reOptFlags (cs : List Char) : Option ((Option Bool × Option Bool × Option Bool) × List Char) :=
  let isFlag (c : Char) := c == 'i' || c == 'm' || c == 'x'
  let on := cs.takeWhile isFlag
  let r := cs.drop on.length
  let (off, r) := match r with
    | '-' :: r => (r.takeWhile isFlag, r.drop (r.takeWhile isFlag).length)
    | r => ([], r)
  -- 後に書いた方が勝つ（`(?i-i)` は外す）
  let fl (c : Char) : Option Bool := if off.contains c then some false else if on.contains c then some true else none
  match r with
  | ')' :: _ | ':' :: _ => some ((fl 'i', fl 'm', fl 'x'), r)
  | _ => none

mutual
/-- 後読みの中に書けるもの（長さが決まる木）の長さ。組・先読み・後読み・後方参照・`\z`・`\Z`・長さの決まらない繰り返しと、
枝の長さが違う `|`（後読みのいちばん外の `|` は枝ごとに分ける）は none（Onigmo が断るものを含めて、読まない側に倒す）。 -/
def ReNode.fixLen : ReNode → Option Nat
  | .ch _ | .any | .cls _ _ => some 1
  | .bol | .eol | .bos | .wordB _ => some 0
  | .group none a | .opt _ _ a => a.fixLen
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

/-- 後読み `(?<=…)`（`neg` なら `(?<!…)`）の木: いちばん外の `|` の枝ごとに長さを決める。肯定は枝のどれか（`alt`）、
否定は枝のどれでもない（`cat`）。長さの決まらない枝があれば none。 -/
def reBehind (neg : Bool) (a : ReNode) : Option ReNode :=
  let bs := match a with
    | .alt bs => bs
    | a => [a]
  (bs.mapM (fun (b : ReNode) => b.fixLen.map (fun l => ReNode.behind neg l b))).map (fun ns => if neg then .cat ns else .alt ns)

mutual
/-- `|` で並べたもの。返すのは木と、残りの文字と、それまでに開いた組の名前の並び（名前のない組は `""`）。
`named` なら名前のない `(...)` は組にしない（Onigmo は名前つきの組があると `(...)` を数えない）。
`ext` は `x` オプション（空白と `#` からのコメントを、1つのものの前と `|`・`)` の前で読み飛ばす）。 -/
def reAlt (named ext : Bool) : Nat → List Char → List String → Option (ReNode × List Char × List String)
  | 0, _, _ => none
  | fuel + 1, cs, ns =>
    match reCat named ext fuel cs ns [] with
    | none => none
    | some (a, r, ns) =>
      match r with
      | '|' :: r =>
        match reAlt named ext fuel r ns with
        | some (.alt bs, r, ns) => some (.alt (a :: bs), r, ns)
        | some (b, r, ns) => some (.alt [a, b], r, ns)
        | none => none
      | _ => some (a, r, ns)

/-- 続けて並べたもの（`|`・`)`・終わりまで）。 -/
def reCat (named ext : Bool) : Nat → List Char → List String → List ReNode → Option (ReNode × List Char × List String)
  | 0, _, _, _ => none
  | fuel + 1, cs0, ns, acc =>
    let cs := reSkip ext 0 [] cs0
    -- `(?imx-imx)`: 囲む組の終わりまで（後ろの `|` の枝も含めて）を、そのオプションで読む（Onigmo。`/a(?i)b|c/` は `a(?i:b|c)`）
    let flagsHere : Option ((Option Bool × Option Bool × Option Bool) × List Char) := match cs with
      | '(' :: '?' :: r => match reOptFlags r with
        | some (f, ')' :: r) => some (f, r)
        | _ => none
      | _ => none
    match cs, flagsHere with
    | [], _ => some (.cat acc.reverse, [], ns)
    | '|' :: _, _ => some (.cat acc.reverse, cs, ns)
    | ')' :: _, _ => some (.cat acc.reverse, cs, ns)
    | _, some ((ic, ml, xx), r) =>
      (reAlt named (xx.getD ext) fuel r ns).map (fun (b, r, ns) => (.cat (acc.reverse ++ [.opt ic ml b]), r, ns))
    | _, none =>
      match reAtom named ext fuel cs ns with
      | none => none
      | some (a, r, ns) =>
        match reQuant (reSkip ext 0 [] r) with
        | none => none
        | some none => reCat named ext fuel r ns (a :: acc)
        | some (some (q, r)) =>
          -- 繰り返しの後ろにまた繰り返しの記号（`a**`）は読まない
          match reQuant r with
          | some none => reCat named ext fuel r ns (q a :: acc)
          | _ => none

/-- 1つのもの（繰り返しの記号の前）。 -/
def reAtom (named ext : Bool) : Nat → List Char → List String → Option (ReNode × List Char × List String)
  | 0, _, _ => none
  | fuel + 1, cs, ns =>
    -- 組を開く: 番号は開いた順（名前の並びの長さ）。同じ名前を2度使ってよい
    let open_ (nm : String) (r : List Char) : Option (ReNode × List Char × List String) :=
      let ns1 := ns ++ [nm]
      match reAlt named ext fuel r ns1 with
      | some (a, ')' :: r, ns2) => some (.group (some ns1.length) a, r, ns2)
      | _ => none
    -- 組にならない括弧の中身（`(?:…)`・先読み・後読み）。後読みの中は組を開かない
    let inner (r : List Char) (ext : Bool := ext) : Option (ReNode × List Char × List String) :=
      match reAlt named ext fuel r ns with
      | some (a, ')' :: r, ns) => some (a, r, ns)
      | _ => none
    -- `\k<名前>`・`\k'名前'`: すでに開いた名前つきの組への後方参照（同じ名前が2つ以上あれば読まない）。`\k<1>` は番号
    let kref (close : Char) (r : List Char) : Option (ReNode × List Char × List String) :=
      match reGroupName close r with
      | some (nm, r) => if ns.count nm == 1 then (reNameIdx ns nm).map (fun g => (.bref g, r, ns)) else none
      | none => match reNumber 10 3 r 0 0 with
        | (g, _, c :: r) => if c == close && 0 < g && !named then some (.bref g, r, ns) else none
        | _ => none
    match cs with
    | [] => none
    | '(' :: '?' :: '>' :: r => (inner r).map (fun (a, r, ns) => (.atomic a, r, ns))
    | '(' :: '?' :: ':' :: r => (inner r).map (fun (a, r, ns) => (.group none a, r, ns))
    | '(' :: '?' :: '=' :: r => (inner r).map (fun (a, r, ns) => (.ahead false a, r, ns))
    | '(' :: '?' :: '!' :: r => (inner r).map (fun (a, r, ns) => (.ahead true a, r, ns))
    | '(' :: '?' :: '<' :: '=' :: r =>
      (inner r).bind (fun (a, r, ns2) => if ns2.length == ns.length then (reBehind false a).map (·, r, ns2) else none)
    | '(' :: '?' :: '<' :: '!' :: r =>
      (inner r).bind (fun (a, r, ns2) => if ns2.length == ns.length then (reBehind true a).map (·, r, ns2) else none)
    | '(' :: '?' :: '<' :: r => (reGroupName '>' r).bind (fun (nm, r) => open_ nm r)
    | '(' :: '?' :: '\'' :: r => (reGroupName '\'' r).bind (fun (nm, r) => open_ nm r)
    | '(' :: '?' :: r =>
      -- `(?imx-imx:…)`: 中だけそのオプション
      match reOptFlags r with
      | some ((ic, ml, xx), ':' :: r) => (inner r (xx.getD ext)).map (fun (a, r, ns) => (.opt ic ml a, r, ns))
      | _ => none
    | '(' :: r =>
      if named then (inner r).map (fun (a, r, ns) => (.group none a, r, ns))
      else open_ "" r
    | '[' :: '^' :: r => (reClassItems (r.length + 1) r []).map (fun (its, r) => (.cls true its, r, ns))
    | '[' :: r => (reClassItems (r.length + 1) r []).map (fun (its, r) => (.cls false its, r, ns))
    | '.' :: r => some (.any, r, ns)
    | '^' :: r => some (.bol, r, ns)
    | '$' :: r => some (.eol, r, ns)
    | '\\' :: 'k' :: '<' :: r => kref '>' r
    | '\\' :: 'k' :: '\'' :: r => kref '\'' r
    | '\\' :: d :: r =>
      if d == 'A' then some (.bos, r, ns)
      else if d == 'z' then some (.eos, r, ns)
      else if d == 'Z' then some (.eosNl, r, ns)
      else if d == 'b' then some (.wordB true, r, ns)
      else if d == 'B' then some (.wordB false, r, ns)
      -- `\1`〜`\9`（後ろに数字が続かないもの）。名前つきの組のある正規表現では読まない。組の数より大きい番号は reParse が断る
      else if '1' ≤ d && d ≤ '9' then
        if named || (r.head?.map reIsDigit).getD false then none else some (.bref (d.toNat - '0'.toNat), r, ns)
      -- `\R` は改行の並び、`\X` は書記素（ASCII の文字だけなら `\r\n` か1文字。`ReProg.okOn`）
      else if d == 'R' then
        some (.atomic (.alt [.cat [.ch '\r', .ch '\n'], .cls false [.range '\n' '\r', .ch (Char.ofNat 0x85), .range (Char.ofNat 0x2028) (Char.ofNat 0x2029)]]), r, ns)
      else if d == 'X' then
        some (.atomic (.alt [.cat [.ch '\r', .ch '\n'], .opt none (some true) .any]), r, ns)
      else match reClassEsc d with
        | some it => some (.cls false [it], r, ns)
        | none => match reProp (d :: r) with
          -- `/\P{Upper}/i` は、大文字・小文字を同じに見てから否定する（文字クラスの中の `[\P{Upper}]` は否定してから）
          | some (.ctype t b, r) => some (.cls (!b) [.ctype t true], r, ns)
          | some (it, r) => some (.cls false [it], r, ns)
          | none => match reNumEsc (d :: r) with
            -- `\u{61 62}` の2つ目から先は、`\x62` か文字そのものに書き直して続きから読む（CRuby の `unescape_unicode_list`）。
            -- 後ろの繰り返しは最後の文字だけに付く
            | some (e :: es, r) => some (.ch e, es.flatMap (fun c =>
                if c.toNat < 128 then ['\\', 'x', Nat.digitChar (c.toNat / 16), Nat.digitChar (c.toNat % 16)] else [c]) ++ r, ns)
            | some ([], _) => none
            | none => (reCharEsc d).map (fun e => (.ch e, r, ns))
    | c :: r =>
      if c == '*' ∨ c == '+' ∨ c == '?' ∨ c == ')' ∨ c == '\\' then none
      else if c == '{' ∧ !reBraceLit r then none
      else some (.ch c, r, ns)
end

mutual
/-- 木の中の後方参照の番号の最大（なければ 0）。 -/
def ReNode.maxBref : ReNode → Nat
  | .bref g => g
  | .group _ a | .ahead _ a | .behind _ _ a | .rep a _ _ _ | .opt _ _ a | .atomic a => a.maxBref
  | .cat as | .alt as => reMaxBrefs as
  | _ => 0
termination_by structural n => n

def reMaxBrefs : List ReNode → Nat
  | [] => 0
  | a :: as => max a.maxBref (reMaxBrefs as)
termination_by structural as => as
end

mutual
/-- 木の中の組の番号。 -/
def ReNode.groups : ReNode → List Nat
  | .group (some g) a => g :: a.groups
  | .group none a | .ahead _ a | .behind _ _ a | .rep a _ _ _ | .opt _ _ a | .atomic a => a.groups
  | .cat as | .alt as => reGroupsAll as
  | _ => []
termination_by structural n => n

def reGroupsAll : List ReNode → List Nat
  | [] => []
  | a :: as => a.groups ++ reGroupsAll as
termination_by structural as => as
end

mutual
/-- `i` を付けて照合する部分があるか（`(?i)`）。 -/
def ReNode.optI : ReNode → Bool
  | .opt ic _ a => ic == some true || a.optI
  | .group _ a | .ahead _ a | .behind _ _ a | .rep a _ _ _ | .atomic a => a.optI
  | .cat as | .alt as => reOptIs as
  | _ => false
termination_by structural n => n

def reOptIs : List ReNode → Bool
  | [] => false
  | a :: as => a.optI || reOptIs as
termination_by structural as => as
end

/-- 項目に、大文字・小文字の写しに出てくる ASCII でない文字が入りうるか（`i` で照合できないもの）。 -/
def ReItem.cased : ReItem → Bool
  | .ch c => reCasedIn c.toNat c.toNat
  | .range a b => reCasedIn a.toNat b.toNat
  | .or a b | .and a b => a.cased || b.cased
  | .not a => a.cased
  | _ => false

mutual
/-- 木に、大文字・小文字の写しに出てくる ASCII でない文字が入りうるか。 -/
def ReNode.cased : ReNode → Bool
  | .ch c => reCasedIn c.toNat c.toNat
  | .cls _ its => its.any ReItem.cased
  | .group _ a | .ahead _ a | .behind _ _ a | .rep a _ _ _ | .opt _ _ a | .atomic a => a.cased
  | .cat as | .alt as => reCaseds as
  | _ => false
termination_by structural n => n

def reCaseds : List ReNode → Bool
  | [] => false
  | a :: as => a.cased || reCaseds as
termination_by structural as => as
end

/-- `i` を付けたとき、ASCII でない大文字と小文字で答えが変わりうるものか（`[[:upper:]]`・`[[:lower:]]` と、`\p{Lu}` など `\p{…}` だけで書ける種類）。 -/
def ReItem.caseKind : ReItem → Bool
  | .ctype t _ => match t with
    | .upper | .lower | .prop _ => true
    | _ => false
  | .or a b | .and a b => a.caseKind || b.caseKind
  | .not a => a.caseKind
  | _ => false

mutual
/-- 木の中に、`i` を付けたとき ASCII でない大文字・小文字の組を見るもの（`ReItem.caseKind` と後方参照）があるか。 -/
def ReNode.caseKind : ReNode → Bool
  | .cls _ its => its.any ReItem.caseKind
  | .bref _ => true
  | .group _ a | .ahead _ a | .behind _ _ a | .rep a _ _ _ | .opt _ _ a | .atomic a => a.caseKind
  | .cat as | .alt as => reCaseKinds as
  | _ => false
termination_by structural n => n

def reCaseKinds : List ReNode → Bool
  | [] => false
  | a :: as => a.caseKind || reCaseKinds as
termination_by structural as => as
end

/-- `i` で照合すると ASCII の文字と組になる、ASCII でない文字（`ſ` と `s`、`K`（U+212A）と `k`、`ß` と `ss` など）と、
トルコ語の `ı`・`İ`。 -/
def reFoldsToAscii (n : Nat) : Bool :=
  [0xDF, 0x130, 0x131, 0x149, 0x17F, 0x1F0, 0x1E9E, 0x212A].contains n || (0x1E96 ≤ n && n ≤ 0x1E9A) || (0xFB00 ≤ n && n ≤ 0xFB06)

/-- 正規表現の中身を読む。返すのは木と組の名前の並び（名前つきの組がなければ、組の数だけの `""`）。
名前つきの組があれば、名前のない `(...)` を組にしないで読み直す。読めない書き方と、組の数より大きい番号の後方参照は none。`ext` は `x` オプション。 -/
def reParse (src : String) (ext : Bool := false) : Option (ReNode × List String) :=
  let cs := src.toList
  let go (named : Bool) := match reAlt named ext (4 * cs.length + 8) cs [] with
    | some (n, [], ns) => if n.maxBref ≤ ns.length then some (n, ns) else none
    | _ => none
  match go false with
    | some (n, ns) => if ns.any (· != "") then go true else some (n, ns)
    | none => none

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
        if i + t.length ≤ cx.s.length ∧ (t.zip (cx.s.drop i)).all (fun (x, y) => reChEq cx.icase x y) then
          k (i + t.length) caps
        else .fail
      | _ => .fail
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
  | .group _ a | .ahead _ a | .behind _ _ a | .opt _ _ a | .atomic a => a.weight + 1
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
  /-- 対象が ASCII の文字だけのときだけ照合できるか（`\X`） -/
  asciiOnly : Bool := false
  /-- `ReNode.caseKind` -/
  caseKind : Bool := false

/-- 対象の文字の並び s で照合できるか。`i` で照合する部分があれば、中身に出てくる文字は ASCII のものか大文字・小文字のないもの
（`reCompile`）なので、s の文字は `reFoldsToAscii` でなければよい。大文字と小文字で答えが変わりうるもの（`ReNode.caseKind`）が
あれば、大文字・小文字のない文字だけ。 -/
def ReProg.okOn (p : ReProg) (s : List Char) : Bool :=
  s.all (·.toNat < 128) ||
    (!p.asciiOnly && !(p.foldsCase && s.any (fun c =>
      reFoldsToAscii c.toNat || (p.caseKind && reCasedIn c.toNat c.toNat))))

/-- 中身に `\X` があるか（`\` の後ろの1文字ずつ見る）。 -/
def reHasX : List Char → Bool
  | '\\' :: c :: r => c == 'X' || reHasX r
  | _ :: r => reHasX r
  | [] => false

/-- 中身とオプションから読む。 -/
def reCompile (src : String) (o : Int) : Option ReProg :=
  if !reOptsOk o then none
  else (reParse src (reOptHas o 2)).bind (fun (n, ns) =>
    let folds := reOptHas o 1 || n.optI
    -- Spinel は 32 個以上の組を RegexpError にする（CRuby は 32767 個まで）
    if 31 < ns.length || (folds && n.cased) then none
    else some { node := n, ng := ns.length, icase := reOptHas o 1, multi := reOptHas o 4, names := if ns.any (· != "") then ns else [],
                foldsCase := folds, asciiOnly := reHasX src.toList, caseKind := n.caseKind })

/-- 文字の並び s の位置 start から探す（`none` は決めない、`some none` は当たらない）。 -/
def ReProg.exec (p : ReProg) (s : List Char) (start : Nat) : Option (Option ReCaps) :=
  reSearch p.node p.ng ⟨s, p.icase, p.multi⟩ start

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

/-- 全体の始まりと終わり。 -/
def capWhole (caps : ReCaps) : Nat × Nat := (caps[0]?.getD none).getD (0, 0)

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
def ReProg.execBack (p : ReProg) (s : List Char) (start : Nat) : Option (Option ReCaps) :=
  reSearchBack p.node p.ng ⟨s, p.icase, p.multi⟩ (min start s.length)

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
