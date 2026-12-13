/-!
# 正規表現の読み取りと照合

docs/decisions/2026-12-13-regexp.md。Regexp のリテラルの中身（ASCII）を木（`ReNode`）に読み、文字の並びの上で
後戻りしながら照合する。CRuby の正規表現エンジン（Onigmo）の、ここで扱う書き方での振る舞い（左から順に試し、
`*`・`+`・`?`・`{n,m}` は長い方から、`*?` などは短い方から、`|` は左から）を写した。
扱う書き方: 文字、`.`、`[...]`（範囲・否定・`\d\w\s\h` とその否定）、`\d\D\w\W\s\S\h\H`、`^ $ \A \z \Z \b \B`、
`(...)`・`(?:...)`、`|`、`* + ? {n} {n,} {n,m} {,m}` とその `?` つき（短い方から）。オプションは `i`（ASCII の大文字・小文字を
同じに見る）と `m`（`.` が改行にも当たる）。ほかの書き方（後方参照・名前つきの組・先読み・`x` オプションなど）は読まない（`none`）。

照合は fuel つきで、fuel が切れたときと、`*` などの繰り返しの1回が空に当たったとき（Onigmo は空の繰り返しを特別に扱う）は
「決めない」（`MRes.stuck`、評価器は意味論の対象外にする）。評価器（`Eval.lean` の `reStrSend` ほか）が使う。
-/

namespace SpinelSem

/-- 文字クラスの項目。`digit b` などの `b` は肯定（`\d`）か否定（`\D`）か。 -/
inductive ReItem where
  | ch : Char → ReItem
  | range : Char → Char → ReItem
  | digit : Bool → ReItem
  | word : Bool → ReItem
  | space : Bool → ReItem
  | hex : Bool → ReItem
  deriving Repr, DecidableEq, Inhabited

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

/-- 項目 `it` に文字 `c` が当たるか（大文字・小文字を区別する）。 -/
def ReItem.hit (c : Char) : ReItem → Bool
  | .ch d => c == d
  | .range a b => a ≤ c && c ≤ b
  | .digit b => reIsDigit c == b
  | .word b => reIsWord c == b
  | .space b => reIsSpace c == b
  | .hex b => reIsHex c == b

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

/-- `\` の後ろの1文字が表す文字（`\n` などと、記号そのもの）。英字・数字でほかのものは読まない。 -/
def reCharEsc (c : Char) : Option Char :=
  if c == 'n' then some '\n' else if c == 't' then some '\t' else if c == 'r' then some '\r'
  else if c == 'f' then some (Char.ofNat 12) else if c == 'v' then some (Char.ofNat 11)
  else if c == 'e' then some (Char.ofNat 27) else if c == 'a' then some (Char.ofNat 7)
  else if reIsWord c then none
  else if c.toNat < 32 ∨ 127 ≤ c.toNat then none
  else some c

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

/-- 繰り返しの記号を読む。`+` の後ろの `+`（長さを決めたら戻らない）は読まない。 -/
def reQuant (cs : List Char) : Option (Option ((Nat × Option Nat) × Bool × List Char)) :=
  let lazy (q : Nat × Option Nat) (r : List Char) : Option (Option ((Nat × Option Nat) × Bool × List Char)) :=
    match r with
    | '?' :: r => some (some (q, false, r))
    | '+' :: _ => none
    | _ => some (some (q, true, r))
  match cs with
  | '*' :: r => lazy (0, none) r
  | '+' :: r => lazy (1, none) r
  | '?' :: r => lazy (0, some 1) r
  | '{' :: r => match reBraces r with
    | some (q, r) => lazy q r
    | none => none
  | _ => some none

/-- 文字クラス `[...]` の中身（`[` と `^` の後ろ）を `]` まで読む。入れ子・`&&`・POSIX の `[:alpha:]` は読まない。 -/
def reClassItems : Nat → List Char → List ReItem → Option (List ReItem × List Char)
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | fuel + 1, c :: cs, acc =>
    if c == ']' then (if acc.isEmpty then none else some (acc.reverse, cs))
    else if c == '[' then none
    else if c == '&' ∧ cs.head? = some '&' then none
    else
      -- 1つの文字（範囲の端になりうる）か、`\d` などの項目
      let one : Option (Sum Char ReItem × List Char) :=
        if c == '\\' then
          match cs with
          | d :: r => match reClassEsc d with
            | some it => some (.inr it, r)
            | none => (reCharEsc d).map (fun e => (.inl e, r))
          | [] => none
        else some (.inl c, cs)
      match one with
      | none => none
      | some (.inr it, r) => reClassItems fuel r (it :: acc)
      | some (.inl a, r) =>
        match r with
        | '-' :: d :: r2 =>
          if d == ']' then reClassItems fuel ('-' :: r) (.ch a :: acc)
          else
            let hi : Option (Char × List Char) :=
              if d == '\\' then
                match r2 with
                | e :: r3 => if (reClassEsc e).isSome then none else (reCharEsc e).map (·, r3)
                | [] => none
              else if d == '[' then none else some (d, r2)
            match hi with
            | some (b, r3) => if a ≤ b then reClassItems fuel r3 (.range a b :: acc) else none
            | none => none
        | _ => reClassItems fuel r (.ch a :: acc)

mutual
/-- `|` で並べたもの。返すのは木と、残りの文字と、それまでに開いた組の数。 -/
def reAlt : Nat → List Char → Nat → Option (ReNode × List Char × Nat)
  | 0, _, _ => none
  | fuel + 1, cs, ng =>
    match reCat fuel cs ng [] with
    | none => none
    | some (a, r, ng) =>
      match r with
      | '|' :: r =>
        match reAlt fuel r ng with
        | some (.alt bs, r, ng) => some (.alt (a :: bs), r, ng)
        | some (b, r, ng) => some (.alt [a, b], r, ng)
        | none => none
      | _ => some (a, r, ng)

/-- 続けて並べたもの（`|`・`)`・終わりまで）。 -/
def reCat : Nat → List Char → Nat → List ReNode → Option (ReNode × List Char × Nat)
  | 0, _, _, _ => none
  | fuel + 1, cs, ng, acc =>
    match cs with
    | [] => some (.cat acc.reverse, [], ng)
    | '|' :: _ => some (.cat acc.reverse, cs, ng)
    | ')' :: _ => some (.cat acc.reverse, cs, ng)
    | _ =>
      match reAtom fuel cs ng with
      | none => none
      | some (a, r, ng) =>
        match reQuant r with
        | none => none
        | some none => reCat fuel r ng (a :: acc)
        | some (some ((m, mx), g, r)) =>
          -- 繰り返しの後ろにまた繰り返しの記号（`a**`）は読まない
          match reQuant r with
          | some none => reCat fuel r ng (.rep a m mx g :: acc)
          | _ => none

/-- 1つのもの（繰り返しの記号の前）。 -/
def reAtom : Nat → List Char → Nat → Option (ReNode × List Char × Nat)
  | 0, _, _ => none
  | fuel + 1, cs, ng =>
    match cs with
    | [] => none
    | '(' :: '?' :: ':' :: r =>
      match reAlt fuel r ng with
      | some (a, ')' :: r, ng) => some (.group none a, r, ng)
      | _ => none
    | '(' :: '?' :: _ => none
    | '(' :: r =>
      match reAlt fuel r (ng + 1) with
      | some (a, ')' :: r, ng2) => some (.group (some (ng + 1)) a, r, ng2)
      | _ => none
    | '[' :: '^' :: r => (reClassItems (r.length + 1) r []).map (fun (its, r) => (.cls true its, r, ng))
    | '[' :: r => (reClassItems (r.length + 1) r []).map (fun (its, r) => (.cls false its, r, ng))
    | '.' :: r => some (.any, r, ng)
    | '^' :: r => some (.bol, r, ng)
    | '$' :: r => some (.eol, r, ng)
    | '\\' :: d :: r =>
      if d == 'A' then some (.bos, r, ng)
      else if d == 'z' then some (.eos, r, ng)
      else if d == 'Z' then some (.eosNl, r, ng)
      else if d == 'b' then some (.wordB true, r, ng)
      else if d == 'B' then some (.wordB false, r, ng)
      else match reClassEsc d with
        | some it => some (.cls false [it], r, ng)
        | none => (reCharEsc d).map (fun e => (.ch e, r, ng))
    | c :: r =>
      if c == '*' ∨ c == '+' ∨ c == '?' ∨ c == '{' ∨ c == '}' ∨ c == ']' ∨ c == ')' ∨ c == '\\' then none
      else some (.ch c, r, ng)
end

/-- 正規表現の中身を読む。返すのは木と組の数。印字できる ASCII（空白から `~` まで）でない文字を含むものと、
読めない書き方は none。 -/
def reParse (src : String) : Option (ReNode × Nat) :=
  let cs := src.toList
  if !cs.all (fun c => 32 ≤ c.toNat && c.toNat < 127) then none
  else
    match reAlt (4 * cs.length + 8) cs 0 with
    | some (n, [], ng) => some (n, ng)
    | _ => none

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

/-- 位置 i の前後が単語の境目か。 -/
def reAtWordB (s : List Char) (i : Nat) : Bool :=
  let before := match i with
    | 0 => false
    | j + 1 => (s[j]?.map reIsWord).getD false
  let after := (s[i]?.map reIsWord).getD false
  before != after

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
    | .rep a m mx g =>
      match m with
      | m + 1 => reM cx fuel a i caps (fun j c => reM cx fuel (.rep a m (mx.map (· - 1)) g) j c k)
      | 0 =>
        if mx == some 0 then k i caps
        else
          let more := fun (_ : Unit) =>
            reM cx fuel a i caps (fun j c => if j == i then .stuck else reM cx fuel (.rep a 0 (mx.map (· - 1)) g) j c k)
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
  | .group _ a => a.weight + 1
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

/-- オプションの数（`Regexp::IGNORECASE` = 1、`EXTENDED` = 2、`MULTILINE` = 4）のうち、扱うもの。 -/
def reOptsOk (o : Int) : Bool := o == 0 || o == 1 || o == 4 || o == 5

/-- 読んだ正規表現: 木・組の数・`i`・`m`。 -/
structure ReProg where
  node : ReNode
  ng : Nat
  icase : Bool
  multi : Bool

/-- 中身とオプションから読む。 -/
def reCompile (src : String) (o : Int) : Option ReProg :=
  if !reOptsOk o then none
  else (reParse src).map (fun (n, ng) => ⟨n, ng, o == 1 || o == 5, o == 4 || o == 5⟩)

/-- 文字の並び s の位置 start から探す（`none` は決めない、`some none` は当たらない）。 -/
def ReProg.exec (p : ReProg) (s : List Char) (start : Nat) : Option (Option ReCaps) :=
  reSearch p.node p.ng ⟨s, p.icase, p.multi⟩ start

/-- 組 g の部分（当たっていなければ none）。 -/
def capStr (s : List Char) (caps : ReCaps) (g : Nat) : Option (List Char) :=
  match caps[g]? with
  | some (some (b, e)) => some ((s.drop b).take (e - b))
  | _ => none

/-- 全体の始まりと終わり。 -/
def capWhole (caps : ReCaps) : Nat × Nat := (caps[0]?.getD none).getD (0, 0)

/-- 置き換えの文字列（`sub`・`gsub` の2つ目の引数）の `\0`〜`\9`・`\&`・`` \` ``・`\'`・`\\` を、当たったところで埋める
（CRuby の `rb_reg_regsub`）。`\k`（名前つきの組）と `\+` は扱わない（none）。ほかの `\c` はそのまま。 -/
def reSubst (s : List Char) (caps : ReCaps) : List Char → Option (List Char)
  | [] => some []
  | '\\' :: c :: r =>
    let rest := reSubst s caps r
    let (b, e) := capWhole caps
    if reIsDigit c then
      let g := c.toNat - '0'.toNat
      rest.map (fun t => (capStr s caps g).getD [] ++ t)
    else if c == '&' then rest.map (fun t => (capStr s caps 0).getD [] ++ t)
    else if c == '`' then rest.map (fun t => s.take b ++ t)
    else if c == '\'' then rest.map (fun t => s.drop e ++ t)
    else if c == '\\' then rest.map (fun t => '\\' :: t)
    else if c == 'k' || c == '+' then none
    else rest.map (fun t => '\\' :: c :: t)
  | c :: r => (reSubst s caps r).map (c :: ·)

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

/-- `gsub` の組み立て: 前の終わり `off` から次の当たりまでをそのまま、当たったところを `rep` で置き換える（CRuby の `str_gsub`）。 -/
def reGsubPieces (s : List Char) (rep : ReCaps → Option (List Char)) : Nat → List ReCaps → Option (List Char)
  | off, [] => some (s.drop off)
  | off, caps :: cs =>
    let (b, e) := capWhole caps
    match rep caps with
    | none => none
    | some t =>
      if b == e then
        -- 空に当たったら、その後ろの1文字を写して進める（末尾なら終わり）
        if s.length ≤ e then some ((s.drop off).take (b - off) ++ t)
        else (reGsubPieces s rep (e + 1) cs).map (fun r => (s.drop off).take (b - off) ++ t ++ (s.drop e).take 1 ++ r)
      else (reGsubPieces s rep e cs).map (fun r => (s.drop off).take (b - off) ++ t ++ r)

/-- `s.gsub(re, t)`。 -/
def reGsub (p : ReProg) (s t : List Char) : Option (List Char) :=
  (reAll p s).bind (reGsubPieces s (fun caps => reSubst s caps t) 0)

/-- `s.sub(re, t)`。 -/
def reSub (p : ReProg) (s t : List Char) : Option (List Char) :=
  match p.exec s 0 with
  | none => none
  | some none => some s
  | some (some caps) =>
    let (b, e) := capWhole caps
    (reSubst s caps t).map (fun r => s.take b ++ r ++ s.drop e)

/-- `split(re)` の区切り（CRuby の `rb_str_split_m` の正規表現の場合、limit なし）。`beg` はまだ出していない部分の始まり、
`start` は探し始め、`lastNull` は前に空に当たって1文字進めたか。返すのは出す部分（後ろの空の部分を消す前）。 -/
def reSplitFrom (p : ReProg) (s : List Char) : Nat → Nat → Nat → Bool → Option (List (List Char))
  | 0, _, _, _ => none
  | fuel + 1, beg, start, lastNull =>
    let tail := if s.length > beg then [s.drop beg] else []
    match p.exec s start with
    | none => none
    | some none => some tail
    | some (some caps) =>
      let (b, e) := capWhole caps
      let groups := (List.range p.ng).filterMap (fun g => capStr s caps (g + 1))
      if start == b ∧ b == e then
        if s.isEmpty then some [[]]
        else if lastNull then
          ((reSplitFrom p s fuel start start false).map (fun r => (s.drop beg).take 1 :: groups ++ r))
        else reSplitFrom p s fuel beg (start + 1) true
      else
        (reSplitFrom p s fuel e e false).map (fun r => (s.drop beg).take (b - beg) :: groups ++ r)

/-- 後ろの空の部分を消す。 -/
def dropTrailingEmpty (xs : List (List Char)) : List (List Char) :=
  (xs.reverse.dropWhile (·.isEmpty)).reverse

/-- `s.split(re)`。 -/
def reSplit (p : ReProg) (s : List Char) : Option (List (List Char)) :=
  (reSplitFrom p s (2 * s.length + 4) 0 0 false).map dropTrailingEmpty

end SpinelSem
