# ASCII でない文字の正規表現と、Onigmo の書き方の残りを読む（2026-12-25）

## 決めたこと

正規表現の意味論（`RegexOps.lean`・`Eval.lean`）を、ASCII の文字だけの照合から、Unicode の文字の並びの照合に広げる。あわせて、読まずに止まっていた
Onigmo の書き方と、Regexp・MatchData の値の操作を足す。

前は、`/é/` も `"日本" =~ /本/` も止まっていた。文字列の意味論は Unicode の文字の並びなので（2026-12-17-utf8-mutable.md）、照合の本体（`reM`）は
そのまま使える。足りなかったのは、文字の種類の表と、照合してよい文字列の条件だけだった。

### 文字の種類

CRuby 4.0.4 で測った Onigmo の決まり:

- `\w`・`\d`・`\s`・`\h` は ASCII の文字だけに当たる。`[[:alpha:]]` など・`\p{…}`・`\b`・`\R` は Unicode の文字を見る
- `\p{Punct}` は ``$+<=>^`|~`` に当たらない（`[[:punct:]]` は当たる）
- `i` を付けた `\P{Upper}` は、大文字・小文字を同じに見てから否定する。`[\P{Upper}]` は、否定してから同じに見る

表 `UnicodeCtypeData.lean` は、固定した CRuby に全部の文字を聞いて作る（`harness/unicode_ctype_tables.rb`。`make check` の `unicode-ctype-tables` が照合する）。
Unicode の版は CRuby と Spinel で同じ 17.0.0。

### `i` と ASCII でない文字

Unicode の大文字・小文字の組は1対1でない（`ß` と `ss`、`K`（U+212A）と `k`）。`i` を付けた照合は、次のときだけ決める（`reCompile`・`ReProg.okOn`）。

- 正規表現に出てくる文字が、ASCII か、大文字・小文字のない文字
- 対象の文字列に、ASCII の文字と組になる文字（`reFoldsToAscii`）がない
- `[[:upper:]]`・`[[:lower:]]`・`\p{Lu}` など、大文字と小文字で答えが変わるものか後方参照が正規表現にあれば、対象の文字列に ASCII でない大文字・小文字がない

このとき、ASCII でない文字の大文字・小文字の組は答えを変えない。範囲の外（`/é/i` など）は、意味論の対象外で止まる。

### 書き方

| 書き方 | 読み方 |
| --- | --- |
| `\u3042`・`\u{61 62}`・`\x61`・`\0`・`\101`・`\cA`・`\C-A` | その文字。`\u{61 62}` の後ろの繰り返しは最後の文字に付く |
| `[a[bc]]`・`[a-z&&[^b]]`・`[[:alpha:]]`・`\p{Han}`・`\p{^Alpha}` | 文字クラスの入れ子・共通部分・種類 |
| `(?>…)`・`a*+`・`a++`・`a?+` | 当たったら中に戻らない組 `ReNode.atomic` |
| `\R`・`\X` | 改行の並び、書記素（対象が ASCII の文字だけのとき） |
| `\k<1>`・`(?#…)`・`x` の中の改行・ただの文字の `{`・`}`・`]` | Onigmo のとおり |
| 同じ名前の組 `(?<a>x)\|(?<a>y)` | 名前は、当たった組のうち最後のものを指す（`reNameCap`） |

空に当たる繰り返し（`(a*)*`）は、Onigmo の空の検査（回の終わりに位置も組も変わっていなければ抜ける）を写して決める。必ず回す分が空に当たって、
組だけが変わる形と、回数に上限のある形は、Onigmo が中の大きさで動き方を変えるので決めない。

番号の付く組が 32 個以上ある正規表現も決めない。固定した Spinel は 31 個までで、超えると RegexpError にする（CRuby は 32767 個まで）。

### 値の操作

- Regexp のオプションに、文字コードが UTF-8 に決まった印 16（`Regexp::FIXEDENCODING`）を足す。`/é/`・`/\u00e9/`・`/a/u` が持ち、`options`・`==`・`encoding` に出る
- `inspect`・`to_s` は、表示できない ASCII の文字を `\x01` の形にする。中身に `/` かその文字があれば、`inspect` は ASCII でない文字も `\u3042` の形にする
- `byteoffset`・`bytebegin`・`byteend` は UTF-8 のバイトの位置
- Regexp・MatchData の `==`・`eql?`・`hash`・`freeze`・`Array()`、式展開と `puts` の `to_s`、`String#slice!(re)`・`slice!(re, 組)`、`Regexp.new(re)`・
  `Regexp.new(s, "ix")`。String でない値との照合は TypeError

`slice!(re, n)` で組 n が当たっていないときは、CRuby が `""`、Spinel が nil を返すので、意味論の対象外にした。

## 確かめ方

- `harness/regexp_syntax_check.rb`（`make check` の `regexp-syntax-check`）: 文字クラスの書き方 787 個を、ASCII の全部の文字と代表の 26 文字に総当たりで照合し、
  続けてランダムな正規表現と文字列で 15 個のメソッドの結果を CRuby と比べる
- `i` の条件は、ASCII でない全部の文字（U+1FFFF まで）を、対象の種類と ASCII の書き方に CRuby で照合し、`i` の有無で答えが変わらないことを1度確かめた
- `tests/programs/regexp_unicode.rb` は CRuby・Spinel・意味論の3つを比べる

## 見つけた CRuby の動き

`[a[^\D]]` は、CRuby では ASCII でない文字にも当たる（`[^\D]` だけなら当たらない）。入れ子の否定の誤りと見られるので、`[^…]` の中に `\D` がある形は読まない。

## 読まないもの

- `/é/i` のように、`i` と、大文字・小文字のある ASCII でない文字を書く形
- バイト列の文字列との照合と、`n` オプション。意味論の照合は文字の並びだけを見る
- `\G`・`(?~…)`・`(?(1)…)`・`\g<…>`・`\K`、後読みの中の組、ASCII でない文字列への `\X`
- 正しくない正規表現の RegexpError（意味論の対象外で止まる）
- Regexp・MatchData を Hash のキーにする形
