# 文字の集合・置き換え・数の読み取りの String のメソッドと、書き換える `!` のメソッド（2026-12-12）

ユーザーの方針（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」）の続き。
String の問い合わせ（docs/decisions/2026-12-11-string-queries.md）で「入れなかったもの」に挙げた、配列を返すもの・文字の集合を引数にとるもの・
書き換える `!` のメソッド・`hex`・`oct` を足す。範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。
正規表現を使うもの・エンコーディングにかかわるもの・ブロックをとるもの（`each_byte`・`each_line`・ブロックつきの `gsub` など）は入れない。

## 足すもの

| メソッド | 値 | CRuby 4.0.4 |
| --- | --- | --- |
| `count(set, ...)`・`delete(set, ...)`・`squeeze(set, ...)` | 集合に入る文字の数・を除いたもの・の続きを1文字に。集合を並べると共通部分 | `tr_setup_table` ほか |
| `strip(set, ...)`・`lstrip(set, ...)`・`rstrip(set, ...)` | 集合に入る文字を前後・先頭・末尾から取り除く（4.0 で足された引数。空白は取らない） | |
| `tr(src, repl)`・`tr_s(src, repl)` | src の文字を repl の同じ位置の文字に（repl が短ければ最後の文字をくり返す、`^` で始まる src は補集合を repl の最後の文字に、repl が空なら `delete`）。`tr_s` は写した文字の続きを1文字に | `tr_trans` |
| `sub(t, r)`・`gsub(t, r)` | 文字列の t を最初の1つ・みな r に（t が空なら先頭・各文字の前後に） | `rb_str_sub_bang`・`str_gsub` |
| `scan(t)`・`partition(t)`・`rpartition(t)` | t が重ならずに現れる数だけの t の配列・最初・最後の t で3つに分けた配列 | |
| `match?(t)` | t を含むか（String の t は正規表現にされるので、正規表現で特別な文字を含む t は対象外） | |
| `byteindex`・`byterindex`・`byteslice(i)`・`byteslice(i, len)` | ASCII なので `index`・`rindex`・`s[i]`・`s[i, len]` と同じ | |
| `s[i, len]`・`slice(i, len)` | i から len 文字（i は負なら末尾から、外か len が負なら nil。i が長さちょうどなら `""`） | `rb_str_substr` |
| `hex`・`oct`・`to_i(base)` | 先頭の空白・符号・接頭辞（`0x`・`0b`・`0o`・`0d`）を読み、数字の間の `_` は1つずつ。読めなければ 0。`oct` と `to_i(0)` は接頭辞で基数を決める（`0` で始まれば 8、ほかは `oct` は 8・`to_i(0)` は 10）。基数が 0・2〜36 でなければ ArgumentError | bignum.c の `rb_int_parse_cstr` |
| `sum`・`sum(bits)` | 文字の番号の和を 2^bits（既定は 16）で割った余り。bits が 0 以下なら和 | `rb_str_sum` |
| `bytes`・`codepoints`・`lines` | 文字の番号の配列・`\n` の後ろで分けた配列（引数なしだけ） | |
| `strip!`・`lstrip!`・`rstrip!`・`chomp!`・`chop!`・`capitalize!`・`swapcase!`・`squeeze!`・`delete_prefix!`・`delete_suffix!`・`delete!` | `!` のないメソッドの結果に書き換える。変わらなければ書き換えずに nil、変われば自分 | |
| `tr!`・`tr_s!` | src の集合に入る文字が1つでもあれば書き換えて自分（写して同じ中身になっても自分）、なければ nil。repl が空なら `delete!` と同じ | `tr_trans` の `modify` |
| `sub!`・`gsub!` | t が見つからなければ nil、見つかれば置き換えて自分（置き換えて同じ中身になっても自分） | |
| `reverse!`・`succ!`・`next!` | いつも自分 | |
| `slice!(t)`・`slice!(i)` | 取り出した部分を除いて、取り出した部分を返す（なければ nil） | |

`\` を含む集合の指定と `tr` の引数（エスケープ）、`\` を含む `sub`・`gsub` の置き換え（`\0`・`\&` などの後方参照）は意味論の対象外。
ASCII でない文字列も対象外（意味論の文字列は ASCII だけを扱う）。誤った範囲（`"c-a"`）は ArgumentError（メッセージは CRuby のもの）。
Spinel モードで int64 に収まらない `hex`・`oct`・`to_i(base)`・`sum` の値は対象外（Spinel の振る舞いを確かめていないので決めない）。

## 意味論に入れる場所

- 文字の並びの上の関数は新しいファイル `StrEditOps.lean`（集合の読み取り `trExpand`・`parseSel`・`selsMem`、`charsTr`・`charsTrSqueeze`、
  `splitOn`・`charsGsub`・`charsScan`、`charsLines`、`parseInum`、`charsSlice2`）
- 値を返すものは `strSendMore`（`strQueryNames` に名前を足した）。Spinel モードで int64 を見る `hex`・`oct`・`to_i(base)`・`sum` は
  モードを受け取る新しい `strNumSend`（`strNumNames`）で、`evalSendMore` の String の場合から呼ぶ
- 配列を作るもの（`strArrNames`）は `strAllocO`。`dispatchO`・`strSendO` の「配列を作る String のメソッドか」の分かれ目に `strArrNames` を足した。
  `dispatchO_str`・`dispatch_str` の前提に `strArrNames.contains f = false`（省略すれば `decide`）を足し、`simp` と `rubym` が表を開くように
  `strArrNames` に属性をつけ、`simp only` 用の手続き `reduceStrArrNames` を StrLitSimp.lean に足した
- 書き換えるものは `strOwnO`（`strOwnNames` に名前を足した）。`!` のないメソッドを呼んで比べる `strBangO` と、`strSliceBangO`
- いつも新しい String を返すもの（`delete`・`tr`・`tr_s`・`sub`・`gsub`・`byteslice`）は `strFreshNames` に、新しい String を並べた配列を
  返すもの（`lines`・`partition`・`rpartition`・`scan`）は `strElems`（`%fresh`）に足した。`harness/fresh_strings.rb` も同じ
- `builtinMethodNames` の String と `harness/ast.rb` の `SENDS`・`OPEN_CLASSES` に同じ名前を足した

## Spinel との差

試した範囲（harness/str_edit_check.rb の呼び出しと tests/programs/string_edits.rb）で、Spinel が CRuby と違ったのは次の4つ。

- `tr`・`tr_s` の src に同じ文字が2度あると、CRuby は最後に現れる位置の repl の文字にし、Spinel は最初の位置の文字にする
  （`"a".tr("aa", "xy")` が CRuby は `"y"`、Spinel は `"x"`）。意味論は CRuby に合わせ、回帰は tests/programs/string_tr_dup_spinel_bugs.rb、
  下書きは非公開 Artifact の reports/2026-12-12-str-tr-dup-src.md
- 空の String の `delete`・`tr`・`tr_s`（と `!` 版）で、CRuby は引数を読まずに `""`・nil を返し、Spinel は誤った範囲を ArgumentError にする。
  意味論は CRuby に合わせ、回帰は tests/programs/string_tr_empty_spinel_bugs.rb、下書きは同じ reports/2026-12-12-str-tr-dup-src.md
- `tr!`・`tr_s!` で、src の集合に入る文字をみな同じ文字に写したとき、CRuby は自分を返し、Spinel は nil を返す
  （`(+"ab").tr!("b", "b")`）。回帰は tests/programs/string_tr_empty_spinel_bugs.rb、下書きは同じ。差分テストは `tr!`・`tr_s!` の値を出さない
- 誤った範囲の ArgumentError のメッセージが違う（CRuby は `invalid range "c-a" in string transliteration`、Spinel は
  `invalid range in string transliteration`）。差分テストはメッセージを比べないので、意味論は CRuby のメッセージにした

凍結した定理の主張は変えていない。
