# String と Symbol の問い合わせと新しい String を返すメソッド（2026-12-11）

ユーザーの方針（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」）の4本目。
Integer（docs/decisions/2026-12-11-int-queries.md・2026-12-11-int-bits.md）と Float（2026-12-11-float-queries.md）に続いて、
対応状況の一覧（docs/coverage/features.md）でいちばん割合の低い String（21.9%）と、同じ名前を持つ Symbol のメソッドを足す。
選んだのは、ヒープに置くもの（配列）を作らず、文字の並びの上の関数で書けて、Spinel が CRuby と同じ結果を返すもの。
範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。

## 足すもの（String）

| メソッド | 値 | CRuby 4.0.4 |
| --- | --- | --- |
| `strip`・`lstrip`・`rstrip` | 前後・先頭・末尾の NUL と空白（`\t\n\v\f\r` と ` `）を取り除く（4.0.4 は両端とも NUL を取る） | `rb_str_strip` ほか |
| `chomp`・`chomp(t)` | 末尾の `\r\n`・`\n`・`\r` を1つ取る。t が `"\n"` なら同じ、`""` なら末尾の `\n`・`\r\n` をあるだけ取る、ほかは t で終われば取る | `rb_str_chomp` |
| `chop` | 最後の文字を取る（`\r\n` なら2文字） | `rb_str_chop` |
| `capitalize`・`swapcase` | 先頭を大文字・残りを小文字に、大文字と小文字を入れ替える | `rb_str_capitalize` ほか |
| `squeeze` | 同じ文字の続きを1文字に（引数なしだけ） | `rb_str_squeeze` |
| `chr`・`to_str`・`intern` | 先頭の1文字（空なら `""`）・自分・Symbol | |
| `bytesize`・`getbyte(i)`・`ascii_only?` | 長さ・i 番目の文字の番号（負は末尾から、外なら nil）・常に true（ASCII だけを扱うため） | |
| `slice(i)`・`[t]`・`slice(t)` | `s[i]` と同じ・t を含めば t（新しい String）、なければ nil | `rb_str_aref` |
| `ljust`・`rjust`・`center` | 幅 w まで詰め物（省略すれば `" "`）をくり返して詰める。`center` は左に半分の切り捨て。空の詰め物は ArgumentError | `rb_str_justify` |
| `eql?`・`===` | 同じ中身の String か（String でない数・nil・真偽値・Symbol は false） | |
| `casecmp`・`casecmp?` | ASCII の大文字を小文字にして比べた -1・0・1 と、等しいか（String でない数などは nil） | `str_casecmp` |
| `start_with?`・`end_with?` | 引数のどれかで始まる・終わるか（引数なしは false） | |
| `delete_prefix`・`delete_suffix` | t で始まる・終われば取る | |
| `index(t, pos)`・`rindex(t, pos)` | t が始まる最初・最後の位置。pos は負なら末尾から数え、`index` は外なら nil、`rindex` は長さを越えれば長さに | `rb_str_index_m` ほか |
| `between?`・`clamp` | 辞書順（`<=>` と同じ `charsCmp`）で比べる。`clamp` の min が max より後なら ArgumentError | Comparable |

## 足すもの（Symbol）

`upcase`・`downcase`・`capitalize`・`swapcase`・`succ`・`next`（結果は Symbol）、`empty?`、`name`・`id2name`（String）、
`start_with?`・`end_with?`・`[]`・`slice`（名前の String で）、`===`（同じ Symbol か）、`casecmp`・`casecmp?`（相手が Symbol でなければ nil）、
`between?`・`clamp`（Symbol どうし）。

## 意味論に入れる場所

`Eval.lean` に `strSendMore`・`symSendMore` を足し、`evalSendMore` の String と Symbol の場合から呼ぶ（`intSendMore`・`floatSendMore` と同じ形で、
`evalSend` の場合の並びには足していない）。扱う名前の表 `strQueryNames`・`symQueryNames` にない名前は、これまでどおり `evalUnary` に渡す
（`"a".+@` などの既存の `rfl` の等式を崩さないため）。文字の並びの上の関数は新しいファイル `StrQueryOps.lean` に置いた。

- レシーバか String の引数が ASCII でなければ意味論の対象外（意味論の文字列は ASCII だけを扱う。`upcase` と同じ）
- String でない引数は、CRuby が TypeError にするものも意味論の対象外にした。書き換えできる String（`.ref`）の引数は `evalSend` まで読まれずに
  届くことがあり、TypeError と決めつけられないため。`eql?`・`===`・`casecmp`・`casecmp?` の数・nil・真偽値・Symbol の引数だけは値を決めた
- `builtinMethodNames` の String に同じ名前を足したので、組み込みのクラスを開いてこの名前のメソッドを定義し直すことはできない
  （tests/programs で定義し直しているものはない）
- いつも新しい String を返すもの（`strip` から `delete_suffix` まで。`slice`・`[]` と、自分か引数を返す `to_str`・`clamp` は除く）は
  `strFreshNames` と `harness/fresh_strings.rb` の `FRESH_CALLS` に足した。String を書き換えるプログラムで、結果を書き換えできる
- `harness/ast.rb` の `SENDS` と `OPEN_CLASSES` に同じ名前を足した（`index` は Array の分で、`between?`・`clamp` は Comparable の分で読んでいたが、
  組み込みの値には読まなかった）

## 入れなかったもの

配列を返すもの（`bytes`・`codepoints`・`lines`・`partition`・`rpartition`・`scan`）、文字の集合を引数にとるもの（`count`・`delete`・`squeeze(set)`・`tr`）、
書き換える `!` のメソッド、`hex`・`oct`、正規表現を使うもの、エンコーディングにかかわるもの。

## Spinel との差

試した範囲（harness/str_query_check.rb の 300 個の呼び出しと tests/programs/string_queries_all.rb）では、Spinel は CRuby と同じ値と例外を返した。

凍結した定理の主張は変えていない。
