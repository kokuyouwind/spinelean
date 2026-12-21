# UTF-8 の中身の StringIO と、StringIO・String#to_c の残り（2026-12-20）

ユーザーの方針（対応範囲を広げるスレッドは、`docs/coverage/features.md` の「未」「一部」から選ぶ。2026-12-11）と、「実装範囲はおすすめで進めてよい」
（2026-12-02）に沿って、文字列系のクラスの残りを広げた。基準は CRuby 4.0.4（ext/stringio・complex.c）と Spinel 2026.10.25（lib/sp_cold.c）。
Value・HeapObj・Expr に構成子は足していない。評価の規則（`eval`）も変えていない。変えたのは StringIO の表（`sioMethods`・`sioTable`）、
Lazy を作る受け手の検査、String#to_c の Spinel モードの条件。

## StringIO の中身に UTF-8 を許す

前は中身が ASCII だけのときだけ読み書きした（docs/decisions/2026-12-17-stringio.md）。String がバイト列とエンコーディングを持つようになった
（docs/decisions/2026-12-19-byte-strings.md）ので、位置をバイトで数える StringIO を UTF-8 の中身でも書けるようにした。

- 中身の長さは `bytesize`、読むのは `@s.byteslice(pos, n)`。中身は ASCII だけか正しい UTF-8 の String のとき（`sioUtf8E`。壊れた UTF-8・
  ASCII-8BIT の中身は意味論の対象外）
- `getc`・`readchar`・`each_char` は位置から始まる正しい UTF-8 の1文字（`rb_enc_mbclen`。1〜4 バイトを順に試す `sioCharE`）
- `gets(sep)` は位置から後ろを文字で探す。正しい UTF-8 では、バイトで探しても文字の境目でしか当たらない（区切りも正しい UTF-8）
- `read(n)`（`read(0)` も）は中身によらず `b` で ASCII-8BIT にする（CRuby の `strio_read` と同じ）。はじめは ASCII だけの結果を `.str` のままにして
  いたが、`"\0"` のような制御文字の `inspect` が `\u0000` になり CRuby の `\x00` と違う（レビューの指摘）ので、いつも ASCII-8BIT にした。ASCII-8BIT の
  String と `.str` の `+`・`==` は意味論の対象外なので、そう使うプログラムは対象外になる。前の決定の「ここだけ CRuby と違いうる」はこれでなくなった。
  その結果を出せるように、`puts`・`print` と StringIO の `write`・`print`・`puts`・`<<` は ASCII-8BIT の String を、中身が正しい UTF-8 ならそのバイトのまま出す
  （StringIO は複製を UTF-8 として読んで書く。CRuby の `strio_write` も変換できないときはバイトのまま足す）。`to_s` と式展開は
  ASCII だけのときに限る（ASCII 以外の ASCII-8BIT を UTF-8 の文字列に埋めると CRuby は Encoding::CompatibilityError）
- 書くのは、書くものが ASCII だけか正しい UTF-8 で、書く位置と書いた後ろが文字の境目のときだけ。ほかは中身が壊れた UTF-8 になるので意味論の対象外。
  `truncate` も文字の境目のときだけ

### 文字の途中から読む操作は意味論の対象外

`read(n)`・`getbyte`・`seek`・`pos=` で位置が文字の途中になったあと、文字で読む操作（`gets`・`read`・`getc`・`each_line`・`readlines` と
Enumerable のメソッド）は意味論の対象外にした。CRuby 4.0.4 の StringIO は、中身の String が覚えている「正しい UTF-8」の印（coderange）を
切り出したものにも写すので、壊れた UTF-8 の値が `valid_encoding?` で true になり、`size` も別の数え方になる（`"aééb"` を2バイト目から `gets`
すると `size` が 2、同じバイトの `force_encoding` は 3）。Spinel はまた別の数（4）を返す。CRuby のこの振る舞いはバイト列の String
（`HeapObj.byteStr`）では表せないので、写さずに対象外にする。`read(n)`（ASCII-8BIT はどのバイトも正しい）と `getbyte` は文字の途中でも読める。

## StringIO の残り

- `seek(off, whence)`（`strio_seek`）: whence が 0（か nil）・1・2。`off` を先に調べ、閉じていれば IOError（意味論の対象外）、whence が Symbol なら
  TypeError（IO と違い StringIO は `:CUR` などを受けない）、ほかの Integer は Errno::EINVAL（意味論の対象外）。引数1つの `seek` も閉じた StringIO では
  意味論の対象外にした（前は位置を変えていた。CRuby は IOError）
- `grep`・`grep_v`（ブロックつきも）: Struct・Set と同じ `enumGrepM`
- `lazy`: Lazy を作る受け手に StringIO を足した（`each` で1行ずつ読むので、`first(n)` は読んだ行の分だけ位置を進める。CRuby と同じ）。外部イテレータ（`eager` の `next`・`peek`）は、回し直すたびにいまの位置から読むので覚えた番号の値とずれる。Lazy の段は作った所で使い切るので外部イテレータになるのはブロックなしの `eager` だけ。StringIO の上の Lazy の段をたどる内部メソッド `%lazy_sio` で見つけて、その `eager` を意味論の対象外にした

## String#to_c の Spinel モード

前は Spinel モードでは数字・符号・`i`・空白だけの文字列に限っていた（Spinel の `sp_str_to_c` は `_`・`I`・`j`・小数・分数を CRuby と違って読む。
docs/decisions/2026-12-16-string-to-c-sub-block.md）。その並びの後ろが、終わりか、どちらの読み方でも数を続けない文字（`_ . / e E I j J @` でない）なら、
CRuby の `parse_comp` も Spinel も前から読んでその手前で止まるので、並びだけの文字列と同じ値になる（`strToCSpinelOk`）。`"hello".to_c`・`"1x".to_c`
などが Spinel モードでも決まる。補題 `strToCSpinelOk_of_all`（前の条件を含む）と `strNumSend_to_c_spinel`（その条件で Spinel モードの値は
CRuby モードと同じ）。数字・符号・`i`・空白と上の文字を混ぜた 400 個のランダムな文字列で、対象内の 151 個が CRuby・Spinel と一致した。

## 見送ったもの

- 書き換えできる String のブロックつき `scan`・`split`・`sub!`・`unpack` と、ブロックなしの `gsub` の Enumerator の `to_a`: CRuby の `str_mod_check` は
  ポインタと長さで書き換えを見るので、伸ばして戻すと中身が同じでも RuntimeError になる。ヒープに書き換えの回数がない意味論では写せない
  （docs/decisions/2026-12-16-string-to-c-sub-block.md と同じ理由）。書き換えの回数をヒープに持たせるのは意味論の根っこを変えるので別の段階にする
- `String#encoding` の ASCII だけの String: CRuby では作り方で UTF-8 と US-ASCII に分かれる（`1.to_s` は US-ASCII）が、意味論の `.str` は作り方を持たない
- 正規表現を ASCII でない文字を含む String に当てる `grep(/re/)`: 意味論の正規表現が ASCII だけなので対象外のまま

## Spinel との差（下書き）

- `StringIO#read(n)` が ASCII-8BIT でなく UTF-8 の String を返す（`r.size` が文字の数、`r == "あ"` が true）。reports/2026-12-20-stringio-read-n-binary.md
  （束 T64）、テストプログラム tests/programs/stringio_read_n_spinel_bugs.rb

テストプログラム tests/programs/stringio_utf8.rb、ランダム差分テスト `harness/stringio_check.rb --utf8`（`make stringio-check` が ASCII 版と続けて流す。
文字の途中の位置も作り、書き込みは文字の境目で切れるときだけ、文字で読む操作は位置が文字の境目のときだけ呼ぶ）。
