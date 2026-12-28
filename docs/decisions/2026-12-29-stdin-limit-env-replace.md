# 2026-12-29 標準入力の gets(n) の終わり、ENV.replace の例外、引数のない lambda の given

main の全体チェックで、種を変えた検査（種 122904）が見つけた誤りの直し。どれも前からあったもので、意味論（Eval.lean）は変えない。

## 入力の終わりの gets(n)

`$stdin.gets(n)` は、n バイト目が文字の途中なら、その文字の終わりまで読む。それで入力の残りをちょうど読み切ると、空の文字列が
次の行として残った。`"é"` を `gets(1)` で読んだ後の `eof?` が false に、次の `gets` が nil でなく `""` になった。
読み切ったときは何も戻さないようにした。

## ENV.replace の例外

`ENV.replace({ "x\0" => 1 })` は、CRuby では名前の `\0` の ArgumentError になる。`ENV[]=` と `update` は、同じ組でも値の型の
TypeError が先になる。書き換えで使うクラス（`harness/library_sources/env.rb`）は `replace` でも `[]=` と同じ順で調べていた。
`replace` だけ、組ごとに名前を先に調べる。

`input-check` と `env-check` の決まったプログラムに足した。

## 引数のない lambda の given

`f = ->() { … }` を `f.(*nil, 7, z: 1)` と呼ぶと、CRuby 4.0.4 の ArgumentError はキーワードを数えずに「given 1」と書く。
`*x` とキーワードの両方がある lambda の呼び出しは、この数が決まらないので読まないか、数が合わなければ対象外で止める決まりだった。
呼ばれるところを全部は追えない Proc（ほかのメソッドに渡したものなど）のキーワードを Hash に書き換える道だけ、この決まりから漏れて
「given 2」になっていた。`->` か `lambda` のあるファイルでは、その道も書き換えない。`proc-check` の決まったプログラムに足した。
