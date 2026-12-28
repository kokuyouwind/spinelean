# 2026-12-28 Array の子クラスの super(n, x) と、先読みの後の IO#read(n)

main の全体チェックで、種を変えた検査（種 122816）が見つけた誤りの直し。どちらも前からあったもので、意味論（Eval.lean）は変えない。

## ブロックも渡りうる super(n, x)

`class K < Array; def initialize(xs) = super(2, xs); end` を、ファイルのどこかで `K.new(…) { … }` とブロック付きで作ると、
`initialize` は書いていないブロックも受け取って `super` に渡す。その文面は1つ目の引数だけを使い、ブロックなしで作った
`K.new(6)` が `[6, 6]` でなく `[nil, nil]` になった。引数を全部、書いた順に1度ずつ計算し、ブロックが nil なら全部を渡す。
`super(2, x) { … }` と `super(2, x, &b)` も同じ文面で読めるようになった（2つ目の引数は、計算するだけで使われない）。

## 先読みの後の read(n)

CRuby の `read(n)` は、先読みの残りより多く読むと、続きもまとめて先に読む。写し（`harness/library_sources/files.rb`）は先読みを
増やさなかったので、パイプで `gets`・`read(n)` の後に `rewind` すると、CRuby で消える残りが読めた。同じ理由で `sysread` の
IOError も出なかった。先読みの量を合わせた。残りがあるパイプの `rewind` は、前からの決まりどおり対象外で止まる。

`core-class-check` と `file-check` の決まったプログラムに足した。
