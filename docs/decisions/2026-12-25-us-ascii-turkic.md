# US-ASCII の文字列の `:turkic`、壊れた UTF-8 の `lstrip`、標準出力の `Integer`（2026-12-25）

差分テストの外で見つかった意味論の誤り5つと、`Rational#round` の対象外の1つを直す。実測は CRuby 4.0.4 と、固定した版の Spinel。

## `upcase(:turkic)`

CRuby の `:turkic` は、US-ASCII の文字列には効かない。Symbol の中身が ASCII だけなら、いつも US-ASCII なので `:iI.upcase(:turkic)` は `:II`
（Spinel も同じ）。String は作り方で分かれ、`"iI".upcase(:turkic)` は `"İI"`、`:iI.to_s.upcase(:turkic)` は `"II"`。Spinel は US-ASCII を持たないので、
どちらも `"İI"` になる。

意味論の String は中身だけを持ち、UTF-8 と US-ASCII を区別しない。作り方から UTF-8 だと言い切れない受け手（`harness/string_encoding.rb`）では、
`harness/ast.rb` が引数を `%case_opt` に通す。CRuby モードで ASCII だけの中身の結果が変わるときだけ、対象外にする。リテラルなど、言い切れるものは今までどおり読む。
String にいつもエンコーディングを持たせる案は、文字列の定理のほとんどに響くので採らない。

## 壊れた UTF-8 の `lstrip`・`strip`

文字の集合を渡したときも、集合の文字を落とした後の先頭が壊れたバイトなら ArgumentError。引数のない形だけを見ていた。

## `Integer($stdout)`

CRuby は `IO#to_i` の番号（標準出力は 1、標準エラー出力は 2）を返し、Spinel は TypeError。書き換えが置く `IO` のクラスは、文面で使わないメソッドを
持たないので、`to_i` を呼ばずに番号を返す。
同じファイルで `$stdout.to_i` も呼ぶと、クラスが `to_i` を持つので、Spinel モードでも番号になる（Spinel は TypeError）。自作のクラスの `to_i` と
見分けて止めるには既存の定理に前提が要るので、残す。

## `Rational#round(digits, half:)`

桁が Integer でなければ TypeError。`half:` も誤っているときは、CRuby は `half:` の ArgumentError、Spinel は桁の TypeError が先なので、対象外にする。

## `Float#ceil(0.5)` など、桁数を Float で渡す丸め

`(1.0e+20).ceil(0.5)` は、CRuby も Spinel も `100000000000000000000`。意味論は Spinel モードで RangeError にしていた。`floor`・`round`・`truncate` も同じ。
桁数が Integer の 0 のときは、Spinel は、リテラルの `0` なら RangeError、変数などなら正確な値を返す。値からは見分けられないので、結果が int64 に
収まらなければ Spinel モードで対象外にする。

## `Marshal.load` の大きい整数の符号

Bignum の形 `l` の符号のバイトは、CRuby も Spinel も `-` のほかをすべて正と読む。意味論は `+` と `-` のほかを ArgumentError にしていた。
