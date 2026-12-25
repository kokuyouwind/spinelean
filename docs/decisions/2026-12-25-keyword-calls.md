# 組み込みのメソッドに渡すキーワード引数の残りと、引数の数が合わない呼び出しを読む（2026-12-25）

## 決めたこと

`Eval.lean` は変えず、書き換えの段を3つ足す。

- `KeywordCallPass`（`harness/source_rewrite_keyword_calls.rb`、最後から2番目）: 前の段が文面で並べ直せなかったキーワード引数を、受け手・位置の引数・
  キーワードの Hash を受け取る関数の呼び出しにする。知らないキーワード、値が式のもの、`**h` は、動かすときに CRuby と同じ順で調べる
- `ParametersPass`（同じファイル、`ParameterPass` の前）: `f.parameters(lambda: v)`
- `CountPass`（`harness/source_rewrite_counts.rb`、最後）: 引数の数が合わない組み込みのメソッドの呼び出しで、CRuby と同じ ArgumentError を起こす。
  そのままで読めるファイルにも使う（`SourceRewrite.fill`）

## 読めるようになった形

- `round`・`lines`・`each_line`・`named_captures`・`unpack`・`unpack1`・`clone`・`gets`・`readline`・`readlines`・`encode`・`encode!`・`detailed_message`
- `String.new`・`Hash.new`・`Rational`・`Complex`・例外クラスの `new(receiver:, key:)`・`GC.start`・`warn`
- `format("%<a>d %d", …)` のように、名前がないものと、名前と順番が混ざったもの（KeyError・ArgumentError）
- クラスが値になっている `k.new(capacity: 3)`（String と Hash、またはキーワードが空のとき）
- キーワードを受け取らない組み込みのメソッド（最後の引数の Hash になる）

`encode` が扱うのは UTF-8・US-ASCII・ASCII-8BIT の間だけ。意味論は ASCII だけの文字列の UTF-8 と US-ASCII を分けず、`encoding` を尋ねると対象外で止まるので、
US-ASCII への変換は同じ中身の文字列にする（[2026-12-19-byte-strings.md](2026-12-19-byte-strings.md)）。

## 引数の数

どのクラスのメソッドが何個の引数を受け取るかは、表を手で書かず、書き換えるときに CRuby で空の配列などに対して呼んで確かめる。
受け手のクラスは動かすときに見る。書き換えるのは次のどちらかだけ。

- どの組み込みのクラスでも、その数では例外になる呼び出し
- `rescue` の付いた `begin` か、`x rescue y` の中にある呼び出し

どれかのクラスで例外になるもの全部を書き換えると、証明の対象のファイル 12 本ほどの生成物が変わった（`1.step(10, 3)` は Range では数が合わないなど）。
rescue の外で例外になればプログラムはそこで終わるので、写さなくても失うものは少ない。

## 読まないもの

- `write_nonblock(exception:)` などの入出力、Time の `in:`、`random:`（ほかの題材）
- 例外の `receiver`・`key` を読むファイルの `KeyError.new(key:)` と、名前のない `format`
- `gets`・`readline`・`readlines` の知らないキーワード（動いたら対象外）。IO は `gets` と `readlines` で無視し、StringIO は例外にする
- `private :size` や `undef size` で見えなくした名前、`Hash`・`String` の `initialize` を定義し直したファイルの `new`

## 比べた案

| 案 | 採らなかった理由 |
| --- | --- |
| 意味論の組み込みのメソッドにキーワードを足す | `Eval.lean` と補題が変わる。どれも、いまの操作の組み合わせで書ける |
| キーワードごとに文面で並べ直す（`BuiltinKeywordPass` を広げる） | `**h` の中身と、例外の順が文面からは決まらない |

## 見つけて直した誤り

- `15.round(zz: f(1))` が `f` を呼んでいなかった（`BuiltinKeywordPass`）。Integer の `round` は知らないキーワードを無視するが、値は計算する
- `Rational(1, false)` が対象外だった。CRuby と同じ TypeError にした
- `s.each_line(chomp: true) { |l| break x }` が `x` でなく受け手を返していた（`BuiltinKeywordPass`）
- `module M; class Hash; …; end; Hash.new(capacity: 3); end` を、組み込みの `Hash` として読んでいた（`BuiltinKeywordPass`）
- `freeze`・`frozen?` を定義したクラスのオブジェクトの `clone` が、それを呼んでいた（`CopyPass`・`BuiltinKeywordPass`）。CRuby は呼ばないので、読まないことにした

## 見つけたが、ここでは直していない意味論の誤り

`Eval.lean` を変えるときに直す。乱数の検査では、この形を作らないようにしてある。

- `Rational(1, 2).pow(2)`: CRuby に `Rational#pow` はなく NoMethodError になるが、意味論は `**` と同じに計算する
- `StandardError.new("").detailed_message`: CRuby はクラスの名前（`"StandardError"`）、意味論は `"unhandled exception"`。`"unhandled exception"` になるのは RuntimeError だけ
- `[].find(1, 2)`（ブロックなし）: CRuby 4.0.4 の `Array#find` は、引数がいくつでも Enumerator を返す。意味論は ArgumentError にする。書き換えの入らないファイルでも同じ

## 効果

Spinel のテストで、一致が 29 本増えた（読めなかったもの 14 本、対象外だったもの 15 本）。ほかに 17 本が、読めて途中で対象外になる。減ったもの、違う結果になったものはない。
