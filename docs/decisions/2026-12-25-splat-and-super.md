# `[*x]` と to_a、組み込みと同じ名前の super、条件の中の開き直しを読む（2026-12-25）

## 背景

Spinel のテストのうち、まだ読めないものを理由ごとに数えると、「メソッドの外の super」「式の中の class」「String を継承するクラス」
「Array の開き直し」「配列の中の `*`」が合わせて 87 本あった。理由の文は最後に諦めた段が書いたもので、もとの原因とは限らない。
書き換えのどの段がなぜ諦めたかをたどると、多くは次の5つだった。

## 決めたこと

`Eval.lean` は変えず、読む前の書き換えを広げる。

| 前に諦めていた形 | 読み方 |
| --- | --- |
| ふつうのクラスに `def to_a` があるファイルの `[*x]`・`a, b = *x`・`o.x, o.y = *x` | 前からある `Array(x)` への書き換えをそのまま使う。意味論の `Array(x)` は自作の `to_a` を `*x` と同じに呼ぶ |
| `class SeatError < BookingError; end` のように中身のないクラスを、中身のある例外クラスの下に置く | 値を持つ側のクラスを1行で書くときに、行の数をそろえる括弧が付いて読めなくなっていた。本体の改行をそのまま残す |
| 自分で定義した `method`・`class`・`p` などの中の super、モジュールに書いたものの super | 名前を変えた上のメソッドがなければ、組み込みの動きを直接呼ぶ。モジュールは、include したどのクラスでも、モジュールより上に同じ名前の定義がないときだけ |
| `class String; def center(…) … end; end if c`、`class Tag < String; def upcase = … if c; end` | 番号の変数で分ける。まだ置き換わっていないときは、別名を付けたもとのメソッドを呼ぶ。もとからない名前なら NoMethodError |
| 開き直した Array・Integer などの中の `to_enum(:m)` | メソッドを関数にする前に、`m` を呼ぶ `each` を持つクラスにする。前からある `to_enum` の段を、関数にする段の前でも動かす |

## `*x` を `Array(x)` にしない形

`*x` は `to_a` だけを、`Array(x)` は `to_ary` と `to_a` を見る。だから次のどれかがあるファイルは、前と同じく読まない。

- `to_ary`・`method_missing`・`respond_to_missing?`・`respond_to?` の定義
- 組み込みのクラスやその子、モジュール、1つのオブジェクトの `to_a`
- `define_method(:to_a)` と、文面から決まらない別名
- 出力や変更をした後に nil を返すかもしれない `to_a`（次の節）

自作の `to_a` は、ほかの引数の値を変えることがある（`f(*a, *b)` の b の `to_a` が a を空にするなど）。`to_a` を定義したファイルでは、
`*x` を「読んでも何も変わらない引数」と見なさず、先に読んだ値を変数や新しい配列に入れておく。`f(*a, &x)` の x に、値を変える
`to_proc` があるときは書き換えない。全部のテストの書き換えの前後を CRuby で比べて見つけた形で、ランダムな検査にも入れた。

## 見つけた意味論の誤り

`Eval.lean` の `userConvO` は、`Array(x)`・`Integer(x)` などが呼ぶ `to_ary`・`to_a`・`to_str` が nil を返すと、呼んでいる間の出力と変更を
なかったことにして次に進んでいた。CRuby と Spinel では残る。[2026-12-25-int-overflow.md](2026-12-25-int-overflow.md) のまとめで意味論を
直したので、その形になりうる `to_a` を読まずに止める検査（`silent_nil?`）は外した。

## 前からあった、例外の文の違い

`make splat-check` の種を変えて見つけた。どちらも今回の変更より前からある。

- `format(5, 1)` のように書式が文字列でないとき、書き換えが `%` と同じ関数を呼び、`Integer#%` の例外の文になっていた。別の変更
  （[2026-12-25-constant-blocks.md](2026-12-25-constant-blocks.md)）が先に直した
- `o.f(a, b, *xs)` の引数の数が合わないと、CRuby 4.0.4 は「given」に多すぎる数を書くことがある。Spinel と意味論は正しい数を書く。
  トップレベルのメソッドと同じく、数が合わなければ意味論の対象外にする（`harness/ast.rb` と `harness/source_rewrite_splat.rb`）

## 仕様の例

`tests/programs/seat_status.rb` は `FullError < SeatError < BookingError` で、`code` を持つのは `BookingError` だけ。席が足りないときに投げた
`FullError` を `rescue BookingError` で受け取り、`e.code` が 409 になることを、すべての整数について示した。

## 読まないもの

- 名前が実行時に決まる `o.send(n)` と `method_missing` の組、後から `include` や定義し直しがある super
- super が Enumerable・Comparable・`hash`・`respond_to?` に届く形、`ancestors`・`subclasses` を呼ぶクラスの super
- 大きさのブロックを付けた `to_enum(:m) { n }` に `size` を尋ねる形、組み込みのクラスに足したメソッドの `a.method(:m)`
- 条件の中の開き直しで、`==`・`+`・`size`・`first` のような書き換えが使う名前や、`to_str` のような変換を定義するもの
- `to_str`・`to_ary`・`super_method`・Marshal を使う String の子、Array の `inspect`・`to_f`・`min` の定義し直し

どれも1〜2本しか増えないので、今回は残した。

## 効果

6番目のまとめの木（89f3e766）と比べた。Spinel のテストは 33 本が新しく読めて、27 本が期待どおりの出力、6 本が意味論の対象外、
違う出力はない。CRuby の bootstraptest は2件が新しく一致した。読めなくなったものはない。前から読めていたテストのうち、読んだ AST が
変わったものは、出力も期待どおりのまま。
