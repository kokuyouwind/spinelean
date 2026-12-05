# 段階99: `1..2.5` のブロックなしの `sum`・`count`・`size`・`first(n)` と端のない Range（2026-12-05）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階98 の「次にやること」から選んだ。凍結した主張は変えていない。

## `1..2.5` のブロックなしの繰り返し

段階98 で対象外にしていたもの。CRuby 4.0.4 の手順:

- `sum`: `enum_sum` は両端が Integer のときだけ和の公式を使い、ほかは `each` で足す。`1..2.5` の `each` は終わりと正確に比べて
  Integer を渡すので、和は終わり以下（端を含まなければ未満）の最大の Integer までの Integer の Range の和と同じ。意味論はそれを
  段階18 の `rangeSumE` で計算する（`frangeSumE`。Spinel モードの int64 の検査も同じ）。終わりが -Infinity なら空、+Infinity なら
  終わらないので意味論の対象外
- `size`: `range_size` は `ruby_num_interval_step_size(b, e, 1, excl)` で、終わりが Float なら `ruby_float_step_size(b.to_f, e, 1.0, excl)`
  を倍精度で計算する。段階47 の `floatStepSize` をそのまま使う（`frangeSizeF`）。とても大きい端では `each` が渡す数と違いうるが、
  CRuby がそう数えるのでそのまま写した
- `count`（引数・ブロックなし）: `range_count` は端の一方が nil なら Infinity、始まりが Integer なら `range_size`、ほかは Enumerable#count
- `first(n)`: `range_first` は先に `rb_ary_new2(n)` で場所を取り（負なら ArgumentError）、`each` で `n` 個集める（`n` が 0 でも `each` を
  呼ぶので、始まりが Float なら TypeError）。Enumerable#first とは負の数のメッセージと `n = 0` の扱いが違うので、Range 専用の本体
  `rangeFirstM` を `builtinEnumTable` に置き、`first` を（引数のあるなしによらず）その本体に渡すようにした。引数なしは `begin` を返す。
  これで Integer の Range の `first(n)`（これまで意味論の対象外）も入った。`2^24` 以上の `n` は CRuby が大きな場所を取ろうとして
  NoMemoryError になりうるので対象外にした
- `last(n)`: `rb_ary_last(rb_Array(range))`（`to_a` してから）。今回は入れていない

## 端のない Range

`RangeEnd` に端のない側 `nil` を足し、`1..`（`1..nil`）と `..5` を段階97 の `Value.frange` で表す。新しい `Value` の構成子は足していない
（`Value` についての補題に場合が増えないようにするため）。`harness/ast.rb` は書かれていない端を nil リテラルにして読む（Ruby でも
`1..` は `1..nil` と同じ Range）。`when 80..`・`when ..59` は `RangeLit.nil` の端の `CasePat.frange`。

CRuby の手順をそれぞれ写した（`range.c`）:

- `to_s`・`inspect`: 端のない側は空（`"1.."`・`"..5"`）。`nil..nil` は意味論の対象外にした（`inspect` が `"nil..nil"` になる）
- `first`・`min`: 始まりのない Range は RangeError。`begin`・`end` は nil を返す
- `last`・`max`: 終わりのない Range は RangeError（`range_max` の最初の検査）。`(...3).max` は 2（始まりが nil なら比べない）
- `cover?`・`include?`・`===`: `r_cover_p` は端のない側を比べない（`NIL_P(beg) || r_less(beg, val) <= 0`）
- `==`: 端のない側どうしは `nil == nil` で等しい
- `count`: Infinity。`size`: 始まりが Integer で終わりのない Range は Infinity、始まりが nil か Float なら TypeError
- `to_a`・`entries`: 終わりのない Range は RangeError（`range_to_a`）。Enumerable の本体に渡さない（`frangeFallback` に終わりを渡す）
- `each`: 終わりのない Integer 始まりの Range は止まらない（`frangeNext`）。始まりのない Range は TypeError「can't iterate from NilClass」。
  Enumerable の本体（`find`・`take`・`first(n)`・`each_with_index` など）はこの `each` で動く
- ブロックつきの `step`: 終わりのない Integer 始まりの Range に Integer の幅なら、`range_step` の `fixnum_endless` と同じく `a.step(nil, d)`
  の値を渡す（段階84 の `infStepO`。幅が負なら減り、0 なら ArgumentError）
- 意味論の対象外: 端のない Range を受け手にした `cover?(Range)`（`r_cover_range_p` が nil どうしを `<=>` で比べる）、終わりのない Range
  の `sum`（終わらない）

## Spinel との違い

`tests/programs/endless_range.rb` と `endless_range_spec.rb` は CRuby・Spinel・意味論で一致する。新しく2件を下書きにした（束 T29、提出しない）:

- `reports/2026-12-05-range-size-infinity.md`: `(1..Float::INFINITY).size`・`count` が Infinity でなく Integer（回帰
  `spinel_bug_range_size_infinity.rb`）
- `reports/2026-12-05-beginless-range-first.md`: `(..3).first(1)` が RangeError にならず int64 の最小値から数えた配列（回帰
  `spinel_bug_beginless_range_first.rb`）

ほかに見つけたもの: Spinel は `(1.0..3).first(-1)` を ArgumentError でなく TypeError にし（チェックの順の違い）、`(1..3).first(-1)` の
メッセージが短い（"negative array size"）。どちらも例外のクラスかメッセージだけの違いなので下書きにしていない。同じ変数を Range と例外の
両方に使ったプログラムでは、Spinel は端のない Range の `size` を NotImplementedError（型が決まらない）にする（Spinel がはっきり断る制限）。

## 仕様

`lean/SpinelSem/EndlessRangeLemmas.lean` と `Specs/EndlessRangeSpec.lean`（`tests/programs/endless_range_spec.rb`）。
