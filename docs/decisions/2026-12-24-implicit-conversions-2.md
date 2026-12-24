# `coerce`・`<=>` の定義し直し・`to_proc`・モジュールの `inspect` を読む（2026-12-24）

## 決めたこと

Ruby が中で呼ぶメソッドのうち、[2026-12-24-implicit-conversions.md](2026-12-24-implicit-conversions.md) で残したものから、
テストで多く使われていた4つを書き換えで読む。意味論（`Eval.lean`）は変えない。

1. **`coerce`**: `3 * money` のように、数の演算子が右辺の `coerce` を呼ぶ形
2. **`<=>` の定義し直し**: 組み込みのクラスか `Object` を開いて `<=>` を定義する形と、モジュールの `<=>`
3. **`to_proc`**: ふつうのクラスか開き直した組み込みのクラスに書いた `to_proc` を、`&x` が呼ぶ形
4. **モジュールの `inspect`**: `include` したクラスのオブジェクトを `p` で書くとき

### 数の演算子を関数にして、中に `coerce` の決まりを書く

```ruby
class Sen
  def coerce(yen) = [Sen.new(yen * 100), self]
  def +(other) = Sen.new(@count + other.count)
end
price + fee
```

意味論の数の演算子は、ファイルのメソッドを呼ばない。そこで `def coerce` を `__sr_coerce` に変え、左辺が数になりうる演算子を関数の呼び出しにする。

```ruby
def __sr_num_plus(r, a)
  return r + a unless r が数で、a が数でなく __sr_coerce を持つ
  p = __sr_num_pair(a, r)        # a.__sr_coerce(r)。2つの値の配列でなければ TypeError
  __sr_num_plus(p[0], p[1])
end
```

演算子ごとに違う決まりを、CRuby に合わせて書き分ける。

- `&`・`|`・`^` は、coerce が返した左辺がその演算子を持たなければ TypeError。`+` などは NoMethodError
- `<` などの比較は、`coerce` か計算し直した答えが nil なら ArgumentError。文面には、もとの2つの値のクラスを書く。`<=>` は nil を返す
- Rational の比較は `<=>` を通る。Rational の `%` は `Numeric#%` の別の計算になるので、対象外で止める

### `<=>`

`a <=> b` を、a のクラスごとの定義と組み込みの `<=>` の呼び分けにする。組み込みの `<=>` に進んだとき、`"a" <=> x` は x の `<=>` を呼んで符号を
反対にし、配列は要素の `<=>` を順に呼ぶ。この2つも関数に書き出す。

モジュールの `<=>` は、書き換えずにそのまま読む。`min`・`max`・`minmax` が比べる順も CRuby と同じになる
（[2026-12-24-eval-small-fixes.md](2026-12-24-eval-small-fixes.md)）。出力する `<=>` で並べ替える `sort`・`min(2)` などは、クラスの `<=>` と同じく意味論の対象外。

### `to_proc` と `inspect`

- `&x` を `&__sr_block_of(x)` にする。x が Proc・Method・Symbol・nil でなく `to_proc` を持てばそれを呼び、Proc でない値が返れば TypeError
- `f(*a, &x)` と `f(**h, &x)` があるファイルは書き換えない（読めない）。`to_proc` が a や h を書き換えると、CRuby は書き換えた後の中身を渡すことがある
- 意味論の `p` は、クラスに書いた `inspect` だけを呼ぶ。モジュールの `inspect` は名前を変え、`include` したクラスに、それを呼ぶ `inspect` を足す。
  クラス自身の `inspect` があるか、親がもう同じモジュールを `include` していれば足さない

## 書き換えないとき

- `sum`・`sort`・`step`・Range の `===` のように、組み込みが中で `coerce` を呼びうる操作に、数と決まらない値を渡すファイル
- `method_missing`・`send`・`define_method` などで、名前を変えたメソッドが外から見えるファイル
- `def self.to_s` などでクラスの名前の見え方を変えるファイル（エラーの文面にクラスの名前が入る）
- `<=>` を定義し直して、`sort`・`between?` など中で比べる操作も使うファイル

## 一緒に直した誤り

`harness/core_class_check.rb --seed 57` が main でも失敗していた。`tap` を NilClass と Numeric の両方で開き直し、`super` を、行き先になる定義より前に
呼ぶ形で、書き換えた後だけ違う定義を呼んでいた。行き先が後の文で定義され、先に呼ばれうるときは、書き換えないようにした。

## 確かめ方と、見つけて直した誤り

- `harness/implicit_method_check.rb` に `coerce`・`compare`・`to_proc`・`inspect` を足した（`make check` の `implicit-method-check`）。
  種を変えた 5,500 本で違い 0 本。作っている途中で、`&` の左辺が演算子を持たないときの例外の種類、Rational の比較と `%`、親がもう `include` している
  モジュールの `inspect` の違いを見つけて直した
- 同じ検査は、書き換えの要らない形を意味論と比べずに「読めない」と数えていた。それも比べるようにした
- `harness/source_rewrite_check.rb` を、読み方が変わった Spinel のテストと tests/programs の全部に流した。`self.to_s` を定義したクラスで
  エラーの文面が違うのを見つけ、書き換えないようにした
- テストプログラム: `coerce_operands.rb`・`reopened_compare.rb`・`module_compare.rb`・`object_to_proc.rb`・`fee_total.rb`
- `fee_total.rb` には、円と銭の足し算が、すべての整数で銭の足し算になることの定理をつけた（`lean/SpinelSem/Specs/FeeTotal.lean` の `total_yen`）

- `harness/locate.rb`（止まった行を調べる印）は、`<=>` が呼ぶメソッドに印を入れて `sort` を止めていた。`<=>`・`hash`・`eql?` から呼ばれうる
  メソッドにも印を入れないようにした

Spinel との違いを4件見つけ、報告の下書きを作った（`spinel_bug_reopened_nil_compare.rb`・`spinel_bug_coerce_missing_bit.rb`・
`spinel_bug_to_proc_result.rb`・`spinel_bug_array_compare_object.rb`）。

## 結果

main（d2676de6）と比べて、Spinel のテストで読み方が変わったのは 42 本で、どれも前は読めなかった。33 本が新しく一致し、8 本が意味論の対象外、
`harness/coverage.rb` が数えない 1 本も CRuby と一致した。不一致はない。
まだ読めないテストのうち、Ruby が中で呼ぶ名前の定義だけが理由と数えた 54 本では、22 本が読めるようになり（20 本が一致、2 本が意味論の対象外）、32 本が残る。
`docs/coverage/spinel.md` は、main の上でまとめて数え直す。

## 残したもの

- `to_str`・`to_int`・`to_hash`: それだけが理由で読めないテストは 3 本ほどしかない。呼ぶ側の組み込みは多く、書き出す量に見合わない
- 引数に既定値やキーワードがあるブロックに `to_ary` を持つ値を渡す形、private の `to_ary`
- `Array#inspect`・`String#inspect` の定義し直し、String を継承したクラスの `==`、`undef <=>`、例外クラスの `<=>`、`Rational#==`
- `Hash#merge` などが中で呼ぶ `hash`・`eql?` が、途中で表を書き換える形
