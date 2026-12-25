# 端が数でない Range を読む（2026-12-25）

## 背景

意味論の Range は、端が Integer・Float・同一性のない String のもの（片方が nil のものを含む）だけを持つ。オブジェクトや Symbol、Time、
中身を書き換えうる String（`+"a"` など）を端にした `a..b` と、`nil..nil` は、読めるのに、動いたら意味論の対象外で止まっていた。
4番目のまとめの木で数えると、Spinel のテストのうち 51 本がこの理由で止まり、対象外の理由の中で一番多かった。

## 決めたこと

`Eval.lean` は変えず、読む前の書き換え（`harness/source_rewrite_range_values.rb` の RangeValuePass）で読む。

```ruby
low..high          __sr_range(low, high, false)     両端が数なら元の Range、ほかは Range__sr_v のオブジェクト
x.clamp(low..high) __sr_range_clamp(x, …)
x.is_a?(Range)     x が Range か Range__sr_v か
```

- `Range__sr_v` は、Range のメソッドを spinelean の Ruby で書いたクラス（`harness/library_sources/range_values.rb`）。ファイルに名前が出てくる
  メソッドだけを、ファイルの先頭に置く。`each` は、Symbol と String なら `String#upto`、ほかは `succ` と `<=>` で進む。
- 値の範囲を Lean の側に持たせる案（`Range` の端を任意の `Value` にする）は採らなかった。端の比べ方がユーザーの `<=>` を呼ぶので、
  Range を使う補題のほとんどに、`<=>` の結果についての前提が要るようになる。書き換えなら、`<=>` の呼び出しがふつうのメソッドの呼び出しとして
  仕様の証明に現れ、既存の定理は変わらない。
- 端が数だけと文面からわかる Range（`1..n` の `n` が数の変数だけのときなど）は、元のままにする。端の種類がわからないときは、`succ`・`<=>` の
  定義や、書き換えうる String、Time がファイルにあるときだけ書き換える。
- 書き換えた文面が読めなければ、元の文面のまま読む（動いたら意味論の対象外で止まる。前と同じ）。
- クラスの名前が見えるところ（`inspect`・例外のメッセージ・`x.class`）は `Range` に直すか、意味論の対象外で止める。

## 読まないもの

- 終わりのない Range の `each` を Enumerator の値にするもの、`dup`・`clone` した Range
- `Date` を使うファイル（`require "date"` は読めない）、`succ` か `to_int` を持つクラスより先に Range を作るファイル
- `respond_to?`・`methods` など、メソッドの一覧を見るもの、`Range` を開き直すか継承するファイル、パターンの中の Range
- 比べられない値の `clamp`、端を含まない Range と含む Range の間の `cover?` のうち、最後の値を求める必要があるもの

## 効果

4番目のまとめの木（071cfa24）と比べた。この理由で止まっていた 51 本のうち 24 本が、最後まで動いて期待どおりの出力になった。
残りは、上の「読まないもの」と、別の理由（Enumerator の値、読めない組み込みのメソッドなど）で止まる。`&` で渡す値の書き換え
（[2026-12-25-block-arguments.md](2026-12-25-block-arguments.md)）と合わせて、新しく一致したテストは 68 本、期待と違う出力になったものと、
一致しなくなったものは 0 本。`map_object_block_narrows.rb` だけは、動いてから対象外で止まっていたのが、読めなくなった。

## 確かめて見つけた CRuby の動き

どれもランダムな差分テストで見つけ、CRuby に合わせた。

- `("a".."az").max(1)` は `["az"]`（最後の1つ）で、`("a".."az").to_a.max(1)` の `["z"]` と違う。`max(n)` は、端を含む Range なら後ろから n 個を返す
- `minmax` は、最大を先に求める（`(nil..nil).minmax` の例外は最大のほうのメッセージになる）
- `(nil...nil).cover?(nil..nil)` は false で、`(nil...nil).cover?(nil..1)` は true
- `("b".."a").include?("a")` は true（1文字どうしの近道が、終わりの文字との一致だけを見る）

書き換えの前後の比較を全部のテストで流して見つけたもの。

- `r.first(2)` は、3つめの要素まで進む（`succ` をもう1回呼ぶ）。`r.take(2)` は進まない
- 端のどちらかが `to_int` で整数になるオブジェクトなら、`include?` は順に調べずに `cover?` と同じになる
- `(nil..nil).include?(v)` は、v が数か Time なら true、ほかは TypeError
- Symbol と String の Range の `step(n)` は、n が負なら最初の1つだけを渡し、n が 2^62 以上か -2^62 より小さいと `+` を呼ぶ（TypeError か NoMethodError）
- `dup` した Range は凍っていないが、`clone` した Range は凍っている
