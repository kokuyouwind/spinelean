# 2026-12-28 配列でない値の join と、値を2つ渡す Enumerator

main の全体チェックで、種を変えた検査（種 122804・5151）が見つけた誤りの直し。どれも前からあったもので、意味論（Eval.lean）は変えない。

## 配列でない値の join と自作の to_s

`class Range; def to_s …; end` のように `to_s` を定義し直したファイルでは、`x.join` を、中身の `to_s` を呼んで文字列にしてから
つなぐ文面に書き換える。`x` が配列でないときも先に `to_s` を呼んでいたので、`(1..3).join` で CRuby では動かない本体が動いた。
CRuby の `join` は Array だけが持つ。配列でなければ文字列にせず、そのまま `join` を呼ぶ。

`core-class-check` の決まったプログラムに足し、`source_rewrite_implicit.rb` を変えた PR で `core-class-check` も流す。

## to_ary を定義したファイルの、値を2つ渡す Enumerator

`to_ary` を定義したファイルでは、`e.map { |a, b| … }` を、値を1つで受けてから分ける文面に書き換える。`Enumerator.new` の中で
`y.yield(1, 2)` とするか、`xs.to_enum(:each_with_index)` を作ると、1回に2つの値が渡るので、2つ目が消えて nil になった。
Enumerator を作るファイルに2つ以上の値を渡す `yield` があるときと、`:each_with_index` などの名前を渡すときは、書き換えずに読まない。

## 自作の `===` を定義したファイルの、値を2つ渡す Enumerator

自作の `===` があるファイルでは、`xs.any?(p)`・`all?(p)`・`none?(p)`・`one?(p)` を、値を1つで受けるブロックに書き出す。
CRuby は渡った値を1つの配列にまとめて比べるので、`xs.each_with_index.one?([9, 2])` が false になっていた。

- `p` が決まった値の配列なら、`===` は `==` と同じで自作の `===` を呼ばないので、書き換えない（ふつうの読み方で合う）
- ほかの `p` は、値を2つ以上渡しうる受け手があるファイルなら読まない

2つ目と3つ目の形は、`core-base-check` の決まったプログラムに足した。
