# 段階93: ブロックなしの Range・Hash・`include Enumerable` の `uniq` と、受け手の配列を書き換える `Bag#uniq`（2026-12-05）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階92 の次の候補から選んだ。凍結した主張は変えていない。

## 1. 受け手の中の配列を書き換えるブロックの `include Enumerable` の `uniq`

段階92 で `EachYieldsMW`（受け手を読み直す `each` の高階の仕様）を足したが、それを満たす `each` の証明はなかった。
`def each; @xs.each { |x| yield x }; end` の形の `each` について、一般の補題 `each_ivar_arr_yieldsMW` を示した。
メソッドの本体がこの形（インスタンス変数の配列に組み込みの `Array#each` で任せて、受けた値をそのまま `yield` する）なら、
クラスの名前・インスタンス変数の名前・ブロックの変数の名前によらずに使える。組み込みの `Array#each` は毎回いまの配列を読み直す
（段階90 の `each_arr_mut`）ので、ブロックが配列を書き換えても、`i` 回目の前に配列の `i` 番目が `xs[i]` で、最後に配列の長さが
`xs.length` 以下なら、要素 `xs` を順に渡す。

`tests/programs/uniq_receiver_mut.rb` の `bag_uniq_pop`（`b.uniq { |x| b.pop; x }`）の仕様 `bag_uniq_pop_call` をこれから示した。
`Array#uniq` の `uniq_pop_half`（段階90）と同じく前から半分（切り上げ）だけを読むが、Enumerable#uniq の本体なので要素が1つ以下でも
ブロックを呼ぶ（要素が2つ以上という前提が要らない）。

## 2. ブロックなしの `uniq`

- **Range**: Enumerable#uniq の本体（`enumUniqE`）をブロックなしで呼ぶ。Integer の Range の値はどれも違うので、結果は値の列そのもの
  （`range_uniq_call`）。意味論は変えていない
- **`include Enumerable`**: 同じ本体。要素が Hash のキーにできる種類の値（NaN は多くても1つ）なら、`eql?` ではじめて出た要素だけを
  残す（`enum_uniq_call`。受け手を読み直す `each` には `enum_uniq_mw_call`）。意味論は変えていない
- **Hash**: CRuby の `enum_uniq` はブロックがなければ組の配列 `[k, v]` を作業用の Hash のキーにする。意味論は Array をキーにした Hash を
  持たないので、段階92 までは意味論の対象外（a Hash key other than Integer, String or Symbol）だった。
  Hash のキーは `eql?` でどれも違い（`-0.0` と `0.0` も同じキー。段階89）、組の配列 `[k, v]` の `eql?` は要素ごとの `eql?` なので、
  組の配列もどれも違う。NaN のキーが2つあっても、別のオブジェクトの NaN どうしは `eql?` で違う。したがって結果は `to_a` と同じ
  （組ごとの新しい配列を順に並べる）。**意味論に足した**: `hashUniqE`（ブロックがあれば `enumUniqE`、なければ `to_a` の本体
  `enumToAE`）を Hash の `uniq` の本体にする。ブロックなしの `uniq` は値を外に見せる副作用を持たない（ブロックを呼ばない）ので、
  どちらで計算しても観測できる違いはない。一般の仕様は `hash_uniq_call`（組の配列の番地の列 `ps` で言う `PairsAt`）

Hash の `uniq` の本体が変わったので、ブロックつきの一般の仕様 `hash_uniq_blk_end` の証明に、ブロックの印がある（`block_given?` が真）
ときの枝を選ぶ段を足した。主張は変えていない。

## 差分テスト

`tests/programs/uniq_plain.rb`（Range・Hash・`include Enumerable` のブロックなしの `uniq`。Float の `0.0` と `-0.0`、Integer と Float の
`3` と `3.0`、Symbol と String を混ぜた）で CRuby・Spinel・意味論の出力が一致する。Spinel のバグは見つからなかった。

## 残したもの

- `arr_uniq_eql_call`（Array のブロックなし）の1回ぶんの段を、今回の `uniq_nb_step` に寄せる書き直し
- Float の Range・ArithmeticSequence のブロックなしの `uniq`（Float の値の列の `uniq`）は、まだ意味論の対象外の場合がある
