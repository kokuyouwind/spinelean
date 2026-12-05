# 段階102: `1..2.5` の `last(n)` と、終わりのない ArithmeticSequence の `each_with_index`（2026-12-05）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階101 の「次にやること」から選んだ。
意味論は変えていない（CRuby・Spinel・意味論で試したプログラムがはじめから一致した）。凍結した主張も、既存の補題の主張も変えていない。

## `1..2.5` の `last(n)`

CRuby 4.0.4 の `range_last` は、終わりが Integer でなければ `rb_ary_last(argc, argv, rb_Array(range))`、つまり `to_a` の `last(n)`
になる。意味論の `rangeLastM`（段階100）も同じ形なので、`to_a` の一般の補題があれば足りる。

- `frange_to_a_call`（`lean/SpinelSem/FloatRangeLastLemmas.lean`）: `(a..f).to_a`（`a` は Integer）は Enumerable#to_a の本体を通り、
  段階98 の `each_frange_inv` で `a, ..., a + N - 1` の新しい配列になる。`N` は段階98 の Specs と同じく `frangeIn`（`a + i <= f` を
  正確に比べる）で与える
- `frange_last_call`: その配列の末尾の `n` 個（段階101 の `lastN`）。途中の `to_a` の配列もヒープに残る（CRuby も配列を作る）
- `frange_last_neg_call`: 負の `n` は `to_a` を作ったあとで ArgumentError（CRuby も `rb_Array` を先に呼ぶ）
- `lastN_intsFrom`: 連続した Integer の末尾の `n` 個は `a + (N - n)` から始まる `min n N` 個

具体的なプログラム: `lean/SpinelSem/Specs/FrangeLast.lean`（`tests/programs/frange_last.rb`）の `tail_call`。

## 終わりのない ArithmeticSequence の `each_with_index`

段階74 の `enumr_each_with_index_endW` は、`%each_pack` が `n` 個を渡して終わる形（`ChunkYields`）と例外で止まる形（`ChunkErrW`）を
前提にしていた。終わりのない列の `%each_pack` はブロックが止めないかぎり値を渡し続けるので、段階85 の `PackUntilW` を前提にした
`enumr_each_with_index_untilW` を `lean/SpinelSem/EndlessIndexLemmas.lean` に足した。

`each_with_index` の本体は自分では `break` しないので、止めるのは利用者のブロックの `break w` だけになる。利用者のブロックの
`break` は `yieldBlkO` が `brkOut d w`（`d` はブロックを書いた側の `frames` の長さ）にし、`each_with_index` の中の `%each_pack` の
`callBlockO` は深さが違うので捕まえずに通す（`callBlockO_brkOut_ne`）。状態はブロックが抜けたときのまま（`frames` の先頭は
ブロックを書いた側の変数）なので、ブロックを書いた呼び出しの `callBlockO` が値 `w` とその変数に戻す。この点は段階7 の
`block_nested_break.rb`（`relay`）と同じ仕組みで、意味論の変更は要らなかった。

結論は「`brkOut d w` を返し、ブロックが抜けたときの性質 `Q d w` が成り立つ」形にした。ブロックが `N` 番目までに必ず抜けることは
仮定 `hY`（`N` 番目では成功の側を選べない）で表す。

具体的なプログラム: `lean/SpinelSem/Specs/EndlessIndex.lean`（`tests/programs/endless_index.rb`）の `first_index_over_call`
（`a.step(nil, s).each_with_index { |v, i| if v > lim then break i end }` は、はじめて `lim` を越える添字を返す）。

## Spinel との違い

`frange_last.rb`・`endless_index.rb` は CRuby・Spinel・意味論（両モード）で一致する。新しい下書きはない。

## 残したもの

- 外のローカル変数に入れてから `break` する形（`first_index_over_var`）と、`break` で配列を返す形（`pair_over`）の仕様（全体の出力の定理だけ）
- 終わりのない ArithmeticSequence の `each_with_index` のブロックなしの形（Enumerator の Enumerator）、`with_index(offset)`
