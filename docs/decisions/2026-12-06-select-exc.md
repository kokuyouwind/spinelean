# 段階114: ブロックが例外で抜ける Enumerator の `select`・`reject`・`filter_map` と、端のない Range の `reverse_each`（2026-12-06）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階113 の「対象にしなかったもの」から選んだ。
あわせて、`make coverage` で新しく出た Spinel のテスト `range_beginless_reverse_each.rb` の不一致を調べ、意味論の誤りだったので直した。
凍結した主張も、既存の補題の主張も変えていない。

## `select`・`reject`・`filter_map` の一般の仕様（`SelectExcLemmas.lean`）

段階113 の `enumr_map_stopsE` と同じ形で、`%each_pack` がブロックの `break` か例外で抜けてよい形（`ChunkStopsE`）で値を渡すときの
一般の仕様を足した。ブロックがどれも値を返せば集めた新しい配列を返し、どこかで例外で抜ければメソッドも同じ例外で止まって `Q` を満たす。

- `enumr_select_stopsE`: `select`・`filter`・`find_all`（ブロックの値が truthy の要素）
- `enumr_reject_stopsE`: `reject`（ブロックの値が truthy でない要素）
- `enumr_filter_map_stopsE`: `filter_map`（truthy なブロックの値そのもの）

メソッドを開くところは段階110 の `enumr_*_endWM` と同じで、ブロック1回ぶんの議論に例外の場合を足した。`%each_pack` の約束ごとは、
配列・Range の `each` の Enumerator なら `arr_enum_stopsE`・`range_enum_stopsE`、ArithmeticSequence なら `aseq_enum_chunkStopsE` が出す。

## 仕様（`tests/programs/range_select_exc.rb`・`lean/SpinelSem/Specs/RangeSelectExc.lean`）

段階113 の例（ArithmeticSequence）は Spinel が C のコンパイルに失敗する（T25）。今回は Range の `each` の Enumerator を使い、
CRuby・Spinel・意味論の3つで出力が一致する。

- `range_gap_sum_call`: `e = (lo..hi).each` で先に1つ `next` してから `e.select { |x| t += e.next - x }` を `rescue StopIteration` で
  囲むと、`t` は Range の要素の数 `L` について `L - 1`（空の Range なら 0）。最後の回の `e.next` が StopIteration を起こして
  `select` が止まり、`rescue` のあとに読む `t` はブロックが書いた値

## 意味論の誤りの修正: 端のない Range の `reverse_each`

段階99 で始まりのない Range（`..5`）を読めるようにしたので、Spinel のテスト `range_beginless_reverse_each.rb` が `make coverage` の
対象に入った。意味論は `(..5).reverse_each { ... }` を Enumerable の `reverse_each`（`each` で集めてから後ろから渡す）に渡していたので、
`each` が TypeError「can't iterate from NilClass」になっていた。CRuby 4.0.4 の `range_reverse_each` は Range 自身のメソッドで、

- 終わりが Integer で始まりが nil なら、終わり（端を含まなければその1つ前）から1ずつ減らして渡し続ける（止まらない）
- 終わりが nil なら TypeError「can't iterate from NilClass」
- ほか（両端が Integer、終わりが Float など）は Enumerable の `reverse_each`

になっている。前の2つを意味論に入れた。

- `frangeBlockFallback` に終わりの端を足し（`lo hi f`）、上の2つの場合は Enumerable の本体に渡さない
- `stepMoreO` に2つの枝: 始まりのない Range の `reverse_each` は終わりのない `step`（`infStepO`、幅 -1）と同じ値を渡す
  （Fixnum を越えたら意味論の対象外にするのも同じ）。終わりのない Range の `reverse_each` は TypeError
- 終わりのない Range の `reverse_each` は、これまで Enumerable の本体で止まらずに fuel が切れていた
- テストプログラム: `range_reverse_each_nil.rb`（CRuby・Spinel・意味論）と `range_reverse_each_more.rb`（終わりのない Range と、
  終わりが Float の Range。Spinel はコンパイル時に断るので `# spinel-refuses:`）

## 対象にしなかったもの

- 回数が `2^970` を越える `ruby_float_step`
- `with_index`・chunk などの Enumerator の `next` をブロックの中で呼ぶ形
- ブロックなしの `(..5).reverse_each`（Enumerator）
