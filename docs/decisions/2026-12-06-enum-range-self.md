# 段階111: 配列以外（Range）の Enumerator の `next` をブロックの中で呼ぶ形と、`next` を呼ばない回があるブロック（2026-12-06）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階110 の「対象にしなかったもの」から選んだ。
意味論は変えていない。凍結した主張も、既存の補題の主張も変えていない（足したのは新しい定理と、既存の補題の証明の組み直しだけ）。

## 受け手を問わない形にまとめた

段階108〜110 の、Enumerator 自身を書き換えるブロックを渡す補題（`arr_enum_chunkStopsE`・`enumr_arr_map_mut`・
`enumr_arr_select_mut` など）は配列の `each` の Enumerator に限っていた。Range の版を同じ形で書き写すと、評価器を開く
90 行ほどの証明がもう1つ増える。そこで受け手の値 `rv` を引数にした形を先に示し、配列と Range をその系にした。

- `EnumRecv h a rv`: 番地 `a` の Enumerator が値 `rv` の `each` を覚えている（`ArrEnumRecv h a b` は `rv = .ref "Array" b` の場合）
- `EachStopsOn rv ys Inv`: 組み込みの `rv.each { ... }` が値の列 `ys` を順に渡し、ブロックの失敗で止まる約束。
  配列は `each_arr_stops`（`eachStopsOn_arr`）、Range は `each_range_stops`（`eachStopsOn_range`）から出る
- `enum_chunkStopsE`（`PartitionLemmas.lean`）: `EachStopsOn` から、Enumerator の `each`・`%each_pack` がブロックの `break`・例外で
  止まりうる形。`arr_enum_chunkStopsE`（段階109）と新しい `range_enum_chunkStopsE` はその系。段階71 の `range_packStopsW` も
  `range_enum_chunkStopsW` の系として証明し直した（評価器を開く重複した証明を消した）
- `range_enum_packYieldsW`（`EnumStopIterLemmas.lean`）: `arr_enum_packYieldsW` の Range 版
- `enumr_each_map_mut`（`EnumStopIterLemmas.lean`）・`enumr_each_select_mut`・`enumr_each_reject_mut`・`enumr_each_filter_map_mut`
  （`EnumSelectMutLemmas.lean`）: `%each_pack` の約束ごと `hpack` を前提にとる形。段階109・110 の `enumr_arr_*_mut` はその系

## 仕様（`tests/programs/enum_range_self.rb`・`lean/SpinelSem/Specs/EnumRangeSelf.lean`）

CRuby・Spinel・意味論の出力が一致することを `bin/spinelean run` で確かめた。Range の Enumerator の `next` は `%each_pack` を
回し直して `i` 番目で止まる（段階53 の `enum_next_r`）。外側の `map` などの `%each_pack` の中でもう一度 Range の `each` が回るが、
Range は値なので互いに影響しない。

- `range_sq_call`: `e.map { |x| x * e.next }` は要素の 2 乗の配列（`enumr_each_map_mut`）
- `range_pos_by_next_call`: `e.select { |x| e.next > 0 }` は正の要素の配列
- `range_nonpos_by_next_call`: `e.reject { |x| e.next > 0 }` は正でない要素の配列
- `range_twice_pos_call`: `e.filter_map { |x| y = e.next; x + y if x > 0 }` は正の要素の 2 倍の配列

ブロックの中の `next` は `range_next`（`enum_next_r` を Range の Enumerator に当てはめたもの）で、`i` 回目に `lo + i` を返す。
`next` は `%each_pack` を回し直すあいだにヒープの末尾に足してよいので、ブロックが書き換えてよい番地は「Enumerator の番地と末尾」で言う。

## `next` を呼ばない回があるブロック

段階110 で気づいた `x + e.next if x > 0` の形を `shifted_pos(xs)` として証明した（`shifted_pos_call`）。正でない要素では `next` を
呼ばないので、`i` 回目のブロックのときの `next` の位置は `i` ではなく、それまでに来た正の要素の数 `posCount (xs.take i)` になる。
不変条件の Enumerator の位置をこの数にし、集めた値の列をモデル `shiftedL xs i`（正の要素 `xs[j]` ごとに
`xs[j] + xs[posCount (xs.take j)]`）で言う。位置は `i` 以下なので、`next` は最後まで StopIteration を起こさない。
`[3, -1, 4, 0, 5]` では `[6, 3, 9]`（CRuby・Spinel・意味論で一致。`shiftedL` の値は `decide` で確かめた）。

## 対象にしなかったもの

- 回数が `2^970` を越える `ruby_float_step`（段階104 の `|n| < 2^970` の前提を外す）
- ArithmeticSequence・`with_index`・chunk などの Enumerator の `next` をブロックの中で呼ぶ形（`EachStopsOn` を満たす組み込みの
  `each` がない。`%each_pack` の約束ごとを別に示せば同じ `enumr_each_*_mut` に渡せる）
