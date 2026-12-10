# 受け手の配列を伸ばし続ける Array#each・each_cons が終わらない仕様（2026-12-10）

## 背景

docs/decisions/2026-12-10-hash-cons-last-add.md の次の候補に、次の2つを残した。

- まだ読んでいない組と読み終えた組の両方を書き換える形
- 終わらないことの仕様をほかの繰り返しに（ブロックが受け手の配列を伸ばし続ける `Array#each`・`each_cons`）

この段階では2つめを選んだ。`pad_last_single_outOfFuel` で決めた「どの上限（`c.fuel`）でも `.outOfFuel` になる」という言い方を、
組み込みの `Array#each` と、配列の `each_cons`（Enumerable の本体が配列の `each` に窓を組み立てるブロックを渡す）に広げる。
1つめは次の段階に回す。

## 決めたこと

- 一般の補題（新しいファイル `ArrEachGrowLemmas`）
  - `blockLoop_arr_outOfFuel`・`each_arr_outOfFuel`: 上限より前のどの回でも、いまの配列に `i` 番目があってブロックが成功すれば、
    組み込みの `Array#each` は上限で尽きる。`each` は毎回いまの長さを読み直す（`arrNext`、CRuby の `rb_ary_each` も同じ）ので、
    ブロックが配列を伸ばし続ければ読む要素がいつも残る
  - `arr_each_cons_outOfFuel`: 配列の `each_cons(n)` 版。`arr_each_cons_grow` と同じく、読む要素の列 `F` を利用者のブロックの
    不変条件 `J` で言う。`F` は上限 `c.fuel` 個以上とり、どの窓でも利用者のブロックが成功すれば呼び出しは上限で尽きる
- 窓を組み立てるブロックの1回ぶんの補題（`cons_blk_runEFH`・`cons_blk_runEF`・`cons_blk_stepB`）は、上限の前提を
  `ys.length < c.fuel` にしていた。読む要素の列が上限より長いと使えないので、窓をためる配列の長さで抑えた
  `min n ys.length < c.fuel` の形（名前の末尾に `N`）を足し、元の3つはその系にした（主張は前のまま）。窓をためる配列はいつも
  `n` 個以下で、`ys.length` 個以下なので、前提はこれで足りる
- 仕様の例 `tests/programs/array_each_grow.rb`
  - `echo_upto(xs, m)`（`xs.each { |x| c += 1; xs << x if xs.size < m }` のあと `c`）: `0 < L ≤ m` なら `m` を返し、配列は
    はじめの要素を繰り返して `m` 個になる（`echo_upto_call`、`each_arr_mut` と `Specs.ArrayConsGrow.cycleTo`）
  - `echo_forever(xs)`（`xs.each { |x| c += 1; xs << x }`）: 空でない配列ではどの上限（`c.fuel < 2^62`）でも `.outOfFuel`
    （`echo_forever_outOfFuel`）
  - `cons_forever(xs, k)`（`xs.each_cons(k) { |w| xs << w[0] }; xs`）: `0 < k ≤ L` ならどの上限（`k < c.fuel`）でも
    `.outOfFuel`（`cons_forever_outOfFuel`）。読む要素の列は `cycleTo xs (L + c.fuel)`
  - 終わらない2つはテストプログラムでは空の配列・窓のできない配列でだけ呼ぶ

## Spinel との差

なし。`array_each_grow.rb` は CRuby・Spinel・意味論が一致した。上限を付けて伸ばし続けるプログラム（10 万回で break）でも、
CRuby と Spinel は同じ回数だけ回った（Spinel も `each` と `each_cons` で毎回いまの長さを読む）。

## 次の候補

- まだ読んでいない組と読み終えた組の両方を書き換える形（Hash の `each_cons`）
- Range・Hash の `each_cons`、`each_with_index`・`map` など、ほかの配列の繰り返しの終わらない仕様（`arrNext` を使うものは
  `blockLoop_arr_outOfFuel` がそのまま使える）
