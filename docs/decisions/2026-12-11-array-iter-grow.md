# 受け手の配列を伸ばし続ける map・select・inject などが終わらない仕様（2026-12-11）

## 背景

docs/decisions/2026-12-10-array-each-grow.md の次の候補に、`each_with_index`・`map` など、ほかの配列の繰り返しの終わらない仕様を
残した（`arrNext` を使うものは `blockLoop_arr_outOfFuel` と同じ考えで言える）。この段階ではそれを選んだ。Hash の `each_cons` で
読み終えた組とまだ読んでいない組を両方書き換える形は次の段階に回す。

## 決めたこと

- 一般の補題（新しいファイル `ArrIterGrowLemmas`）
  - `blockLoop_outOfFuel`: 繰り返し `next` の一般の形。上限より前のどの回でも次の要素があってブロックが成功すれば上限で尽きる
  - `ArrGrowStep`: 「いまの配列に `i` 番目 `x` があり、ブロックが `args i x` を受けて成功する」が上限まで続くという前提。
    `args` でメソッドごとのブロックの引数の形（`[x]`・`[x, i]`・`[x, m]`）を選ぶ
  - `arr_iter_outOfFuel`: `each`・`map`・`select`・`filter`・`reject`・`count`・`sum`（初期値あり・なし）を1つの定理で言う
    （`select`・`filter` は添字を渡して読み直す形、`reject` は渡した値を後で残す形で、どちらもブロックには要素1つを渡す）
  - `arr_ewi_outOfFuel`（`each_with_index`）・`arr_ewo_outOfFuel`（`each_with_object(m)`）・`arr_inject_outOfFuel`
    （`inject(init)`・`reduce(init)`。累積値ごとの不変条件 `I i acc` で言う）
- 仕様の例 `tests/programs/array_iter_grow.rb`
  - `map_upto(xs, m)`（`xs.map { |x| xs << x if xs.size < m; x }`）: `0 < L ≤ m` なら、結果も `xs` も `cycleTo xs m`
    （`map_upto_call`。`map_arr_valsD` を使う）
  - `map_forever`・`ewi_forever`・`ewo_forever`（memo は受け手そのもの）・`inject_forever`: 空でない配列ではどの上限でも
    `.outOfFuel`（`inject_forever` だけ数える値のために `c.fuel < 2^62`）
  - 終わらない形はテストプログラムでは空の配列でだけ呼ぶ。トップレベルでは `select`・`each_with_index`・`inject`・`reject`・`count`
    で配列を伸ばす形も CRuby・Spinel と比べる

## Spinel との差

- `array_iter_grow.rb` は CRuby・Spinel・意味論が一致した。上限を付けて伸ばし続けるプログラム（1000 回で break）でも、
  `map`・`select`・`reject`・`count`・`inject`・`each_with_index`・`each_with_object` は CRuby と同じ回数回った
- `sum { ... }` だけは、固定版の Spinel が始めたときの長さまでしか回らない（`[1].sum { |x| xs << x if xs.size < 4; 1 }` が CRuby は 4、
  Spinel は 1）。意味論は CRuby と同じく毎回いまの長さを読む。`tests/programs/array_sum_grow.rb` に `# spinel-bug:` を付けて分け、
  下書き `reports/2026-12-11-array-sum-block-grow.md`（T10・C）を足した。Spinel の upstream（master 763c6ca16）では直っている

## 次の候補

- Hash の `each_cons` で、読み終えた組とまだ読んでいない組を両方書き換える形
- Range の繰り返しや Hash の繰り返しが終わらない仕様（Hash は `each` の途中でキーを足すと CRuby は例外になるので、終わらない形は
  配列と Enumerator の組み合わせが中心になる）
