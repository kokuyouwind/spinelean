# 2026-12-01 配列・Range・Hash の map・select・reject・sum を足す（BalasRuby 段階18）

段階17（Integer・String をキーにした Hash、PR #31）の次の候補から、Enumerable のよく使うメソッドを選んだ。
「ツールとして使える完成」には、配列や Hash を「絞り込む」「足し合わせる」「写す」が書けることが効く。
新しい型や構文は足さず、既存の型（配列・Range・Hash）に組み込みのメソッドを足すだけにした。ブロックの仕組み（`blockLoop`・`catchBrkO`・
Hash の `each` の数）はそのまま使う。

CRuby 4.0.4 と固定した Spinel で、下の挙動を1つずつ確かめた（`tests/programs/enum_basic.rb`・`enum_mutation.rb`・`enum_capture_spinel.rb`・
`hash_map_add_key.rb`・`sum_overflow.rb`・`sum_block_overflow.rb`・`range_sum_overflow.rb`・`range_sum_huge.rb`・目標プログラム `enum_stats.rb`）。

## 決めたこと

1. **足したメソッド**（ブロックつきは `blockSendO`、ブロックなしは配列が `arraySendO`、Range が `evalSend`）
   - 配列: `select`・`filter`（別名）・`reject`（新しい配列）、`sum`・`sum(s)`（ブロックあり・なし）。`map` は段階4からある
   - Range: `select`・`filter`・`reject`（新しい配列）、`sum`・`sum(s)`（ブロックあり・なし）。`map` は段階11からある
   - Hash: `map`（新しい配列）、`select`・`filter`・`reject`（新しい Hash。既定値は nil。CRuby・Spinel とも `Hash.new(7).select { true }[5]` は nil）、
     `sum { |k, v| ... }`・`sum(s) { |k, v| ... }`。ブロックの引数は2つ（キーと値）。ブロックなしの Hash の `sum`（`[k, v]` の配列を足す）は対象外
2. **`sum` は初期値（なければ 0）に左から1つずつ `+` で足す**（`sumInts`）。Spinel も1つずつ足し、途中の和があふれたら `RangeError`
   （`[MAX, 1, -1].sum` は CRuby では MAX、Spinel では RangeError）。意味論の Spinel モードも同じ。
   Integer 以外の要素・初期値は対象外（Float は CRuby も Spinel も Kahan-Babuska の補正つきで足すので `+` の繰り返しとは違う。String の `sum("")` も入れていない）
3. **ブロックつきの `sum` は、ブロックを全部呼んでから足す**。Spinel モードで途中であふれると、Spinel はそこで止まって後のブロックを呼ばないので、
   あふれる場合は意味論の対象外にした（`blockSumO`。CRuby モードではあふれない）。ブロックの値が Integer でない場合も対象外
4. **`Range#sum`（ブロックなし）は閉じた式**（`rangeSumE`。CRuby も閉じた式で計算する）。Spinel は範囲を配列にして 0 から足し、最後に初期値を足す。
   さらに要素が 2^30 個を超えると黙って 2^30 個に切り詰める（Spinel のバグ。下）。だから Spinel モードは、要素が 2^30 個以下で、0 からの途中の和・
   初期値からの途中の和・結果がすべて int64 に収まるときだけ値を返し、ほかは対象外にした（途中の和の最小と最大は、負の要素の和と両端から閉じた式で求まる）
5. **`select` と `reject` が残す値は CRuby の実装どおり**
   - 配列の `select` は、ブロックの値が真ならブロックの後の `i` 番目を残す（`rb_ary_select` は `rb_ary_elt` で読み直す。範囲の外なら nil）
   - 配列の `reject` は、ブロックに渡した要素を残す（`ary_reject`）
   - Range は不変なので、渡した値を残す
   - Hash の `select`・`reject` は、**Hash の写しを回す**（`rb_hash_select`・`rb_hash_reject` は Hash を複製して、写しから消していく）。
     だから元の Hash の `each` の数は増えず、ブロックの中で元の Hash に新しいキーを足しても RuntimeError にならず、書き換えても渡される組と結果は変わらない（`hashSelO`）
   - 実装は「ブロックの前後に手を加える」`postBlk` と、残す値の印 `selMark`（繰り返しが集める値の中だけで使い、外に出ない）
6. **Hash の `map`・`sum` は `each` と同じく元の Hash を回す**（Enumerable#map・#sum は `Hash#each` を呼ぶ）。`each` の数を増やして回すので、
   ブロックの中で新しいキーを足すと RuntimeError。段階17 の `hashEachO` を、組ごとの繰り返しの共通の形 `hashIterO`（ブロック・集めた値の使い道を引数にとる）にまとめ直した
7. **`harness/ast.rb`**: `SENDS` に `sum`、`BLOCK_SENDS` に `select filter reject sum` を足し、組み込みのブロックつきのメソッドのうち `sum` だけ引数を受け付ける（`sum(s) { ... }`）
8. **一般の定理 `DenoteCorrect` / `RunDenoteCorrect`（凍結済み）は主張を変えずに、新しい枝まで証明を延ばした**（`DenoteProof.lean`。`postBlk_congr`・`hashIterO_congr`・`hashSelO_congr` などを足し、
   `blockSendO_congr` は枝ごとの場合分けを `split <;> first | ...` にまとめた）。`sum` があふれを検査するために `blockSendO`・`blockDispatchO`・`arraySendO` に
   整数のモードの引数を足した（凍結していない補題 `dispatch_array`・`sendBlock_array` などの文面がモードの引数ぶん変わった。主張の強さは同じ）

## 外したもの（理由）

- Float・String・nil を含む `sum`（Float は補正つきの和を写す必要がある。String は `sum("")` の初期値と `+` の意味が別）、ブロックなしの Hash の `sum`
- `count`・`min`・`max`・`sort`・`sort_by`・`min_by`・`each_with_index`・`inject`・`to_a`・`any?`・`all?`・`find`・`map!`・`select!` など
- `map`・`select` のブロックで配列の要素を分解する `|a, b|`（段階17 と同じく、Hash が渡すキーと値の2つだけ）
- `even?`・`odd?`・`nil?`（テストでは `% 2 == 0`・`== nil` と書いた。入れるなら別に判断する）

## 目標プログラムと定理（`EnumExamples.lean`）

`tests/programs/enum_stats.rb`: 二乗の和 `sum_squares(xs)`（`xs.sum { |x| x * x }`）、t 以上の要素 `at_least(xs, t)`（`select`）、t より小さい要素 `below(xs, t)`（`reject`）、
値が t 以上の組の値の合計 `total_at_least(h, t)`（`h.select { ... }.sum { ... }`）、1 から n までの和 `triangle(n)`（`(1..n).sum`）。

- `sum_squares_call`: 二乗の和を返し、状態を変えない（Spinel モードでは各要素の二乗と途中の和が int64 に収まる）
- `at_least_call`・`below_call`: `xs.filter (· ≥ t)`・`xs.filter (· < t)` の新しい配列をヒープの末尾に置いて返す。`at_least_below_sum` は2つの和を足すと元の和
- `total_at_least_call`: 値が t 以上の組の値の合計を返す（途中で作る Hash がヒープの末尾に残る）
- `triangle_call`: CRuby モードか n ≦ 2^30 なら n(n+1)/2（n < 1 なら 0）
- `enum_stats_rb_program`: ファイル全体の出力 `173, 4, 24, 7, 50, 140, 5050, 0`（両モード。`decide +kernel`）

補題は `EnumLemmas.lean`（状態を変えないブロックについての `select_arr_pure`・`reject_arr_pure`・`sum_arr_pure`・`select_hash_pure`・`sum_hash_pure`、
`sum` の足し算の `sumInts_ints`、`(1..n).sum` の `rangeSumE_one`）。

## Spinel との差（reports/ に下書き。どれも未提出）

- `reports/2026-12-01-select-reject-reread.md`: 配列の `reject` と Hash の `select`・`reject` が、ブロックの後の値を使う（ブロックの中で受け手を書き換えると違う結果）。
  `tests/programs/enum_capture_spinel.rb`（`# spinel-bug:`）
- `reports/2026-12-01-hash-map-add-key.md`: Hash の `map`・`sum` のブロックで新しいキーを足しても RuntimeError にならない。`tests/programs/hash_map_add_key.rb`
- `reports/2026-12-01-range-sum-truncated.md`: 要素が 2^30 個を超える `Range#sum` が黙って切り詰められる。`tests/programs/range_sum_huge.rb`
- `reports/2026-12-01-hash-fetch-default-lazy.md`（ランダム差分テストで発見。段階17 の `fetch`）: キーがあるとき `fetch(k, d)` の既定値 d で起きる例外が出ない。
  `tests/programs/hash_fetch_default_lazy.rb`、`harness/fuzz.rb` の `KNOWN_BUGS` に `hash-fetch-default-lazy` として分類
- `reports/2026-12-01-empty-hash-literal-string-key.md`（同）: 空の `{}` のキーが String と決まり、Integer として使うとコンパイルを断られる。
  `tests/programs/empty_hash_literal_key.rb`。ランダム差分テストの段階18 の Hash は組を1つ以上にして避けた

## 差分テスト

- ランダム差分テスト（`harness/fuzz_gen.rb`）: 3割のプログラムに、Integer の配列と Hash を作って `sum`・`sum { }`・`select { }.sum`・`reject { }.sum`・
  `h.map { }.sum`・`h.select { }.size`・`h.sum { }` を 2〜4 個 `puts` する（AST のノード `[:enum, ...]`）。
  2026-12-01 にシード 7・11 の 400 本で、上の2件（`{}` と `fetch` の既定値）のほかに新しい種類の不一致なし
