# 段階105: ブロックの値を使うメソッドを覚えた Enumerator の `each`・`each_with_index`（2026-12-06）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階104 の「次にやること」から選んだ。
凍結した主張は変えていない。

## 何が対象外だったか

`[3, 4].map.with_index(1).each { |x, i| x * i }`・`[10, 20].map.each_with_index { |x, i| x + i }`・`[1, 2].map.each { |x| x * 2 }` は、
CRuby では Enumerator が覚えた `map` にブロックを渡すので、ブロックの値を集めた新しい配列を返す（`[3, 8]`・`[10, 21]`・`[2, 4]`）。

意味論は、覚えたメソッドがブロックの値を使うもの（`enumrValueKinds`: `map`・`select`・`reject`・`filter_map`・`flat_map`・`with_index` など）
なら、Enumerator の `each`・`each_with_index`・段階103 の `%with_index_each` を意味論の対象外にしていた。理由は意味論の側ではなく
`harness/ast.rb` の読み方で、`each` と `each_with_index` のブロックを「値を使わない位置」（段階38 の `discard`）として読んでいたため。
値を使わない位置では、ブロックの最後の多重代入の値を nil に、最後の `loop` を値を返さない `%loop` に読む。

## 変えたこと

### `harness/ast.rb`（信頼する基盤）

- `BLOCK_VALUE_UNUSED` から `each` と `each_with_index` を外した。これらのブロックの最後の文は、値を使う位置として読む
- 値を使う位置の多重代入を、右辺が2つ以上で左辺と同じ数、左辺の名前がすべて違う形だけ読む（`multi_write_value`）。
  Ruby の値は右辺を並べた新しい配列で、代入のあとの左辺を並べた配列と同じなので、`a, b = x, y` を `a, b = x, y; [a, b]` に読む。
  右辺が1つの形（`a, b = e` の値は `e` そのもの）は読まない
- 変える前と後で、`tests/programs`・`tests/spinelean_survey`・Spinel のテスト（`/opt/spinel/test`）の 1,286 本を読み比べた。
  読みが変わったのは `tests/programs/masgn_basic.rb`（`xs.each do ... lo, hi = ..., ... end`。定理の対象ではない）だけで、
  読めなくなったものはない。新しく読めたのは `tests/programs/map_with_index_each.rb` と Spinel の `test/hash_user_key.rb`

### 意味論（`lean/SpinelSem/Eval.lean`）

- `enumrValueKinds` を消し、`enumrCallE` の対象外の枝、`Enumerator#each_with_index` と `%with_index_each` の `caseWhen` を外した。
  どのメソッドを覚えた Enumerator でも、`each` は覚えたメソッドにブロックを渡し、`each_with_index`・`%with_index_each` は `with_index` と
  同じ本体（`enumrWithIndexE`）を使う。ブロックの値は `with_index` の本体（`wiBodyE`）を通って元のメソッドに返る

## 補題（`lean/SpinelSem/MapWithIndexLemmas.lean`）

- `PackMaps`: 値を順に渡し、ブロックの値を集めた新しい配列を返す呼び出しの約束ごと（`map` の Enumerator の `%each_pack`）。
  ブロックの値は添字だけで決まる形 `G i` にした（状態によって値が変わるブロックは、値の列を不変条件に入れる形に広げる必要がある）
- `arr_map_packMaps`、`wi_core_maps`、`enumr_with_index_maps`・`enumr_each_with_index_maps`・`enumr_wi_each_maps`、`arr_map_enumr`

## 既存の補題の主張の変更（強める変更）

`enumr_each_with_index_endW`・`enumr_each_with_index_yields`・`enumr_each_with_index_errW`・`enumr_each_with_index_untilW`・
`enumr_wi_each_untilW`・`each_with_index_enumr` から、前提 `hcs`（覚えたメソッドがブロックの値を使わない）を外した。
前提を外す変更なので、もとの主張はそのまま系として従う。`builtinEnumTarget_enumrEachWithIndex`・`builtinEnumTarget_wiEach`・
`builtinEnumTarget_enumrEachWithIndexNB` は、メソッドの本体の等式なので、意味論の変更に合わせて右辺を変えた。

## Spinel との違い

- `e = xs.map.with_index(1); e.each { ... }` は Spinel が元の要素の配列を返す（既知、`reports/2026-12-05-with-index-enumerator-each-value.md`）。
  `xs.map.with_index(1).each { ... }` と続けて書くと、Spinel も CRuby と同じ値を返した
- `xs.map.each_with_index { ... }` は Spinel が NoMethodError（既知、`reports/2026-12-03-enumerator-map-each-with-index.md`）
