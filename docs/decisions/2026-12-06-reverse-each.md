# 段階115: ブロックなしの `reverse_each` の Enumerator と、Array 自身の `reverse_each`（2026-12-06）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階114 の「対象にしなかったもの」から、`make coverage` で
対象外の理由になっていたブロックなしの `reverse_each` を選んだ。凍結した主張も、既存の補題の主張も変えていない。

## 意味論（`Eval.lean`）

CRuby 4.0.4 では、Array・Range・Hash の `reverse_each` はブロックなしなら Enumerator を返す（`RETURN_SIZED_ENUMERATOR`）。
Array は自分の `rb_ary_reverse_each`、Range は `range_reverse_each`（端のない形のほかは Enumerable に任せる）、Hash は Enumerable の
`enum_reverse_each`。

- `enumrKinds` の末尾に `reverse_each` を足した（Enumerator が覚えられるメソッド。値を1つ渡し、引数はない）。末尾に足したので、
  ほかのメソッドの `caseWhen` の番号は変わらない
- `enumrWrapNames` に `reverse_each` を足した。Range・Hash の Enumerable の本体は、ブロックなしなら `reverse_each` を覚えた Enumerator を返す
  （`(..5).reverse_each` も作るだけなら TypeError にならず、`each` などで回したときに段階114 の枝に進む）
- **Array 自身の `reverse_each`**（`aryReverseEachM`・`aryRevEachE`）: これまで Array のブロックつきの `reverse_each` は意味論になく、
  対象外だった。CRuby の `rb_ary_reverse_each` を写した。添字 `%j` を長さから始め、1 減らしてから `self[%j]` を渡し、渡したあとで
  配列が `%j` より短くなっていたら `%j` を新しい長さにする（ブロックが配列を縮めても範囲の外を読まない）。ブロックなしなら
  Enumerator。`builtinEnumBlockNames`・`builtinEnumPlainNames` の Array に `reverse_each` を足した
- **配列の `reverse_each` の Enumerator の `next` は意味論の対象外**（`enumrNextOkE`）。意味論の `next` は `%each_pack` を回し直して
  `@%pos` 番目で止めるが、CRuby の Fiber は自分の添字を持ち続けるので、`next` のあいだに配列の長さが変わると、回し直しはいまの
  長さから数え直して違う値になる（`a = [1, 2, 3]; e = a.reverse_each; e.next; a << 9; e.next` は CRuby では 2）。Range の
  `reverse_each` の Enumerator の `next` は扱う（Range は変わらない）
- Enumerator を受け手にする `reverse_each`（`e.reverse_each`）と、`include Enumerable` のクラスのブロックなしの `reverse_each` は、
  ほかのブロックの要るメソッドと同じく意味論の対象外のまま

## 証明（`ReverseEachLemmas.lean`）

- `whileLoop_count_err`: 回数の決まった while で、本体が `break`・`next` でない失敗（例外・ブロックの `break`）で抜けてよい形の不変条件
- `arr_reverse_each_stopsE`: 配列を書き換えないブロックに、要素を後ろから（`xs.reverse` の順に）渡す（`ChunkStopsE`）。ブロックは
  `break` か例外で抜けてよい。長さを読み直す枝は、配列が変わらないので何もしない
- `arr_reverse_each_enumr`: ブロックなしの `Array#reverse_each` は、配列の `reverse_each` を覚えた新しい Enumerator を作る（`RevEnumRecv`）
- `rev_enum_chunkStopsE`: その Enumerator の `%each_pack` も `xs.reverse` を順に渡す（`chunkStopsE_layer` で上の段に移す）。
  `enumr_map_stopsE`・`enumr_select_stopsE` などに渡すと、`xs.reverse_each.map { ... }` などの仕様が出る

## 仕様（`tests/programs/reverse_each_spec.rb`・`lean/SpinelSem/Specs/ReverseEachSpec.lean`）

- `rev_scaled_call`: `e = xs.reverse_each; e.map { |x| x * m }` は `xs.reverse` をそれぞれ `m` 倍した新しい配列
- `horner_call`: `n = 0; ds.reverse_each { |d| n = n * b + d }; n` は、下の桁から並べた数字 `ds` を `b` 進数として読んだ値
  `hornerVal b ds`（`ds.foldr (fun d acc => d + acc * b) 0`）
- どちらも CRuby・Spinel・意味論の出力が一致する

## テストプログラムと Spinel

- `reverse_each_enum.rb`: Array・Range・Hash のブロックなしの `reverse_each` の Enumerator の `to_a`・`map`・`select`・`with_index`・
  `first(n)`・`next`（Range）など。CRuby・Spinel・意味論で一致する
- `range_reverse_each_more.rb` に、端のない Range のブロックなしの `reverse_each` を足した（Spinel はコンパイル時に断る）
- `spinel_bug_array_reverse_each_shrink.rb`・`reports/2026-12-06-array-reverse-each-shrink.md`（T10）: ブロックが配列を縮めると、
  Spinel は最初の添字のまま範囲の外を読んで `0` や `nil` を渡す（CRuby は新しい終わりから続ける）

## 対象にしなかったもの

- 配列の `reverse_each` の Enumerator の `next`（上の理由）
- String の Range（`range_beginless_reverse_each.rb` に残る理由）
- `with_index`・chunk などの Enumerator の `next` をブロックの中で呼ぶ形
- 回数が `2^970` を越える `ruby_float_step`
