# 段階116: `with_index` の Enumerator を、同じ Enumerator の `next` を呼ぶブロックで回す（2026-12-06）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階115 の「対象にしなかったもの」の先頭
「`with_index`・chunk などの Enumerator の `next` をブロックの中で呼ぶ形」から選んだ。意味論は変えていない。
凍結した主張も、既存の補題の主張も変えていない（足したのは新しい定理だけ）。

## 何を扱うか

```ruby
e = xs.each.with_index(o)
e.map { |x, i| x * e.next[1] }   # i 回目の e.next は i 番目の組 [xs[i], o + i]
```

段階108 は配列の `each` の Enumerator について、ブロックが同じ Enumerator の `next` を呼んで Enumerator 自身を書き換えても、
`each`・`%each_pack` は覚えた受け手を呼んだときに1回読むだけなので、最初から回り続けることを示した（`arr_enum_chunkStopsE`）。
`with_index(o)` の Enumerator でも同じことが成り立つ。`%each_pack` は覚えた受け手（元の Enumerator）・メソッド・引数を1回読み、
元の Enumerator の `with_index(o)` を呼ぶ。そこから先は元の Enumerator の `%each_pack` で、`with_index` の Enumerator の番地は読まない。

CRuby は `next` を別の Fiber で回すので、`map` の回り方と `next` の位置は関係しない。意味論の `next` は `%each_pack` を回し直して
`@%pos` 番目で止めるので、`with_index` の組（毎回新しい配列）を同じ値で返す。CRuby・Spinel・意味論の出力が一致することを
`tests/programs/wi_self_next.rb` で確かめた（`map`・`select`・`each` の中の `next`、`each` の中の `next` が StopIteration で抜ける形）。

## 証明（`lean/SpinelSem/WiSelfLemmas.lean`）

- `wi_chunkStopsE`: `with_index(off)` の Enumerator（番地 `a`、前提 `WiRecv`）の `%each_pack` は、元の Enumerator `b` の
  `%each_pack` が値 `R0 i` を順に渡す（`ChunkStopsE`、`b` の前提はヒープだけで決まる `Pb`）なら、`i` 番目に組 `[x, off + i]`
  （`wiR`）を渡す。ブロックは `a` を書き換えてよく、`break` か例外で抜けてよい。段階55 の `wi_packSeqR`（ヒープの末尾に足すだけ・
  `break` だけ）の、書き換えてよい番地と例外を許した形。例外の状態は、受け渡しの2つのブロックと2つの `callBlockO` が積んだ
  変数を戻したもの（`frames.tail.tail`）で述べ、外では `excFix` が戻した状態になる
- `arr_wi_chunkStopsE`: 元が配列の `each` の Enumerator なら（`arr_enum_chunkStopsE` を重ねる）、組は `[xs[i], off + i]`。
  `enumr_map_stopsE`・`enumr_select_stopsE` などに渡すと、`xs.each.with_index(off).map { |x, i| ... }` などの仕様が出る

## 仕様（`lean/SpinelSem/Specs/WiSelfNext.lean`）

- `scaled_next_call`: `e = xs.each.with_index(o); e.map { |x, i| x * e.next[1] }` は `xs[i] * (o + i)` を並べた新しい配列。
  不変条件は「`e` の位置は `i`」。`i` 回目の `e.next` は `wi_enum_src`・`enum_next_r` から `i` 番目の組で、`[1]` は `o + i`

## 対象にしなかったもの

- chunk・chunk_while・slice_when の Enumerator の `next` は、段階60 から意味論の対象外（`enumrNextOkE`。`next` が回し直すと覚えた
  Proc を何度も呼んでしまう）。ブロックの中で呼ぶ形も同じく対象外のまま
- `with_index` の Enumerator の `each { |x, i| ... }`（`%with_index_each` を通る道）の、Enumerator 自身を書き換えるブロックの一般の仕様。
  `map`・`select` などの Enumerable の本体は `%each_pack` を通るので `wi_chunkStopsE` で足りる。`each` は全体の出力の定理だけ
- `each_with_index` の Enumerator（`xs.each_with_index` のブロックなし）と、配列以外（Range・ArithmeticSequence）を元にした `with_index`。
  `wi_chunkStopsE` は元の Enumerator の `ChunkStopsE` があれば使える（`range_enum_chunkStopsE`・`aseq_enum_chunkStopsE` と重ねられる）
