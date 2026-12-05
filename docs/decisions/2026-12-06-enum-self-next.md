# 段階108: 長さより大きい `first(n)` と、Enumerator 自身を書き換えるブロック（2026-12-06）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階107 の「次にやること」から選んだ。
意味論は変えていない。凍結した主張も、既存の補題の主張も変えていない（足したのは新しい定理と、既存の補題1本の証明の組み直しだけ）。

## 長さより大きい `first(n)`・`take(n)`

段階85・86 の `enumr_take_untilW` は、`n` 個目を受け取ったところで `break` する場合（`PackUntilW`）だけを扱っていた。終わりのある列で
`n` が長さより大きいと、`%each_pack` は最後まで回って正常に終わり、`first(n)` は集めた全部を返す（CRuby の `enum_take` と同じ）。

```ruby
[4, 5].each.first(5)       # => [4, 5]
(1..3).each.first(10)      # => [1, 2, 3]
1.step(10, 4).first(7)     # => [1, 5, 9]
```

`enumr_take_stopsW`（`lean/SpinelSem/EnumSelfLemmas.lean`）は、`%each_pack` が `N` 個の値を渡して終わる形（`PackStopsW`）なら、`n ≥ 1` について
はじめの `min n N` 個の新しい配列を返すことを示す。不変条件に「受け取った数は `n` より小さい」を入れ、`n` 個目で `break` したとき
（`n ≤ N`）と最後まで回ったとき（`N < n`）の2つの終わり方を1つの証明で扱う。値の列で言う形 `enumr_take_seqR`（結果は `ys.take n`）と、
配列・Range の `each`・終わりのある ArithmeticSequence の Enumerator への当てはめ（`enumr_arr_take`・`enumr_range_take`・`enumr_aseq_take`）を足した。

## Enumerator 自身を書き換えるブロック

段階107 では「Ruby のコードからは Enumerator のフィールドを書き換えられない」として `¬ W a`（Enumerator の番地は書き換えない）を前提に
残した。実際には `next`・`peek`・`rewind` が Enumerator の位置（`@%pos` など）を書き換えるので、ブロックの中で同じ Enumerator の
`next` を呼べば、`each` が回っているあいだに Enumerator 自身が書き換わる。

```ruby
e = [1, 2, 3].each
r = []
e.each { |x| r << x + e.next }   # r は [2, 4, 6]
```

CRuby は `next` を別の Fiber で回すので、`each` は `next` の位置と関係なく最初から回る。意味論の `each`・`%each_pack` は覚えた配列と
メソッドを呼んだときに1回読むだけで、位置は読まないので、同じ結果になる。CRuby・Spinel・意味論の出力が一致することを
`tests/programs/enum_self_next.rb` で確かめた（ブロックで `next` を2回呼んで StopIteration で抜ける形、`map` の中の `next`、
`next` のあとの `take` も手元で一致を確かめた）。

`arr_enum_chunkStopsW`（`lean/SpinelSem/PartitionLemmas.lean`）は、配列の `each` の Enumerator の `each { ... }`・`%each_pack` について、
呼ぶときの状態の前提 `ArrEnumRecv`（覚えた配列とメソッドが `each`）を `ChunkStopsW` の前提 `P` に置き、書き換えてよい番地 `W` に
Enumerator の番地を入れてよい形で述べる。段階55 の `arr_packStopsW`（`¬ W a`）はその系として証明し直した。

## 仕様（`tests/programs/enum_self_next.rb`・`lean/SpinelSem/Specs/EnumSelfNext.lean`）

- `first_upto_call`: `xs.each.first(n)` は `xs.take n`（`n ≥ 1`、長さより大きくても）
- `twice_each_call`: `e.each { |x| r << x + e.next }` は各要素の 2 倍の配列。不変条件は「Enumerator の位置は `i`、`r` は前から `i` 個の 2 倍」で、
  `i` 回目のブロックの `e.next` は `arr_enum_next` から `xs[i]`

`diffs`（先に1つ `next` してから `each` の中で `next` との差をとる）は全体の出力の定理だけにした（ブロックが外の変数 `i` を書き換えるので
不変条件が少し長くなる。同じ補題で示せる）。

## 対象にしなかったもの

- ブロックの中の `next` が StopIteration を起こして `each` を抜ける形の一般の仕様（`ChunkStopsW` はブロックの `break` だけを扱う）
- Enumerator 自身を書き換えるブロックを渡す `map`・`select` など（Enumerable の本体の補題はブロックがヒープの末尾に足すだけの形）
- 配列以外（Range・ArithmeticSequence・`with_index` など）の Enumerator の `next` を、同じ Enumerator の `each` の中で呼ぶ形
- `n = 0` の `first(n)` は段階103 の `enumr_first_zero` がある
