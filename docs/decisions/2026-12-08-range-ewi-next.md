# ブロックなしの Range の `each_with_index` の Enumerator を `next` で回す仕様の例（2026-12-08）

## 背景

ブロックなしの `(lo..hi).each_with_index` が Enumerator を作ること（`range_each_with_index_enumr`）と、その Enumerator が
ヒープが伸びてよい形の `PackSeqR` を満たすこと（`range_ewi_enum_src`）は、docs/decisions/2026-12-03-each-with-index-enumerator.md で
証明していた。しかし、それを使う仕様の例は配列の版（`Specs.EachWithIndexEnum.idx_sum_call`）しかなく、
`tests/programs/each_with_index_enum.rb` の `range_pairs` は全体の出力の定理だけだった。

## 決めたこと

新しいテストプログラム `tests/programs/range_ewi_next.rb` と `Specs/RangeEwiNext.lean` を足した。補題は足していない。

- `range_isum(a, b)`: `(a..b).each_with_index` の Enumerator を `loop` と `next` で最後まで回し、`pair[0] * pair[1]` を足す
- `range_isum_call`: どんな Integer `a`・`b` でも結果は `rpart a L`（`a * 0 + (a + 1) * 1 + ...`、`L` は Range の長さ）。出力は変えない

証明は `idx_sum_call` の写しで、配列の不変条件（`arrGet` で要素を読む）を外し、`i` 番目の要素を `rangeVals_getElem` で `a + i` に
言い直しただけ。`range_pairs` は結果を `<<` で配列に集めるので、和の形の新しいメソッドにした。

意味論は変えていない。

## Spinel との差

`tests/programs/range_ewi_next.rb` は CRuby・Spinel・意味論で一致する。

## 次の候補

- `with_index(o)` の Enumerator を `reverse_each` で包む向き（`xs.each.with_index(1).reverse_each`）の仕様。
  `RevChainS` の一番内側に `with_index` の Enumerator を足す必要がある
- ブロックなしの `each_with_index` の Enumerator の `each { |x, i| ... }` を例外で抜ける形
